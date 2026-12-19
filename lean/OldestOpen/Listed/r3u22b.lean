import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# r3u22, half b: Apollonius (*Conics* IV.51–57, V.1–8; fragments; *Cutting off of an Area*,
*Determinate Section*, *General Treatise*)

Conventions (not fixed by the rules):
* The plane is `Pt` of `Euclid/Basic.lean`; `det2 u v = u 0 * v 1 - u 1 * v 0`.
* *Opposite sections* (Conics IV) with centre `O` and conjugate half-diameters `u`, `v` (linearly independent):
  `Hb.opp O u v = {O + x u + y v | x² - y² = 1}` (the symptom of Conics I.21 / the conjugate-diameter form);
  its two sections are `Hb.br O u v` (`x > 0`) and `Hb.br O (-u) v` (`x < 0`). "A hyperbola" is one section
  `Hb.br O u v`, and "its opposite" is `Hb.br O (-u) v`.
* The tangent at the point `O + x u + y v` of the opposite sections is the line through it in the direction
  `y u + x v` (Conics I.32ff.). Two sections *touch* at `P` (`Hb.touch`) when `P` lies on both and their tangents at
  `P` coincide. They have their *concavities the same way* / *convexities reversed* at `P` when both lie on the
  same closed side / on opposite closed sides of that common tangent (`Hb.sameSide`, `Hb.oppSide`).
* As figures are non-degenerate (R1), two pairs of opposite sections that are compared are different sets.
* Conics V: a section about a diameter is given by its symptom (Conics I.11–13): with vertex `b`, unit direction `e`
  of the diameter, unit ordinate direction `w` and abscissa `x ≥ 0`, the points `b + x e + y w` with
  `y² = ℓ x` (parabola), `y² = ℓ x + (ℓ/D) x²` (hyperbola, centre `b - (D/2) e`), `y² = ℓ x - (ℓ/D) x²`
  (ellipse, centre `b + (D/2) e`), `ℓ` the parameter (latus rectum), `D` the transverse diameter. On the axis the
  ordinates are perpendicular (`w = n`, `e ⊥ n`); "major axis" means `ℓ < D`. "Nearer to the vertex (to the minimum)"
  means a smaller abscissa (resp. a smaller distance of the feet of the ordinates).
* Fr. 59 (Ptolemy XII.1): the observer is at the origin; the centre of the eccentric (radius `R`) turns about it at
  distance `e < R` with angular speed `ω₁` (the sun's), and the planet turns on the eccentric about its centre
  backward, relative to the line from the observer through the centre, with angular speed `ω₂` (the anomaly).
  These are Ptolemy's speeds in the equivalence with the epicycle model; read so (R8) the claim is Apollonius'
  stationary-point theorem. "Appears stationary" means the apparent direction has zero angular velocity:
  `x y' - y x' = 0`.
* A given ratio or given area is that of two given segments (`P₁P₂ : Q₁Q₂`, `P₁P₂ · Q₁Q₂`).
-/

namespace OldestOpen.Listed.r3u22

open OldestOpen.Euclid EuclideanGeometry Real
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 ext2 inner2 norm_sq2 dist_sq2 mem_line_iff mem_line_det
  affInd_iff area_tri area_union apex C_apex C_mid C_reflect sqrt3_sq nsq_pos dist_eq_of_sq)

namespace Hb

/-- The opposite sections with centre `O` and conjugate half-diameters `u`, `v`. -/
def opp (O u v : Pt) : Set Pt := {P | ∃ x y : ℝ, P = O + x • u + y • v ∧ x ^ 2 - y ^ 2 = 1}

/-- One of the opposite sections (`x > 0`); `br O (-u) v` is the other. -/
def br (O u v : Pt) : Set Pt := {P | ∃ x y : ℝ, P = O + x • u + y • v ∧ x ^ 2 - y ^ 2 = 1 ∧ 0 < x}

/-- The opposite sections `(O₁, u₁, v₁)` and `(O₂, u₂, v₂)` touch at `P`, with common tangent direction `d`
(the tangent of the first). -/
def touch (O₁ u₁ v₁ O₂ u₂ v₂ P d : Pt) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : ℝ, P = O₁ + x₁ • u₁ + y₁ • v₁ ∧ x₁ ^ 2 - y₁ ^ 2 = 1 ∧
    P = O₂ + x₂ • u₂ + y₂ • v₂ ∧ x₂ ^ 2 - y₂ ^ 2 = 1 ∧
    d = y₁ • u₁ + x₁ • v₁ ∧ det2 d (y₂ • u₂ + x₂ • v₂) = 0

/-- `K₁`, `K₂` lie on the same closed side of the line through `P` in direction `d` (concavities the same way). -/
def sameSide (K₁ K₂ : Set Pt) (P d : Pt) : Prop :=
  ((∀ R ∈ K₁, 0 ≤ det2 d (R - P)) ∧ ∀ R ∈ K₂, 0 ≤ det2 d (R - P)) ∨
  ((∀ R ∈ K₁, det2 d (R - P) ≤ 0) ∧ ∀ R ∈ K₂, det2 d (R - P) ≤ 0)

/-- `K₁`, `K₂` lie on opposite closed sides of the line through `P` in direction `d` (convexities reversed). -/
def oppSide (K₁ K₂ : Set Pt) (P d : Pt) : Prop :=
  ((∀ R ∈ K₁, 0 ≤ det2 d (R - P)) ∧ ∀ R ∈ K₂, det2 d (R - P) ≤ 0) ∨
  ((∀ R ∈ K₁, det2 d (R - P) ≤ 0) ∧ ∀ R ∈ K₂, 0 ≤ det2 d (R - P))

/-- x-coordinate of the planet (Fr. 59). -/
noncomputable def plx (e R ω₁ ω₂ α φ t : ℝ) : ℝ :=
  e * cos (ω₁ * t + α) + R * cos (ω₁ * t + α + φ - ω₂ * t)

/-- y-coordinate of the planet (Fr. 59). -/
noncomputable def ply (e R ω₁ ω₂ α φ t : ℝ) : ℝ :=
  e * sin (ω₁ * t + α) + R * sin (ω₁ * t + α + φ - ω₂ * t)

/-! ### Coordinates -/

lemma det_ne {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : det2 u v ≠ 0 := by
  intro h0
  rw [LinearIndependent.pair_iff] at h
  unfold det2 at h0
  obtain ⟨-, h2⟩ := h (v 1) (-(u 1)) (ext2 (by simp; linear_combination h0) (by simp; ring))
  obtain ⟨-, h4⟩ := h (v 0) (-(u 0)) (ext2 (by simp; ring) (by simp; linear_combination -h0))
  have hu : u = 0 := ext2 (by simpa using h4) (by simpa using h2)
  have := h 1 0 (by simp [hu])
  norm_num at this

lemma coord {P O u v : Pt} {x y : ℝ} (h : P = O + x • u + y • v) :
    det2 (P - O) v = x * det2 u v ∧ det2 u (P - O) = y * det2 u v := by
  subst h; constructor <;> simp [det2] <;> ring

lemma cramer (P O u v : Pt) (hD : det2 u v ≠ 0) :
    P = O + (det2 (P - O) v / det2 u v) • u + (det2 u (P - O) / det2 u v) • v := by
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;>
    simp only [det2, PiLp.sub_apply] <;> ring

lemma xcoord {O u v P : Pt} (hD : det2 u v ≠ 0) {x y x' y' : ℝ} (h : P = O + x • u + y • v)
    (h' : P = O + x' • u + y' • v) : x = x' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := coord h
  obtain ⟨h3, h4⟩ := coord h'
  exact ⟨mul_right_cancel₀ hD (h1.symm.trans h3), mul_right_cancel₀ hD (h2.symm.trans h4)⟩

lemma mem_opp {O u v P : Pt} (hD : det2 u v ≠ 0) :
    P ∈ opp O u v ↔ (det2 (P - O) v / det2 u v) ^ 2 - (det2 u (P - O) / det2 u v) ^ 2 = 1 := by
  constructor
  · rintro ⟨x, y, hP, h⟩
    obtain ⟨h1, h2⟩ := coord hP
    rw [h1, h2, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD]; exact h
  · intro h; exact ⟨_, _, cramer P O u v hD, h⟩

lemma mem_self {O u v : Pt} (hD : det2 u v ≠ 0) (x y : ℝ) :
    O + x • u + y • v ∈ opp O u v ↔ x ^ 2 - y ^ 2 = 1 := by
  constructor
  · rintro ⟨x', y', h, h'⟩
    obtain ⟨rfl, rfl⟩ := xcoord hD rfl h
    exact h'
  · intro h; exact ⟨x, y, rfl, h⟩

lemma br_sub {O u v P : Pt} (h : P ∈ br O u v) : P ∈ opp O u v := by
  obtain ⟨x, y, hP, h1, -⟩ := h; exact ⟨x, y, hP, h1⟩

lemma brn_sub {O u v P : Pt} (h : P ∈ br O (-u) v) : P ∈ opp O u v := by
  obtain ⟨x, y, hP, h1, -⟩ := h
  exact ⟨-x, y, by rw [hP]; module, by linear_combination h1⟩

lemma br_disj {O u v P : Pt} (hD : det2 u v ≠ 0) (h1 : P ∈ br O u v) (h2 : P ∈ br O (-u) v) : False := by
  obtain ⟨x, y, hP, -, hx⟩ := h1
  obtain ⟨x', y', hP', -, hx'⟩ := h2
  have hP'' : P = O + (-x') • u + y' • v := by rw [hP']; module
  have := (xcoord hD hP hP'').1
  linarith

lemma touch_mem {O₁ u₁ v₁ O₂ u₂ v₂ P d : Pt} (h : touch O₁ u₁ v₁ O₂ u₂ v₂ P d) :
    P ∈ opp O₁ u₁ v₁ ∩ opp O₂ u₂ v₂ := by
  obtain ⟨x₁, y₁, x₂, y₂, h1, h2, h3, h4, -⟩ := h
  exact ⟨⟨x₁, y₁, h1, h2⟩, ⟨x₂, y₂, h3, h4⟩⟩

/-! ### The quartic of two pairs of opposite sections -/

open Polynomial in
/-- A polynomial of degree at most four. -/
noncomputable def quart (c₄ c₃ c₂ c₁ c₀ : ℝ) : ℝ[X] :=
  C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀

open Polynomial in
lemma quart_eval (c₄ c₃ c₂ c₁ c₀ s : ℝ) :
    (quart c₄ c₃ c₂ c₁ c₀).eval s = c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ := by
  simp [quart]

open Polynomial in
lemma quart_deriv (c₄ c₃ c₂ c₁ c₀ s : ℝ) :
    (derivative (quart c₄ c₃ c₂ c₁ c₀)).eval s = 4 * c₄ * s ^ 3 + 3 * c₃ * s ^ 2 + 2 * c₂ * s + c₁ := by
  simp [quart]; ring

open Polynomial in
lemma quart_deg (c₄ c₃ c₂ c₁ c₀ : ℝ) : (quart c₄ c₃ c₂ c₁ c₀).natDegree ≤ 4 := by
  unfold quart; compute_degree

open Polynomial in
lemma quart_eq_zero {c₄ c₃ c₂ c₁ c₀ : ℝ} (h : quart c₄ c₃ c₂ c₁ c₀ = 0) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have e : ∀ n, (quart c₄ c₃ c₂ c₁ c₀).coeff n = 0 := fun n => by rw [h, coeff_zero]
  have e4 := e 4; have e3 := e 3; have e2 := e 2; have e1 := e 1; have e0 := e 0
  simp [quart, coeff_X, coeff_C] at e4 e3 e2 e1 e0
  exact ⟨e4, e3, e2, e1, e0⟩

/-- `4 s² ((ξ + a x + b y)² - (η + c x + d y)² - 1)` with `x = (s + 1/s)/2`, `y = (s - 1/s)/2`. -/
noncomputable def qp (a b c d ξ η : ℝ) : Polynomial ℝ :=
  quart ((a + b) ^ 2 - (c + d) ^ 2) (4 * (ξ * (a + b) - η * (c + d)))
    (2 * (a + b) * (a - b) + 4 * ξ ^ 2 - 2 * (c + d) * (c - d) - 4 * η ^ 2 - 4)
    (4 * (ξ * (a - b) - η * (c - d))) ((a - b) ^ 2 - (c - d) ^ 2)

lemma eval_key (a b c d ξ η x y : ℝ) (h : x ^ 2 - y ^ 2 = 1) :
    (qp a b c d ξ η).eval (x + y) =
      4 * (x + y) ^ 2 * ((ξ + a * x + b * y) ^ 2 - (η + c * x + d * y) ^ 2 - 1) := by
  rw [qp, quart_eval]
  linear_combination (-(2 * ((a + b) * (x + y) ^ 2 + 2 * ξ * (x + y) + (a - b)) * (a - b)
    - 2 * ((c + d) * (x + y) ^ 2 + 2 * η * (x + y) + (c - d)) * (c - d)
    + ((a - b) ^ 2 - (c - d) ^ 2) * (x ^ 2 - y ^ 2 - 1))) * h

lemma deriv_key (a b c d ξ η x y : ℝ) (h : x ^ 2 - y ^ 2 = 1)
    (hG : (ξ + a * x + b * y) ^ 2 - (η + c * x + d * y) ^ 2 = 1)
    (hT : (ξ + a * x + b * y) * (a * y + b * x) - (η + c * x + d * y) * (c * y + d * x) = 0) :
    (Polynomial.derivative (qp a b c d ξ η)).eval (x + y) = 0 := by
  rw [qp, quart_deriv]
  linear_combination (8 * (x + y)) * hG + (8 * (x + y)) * hT
    - 4 * ((a - b) * ((ξ + a * x + b * y) + (a * y + b * x))
      - (c - d) * ((η + c * x + d * y) + (c * y + d * x))) * h

lemma qp_zero {a b c d ξ η : ℝ} (h : qp a b c d ξ η = 0) (hdet : a * d - b * c ≠ 0) :
    ∃ l : ℝ, l ≠ 0 ∧ ∀ x y : ℝ,
      (ξ + a * x + b * y) ^ 2 - (η + c * x + d * y) ^ 2 - 1 = l * (x ^ 2 - y ^ 2 - 1) := by
  unfold qp at h
  obtain ⟨e4, e3, e2, e1, e0⟩ := quart_eq_zero h
  refine ⟨a ^ 2 - c ^ 2, ?_, fun x y => ?_⟩
  · intro hl
    apply hdet
    have hbd : b ^ 2 - d ^ 2 = 0 := by linear_combination (e4 + e0) / 2 - hl
    have hab : a * b - c * d = 0 := by linear_combination (e4 - e0) / 4
    have : (a * d - b * c) ^ 2 = 0 := by linear_combination d ^ 2 * hl + c ^ 2 * hbd - 2 * c * d * hab
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · linear_combination (y ^ 2 / 2) * (e4 + e0) + (x * y / 2) * (e4 - e0) + (x / 4) * (e3 + e1)
      + (y / 4) * (e3 - e1) + e2 / 4 + (e4 + e0) / 4

open Polynomial in
/-- Two different pairs of opposite sections: their common points correspond injectively to roots of a nonzero
polynomial of degree at most four, and points of contact to multiple roots. -/
lemma core {O₁ u₁ v₁ O₂ u₂ v₂ : Pt} (h₁ : LinearIndependent ℝ ![u₁, v₁])
    (h₂ : LinearIndependent ℝ ![u₂, v₂]) (hne : opp O₁ u₁ v₁ ≠ opp O₂ u₂ v₂) :
    ∃ (p : ℝ[X]) (f : Pt → ℝ), p ≠ 0 ∧ p.natDegree ≤ 4 ∧ Set.InjOn f (opp O₁ u₁ v₁) ∧
      (∀ P ∈ opp O₁ u₁ v₁ ∩ opp O₂ u₂ v₂, p.IsRoot (f P)) ∧
      (∀ P d, touch O₁ u₁ v₁ O₂ u₂ v₂ P d → (derivative p).IsRoot (f P)) := by
  have hD₁ := det_ne h₁
  have hD₂ := det_ne h₂
  obtain ⟨a, ha⟩ : ∃ a, a = det2 u₁ v₂ / det2 u₂ v₂ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = det2 v₁ v₂ / det2 u₂ v₂ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = det2 u₂ u₁ / det2 u₂ v₂ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = det2 u₂ v₁ / det2 u₂ v₂ := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = det2 (O₁ - O₂) v₂ / det2 u₂ v₂ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = det2 u₂ (O₁ - O₂) / det2 u₂ v₂ := ⟨_, rfl⟩
  have kξ : ∀ x y : ℝ, det2 (O₁ + x • u₁ + y • v₁ - O₂) v₂ / det2 u₂ v₂ = ξ + a * x + b * y := by
    intro x y; rw [ha, hb, hξ]; field_simp
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have kη : ∀ x y : ℝ, det2 u₂ (O₁ + x • u₁ + y • v₁ - O₂) / det2 u₂ v₂ = η + c * x + d * y := by
    intro x y; rw [hc, hd, hη]; field_simp
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have mem2 : ∀ x y : ℝ, O₁ + x • u₁ + y • v₁ ∈ opp O₂ u₂ v₂ ↔
      (ξ + a * x + b * y) ^ 2 - (η + c * x + d * y) ^ 2 = 1 := by
    intro x y; rw [mem_opp hD₂, kξ, kη]
  have hdet : a * d - b * c ≠ 0 := by
    have : a * d - b * c = det2 u₁ v₁ / det2 u₂ v₂ := by
      rw [ha, hb, hc, hd]; field_simp; simp only [det2]; ring
    rw [this]; exact div_ne_zero hD₁ hD₂
  have fval : ∀ x y : ℝ, (det2 (O₁ + x • u₁ + y • v₁ - O₁) v₁ + det2 u₁ (O₁ + x • u₁ + y • v₁ - O₁))
      / det2 u₁ v₁ = x + y := by
    intro x y
    obtain ⟨e1, e2⟩ := coord (P := O₁ + x • u₁ + y • v₁) (O := O₁) (u := u₁) (v := v₁) rfl
    rw [e1, e2, ← add_mul, mul_div_cancel_right₀ _ hD₁]
  refine ⟨qp a b c d ξ η, fun P => (det2 (P - O₁) v₁ + det2 u₁ (P - O₁)) / det2 u₁ v₁, ?_,
    quart_deg _ _ _ _ _, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨l, hl, hid⟩ := qp_zero hp hdet
    apply hne
    ext P
    have hP := cramer P O₁ u₁ v₁ hD₁
    rw [hP, mem_self hD₁, mem2]
    have := hid (det2 (P - O₁) v₁ / det2 u₁ v₁) (det2 u₁ (P - O₁) / det2 u₁ v₁)
    constructor
    · intro h; linear_combination this + l * h
    · intro h
      have h0 : l * ((det2 (P - O₁) v₁ / det2 u₁ v₁) ^ 2 - (det2 u₁ (P - O₁) / det2 u₁ v₁) ^ 2 - 1) = 0 := by
        linear_combination -this + h
      have := (mul_eq_zero.1 h0).resolve_left hl
      linear_combination this
  · rintro P ⟨x, y, rfl, hxy⟩ Q ⟨x', y', rfl, hxy'⟩ hf
    simp only at hf
    rw [fval, fval] at hf
    have e1 : (x + y) * (x - y) = 1 := by linear_combination hxy
    have e2 : (x' + y') * (x' - y') = 1 := by linear_combination hxy'
    have hs : x + y ≠ 0 := by intro h0; rw [h0, zero_mul] at e1; exact zero_ne_one e1
    rw [← hf] at e2
    have h1 : x - y = x' - y' := mul_left_cancel₀ hs (e1.trans e2.symm)
    have hx : x = x' := by linarith
    have hy : y = y' := by linarith
    rw [hx, hy]
  · rintro P ⟨⟨x, y, rfl, hxy⟩, h2⟩
    simp only [Polynomial.IsRoot.def]
    rw [fval, eval_key a b c d ξ η x y hxy, (mem2 x y).1 h2]; ring
  · rintro P dd ⟨x₁, y₁, x₂, y₂, hP1, hc1, hP2, hc2, hdd, hT⟩
    subst hP1
    obtain ⟨e1, e2⟩ := coord hP2
    have hx2 : x₂ = ξ + a * x₁ + b * y₁ := by rw [← kξ, e1, mul_div_cancel_right₀ _ hD₂]
    have hy2 : y₂ = η + c * x₁ + d * y₁ := by rw [← kη, e2, mul_div_cancel_right₀ _ hD₂]
    have hT' : (a * y₁ + b * x₁) * x₂ - (c * y₁ + d * x₁) * y₂ = 0 := by
      have : det2 (y₁ • u₁ + x₁ • v₁) (y₂ • u₂ + x₂ • v₂) =
          ((a * y₁ + b * x₁) * x₂ - (c * y₁ + d * x₁) * y₂) * det2 u₂ v₂ := by
        rw [ha, hb, hc, hd]; field_simp
        simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdd, this] at hT
      exact (mul_eq_zero.1 hT).resolve_right hD₂
    simp only [Polynomial.IsRoot.def]
    rw [fval]
    apply deriv_key a b c d ξ η x₁ y₁ hc1
    · rw [← hx2, ← hy2]; exact hc2
    · rw [← hx2, ← hy2]; linear_combination hT'

open Polynomial in
lemma count2 {p : ℝ[X]} (hp : p ≠ 0) {s : ℝ} (h1 : (derivative p).IsRoot s) (h0 : p.IsRoot s) :
    2 ≤ p.roots.count s := by
  rw [Polynomial.count_roots]; exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨h0, h1⟩

open Polynomial in
lemma count1 {p : ℝ[X]} (hp : p ≠ 0) {s : ℝ} (h0 : p.IsRoot s) : 1 ≤ p.roots.count s :=
  Multiset.count_pos.2 ((Polynomial.mem_roots hp).2 h0)

open Polynomial in
lemma sum_count_le {p : ℝ[X]} (T : Finset ℝ) : ∑ t ∈ T, p.roots.count t ≤ p.natDegree :=
  calc ∑ t ∈ T, p.roots.count t ≤ ∑ t ∈ p.roots.toFinset, p.roots.count t :=
        Finset.sum_le_sum_of_ne_zero (fun t _ ht => Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 ht))
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma two_touch {O₁ u₁ v₁ O₂ u₂ v₂ P Q dP dQ : Pt} (h₁ : LinearIndependent ℝ ![u₁, v₁])
    (h₂ : LinearIndependent ℝ ![u₂, v₂]) (hne : opp O₁ u₁ v₁ ≠ opp O₂ u₂ v₂) (hPQ : P ≠ Q)
    (hP : touch O₁ u₁ v₁ O₂ u₂ v₂ P dP) (hQ : touch O₁ u₁ v₁ O₂ u₂ v₂ Q dQ) :
    ∀ R ∈ opp O₁ u₁ v₁ ∩ opp O₂ u₂ v₂, R = P ∨ R = Q := by
  obtain ⟨p, f, hp, hdeg, hinj, hroot, hder⟩ := core h₁ h₂ hne
  intro R hR
  by_contra hc
  push_neg at hc
  have mP := touch_mem hP
  have mQ := touch_mem hQ
  have n1 : f P ≠ f Q := fun h => hPQ (hinj mP.1 mQ.1 h)
  have n2 : f R ≠ f P := fun h => hc.1 (hinj hR.1 mP.1 h)
  have n3 : f R ≠ f Q := fun h => hc.2 (hinj hR.1 mQ.1 h)
  have cP := count2 hp (hder P dP hP) (hroot P mP)
  have cQ := count2 hp (hder Q dQ hQ) (hroot Q mQ)
  have cR := count1 hp (hroot R hR)
  have hs := sum_count_le (p := p) {f P, f Q, f R}
  rw [Finset.sum_insert (by simp [n1, n2.symm]), Finset.sum_pair n3.symm] at hs
  omega

/-- Same section: `x X - y Y ≥ 1`. -/
lemma minkowski {x y X Y : ℝ} (hx : 0 < x) (h : x ^ 2 - y ^ 2 = 1) (hX : 0 < X) (hH : X ^ 2 - Y ^ 2 = 1) :
    1 ≤ x * X - y * Y := by
  have e : (x * X - y * Y) ^ 2 = 1 + (x * Y - y * X) ^ 2 := by
    linear_combination (X ^ 2 - Y ^ 2) * h + hH
  have hlt : (y * Y) ^ 2 < (x * X) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_lt_mul'' (by linarith) (by linarith) (sq_nonneg y) (sq_nonneg Y)
  have hab := abs_lt_of_sq_lt_sq hlt (le_of_lt (mul_pos hx hX))
  have hp : 0 < x * X - y * Y := by linarith [(abs_lt.1 hab).2]
  nlinarith [sq_nonneg (x * Y - y * X)]

/-! ### Conics V: distances in an orthonormal frame -/

section frame
variable {e n : Pt} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
include he hn hen

lemma dON (V : Pt) (a b a' b' : ℝ) :
    dist (V + a • e + b • n) (V + a' • e + b' • n) ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 := by
  have he2 := norm_sq2 e; have hn2 := norm_sq2 n
  rw [he] at he2; rw [hn] at hn2; rw [inner2] at hen
  rw [dist_sq2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (-(a - a') ^ 2) * he2 + (-(b - b') ^ 2) * hn2 + (2 * (a - a') * (b - b')) * hen

lemma dA (V : Pt) (g x y : ℝ) : dist (V + g • e) (V + x • e + y • n) ^ 2 = (g - x) ^ 2 + y ^ 2 := by
  have := dON he hn hen V g 0 x y
  simpa using this

lemma dB (V : Pt) (g : ℝ) : dist (V + g • e) V ^ 2 = g ^ 2 := by
  have := dON he hn hen V g 0 0 0
  simpa using this

lemma det_en : |det2 e n| = 1 := by
  have he2 := norm_sq2 e; have hn2 := norm_sq2 n
  rw [he] at he2; rw [hn] at hn2; rw [inner2] at hen
  have h : (det2 e n) ^ 2 = 1 := by
    simp only [det2]
    linear_combination (-(n 0 ^ 2 + n 1 ^ 2)) * he2 - hn2 - (e 0 * n 0 + e 1 * n 1) * hen
  rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_one]

end frame

lemma dist_ord {a b : Pt} {y : ℝ} {w : Pt} (hw : ‖w‖ = 1) (h : a = b + y • w) : dist a b ^ 2 = y ^ 2 := by
  rw [h, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]


/-! ### Area of a trapezoid -/

lemma mem3 {p q r : Pt} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    α • p + β • q + γ • r ∈ convexHull ℝ {p, q, r} := by
  have := (convex_convexHull ℝ ({p, q, r} : Set Pt)).sum_mem (t := Finset.univ) (w := ![α, β, γ])
    (z := ![p, q, r]) (by intro i _; fin_cases i <;> simp [hα, hβ, hγ]) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  simpa [Fin.sum_univ_three] using this

lemma psi_aff (κ : ℝ) (t b v w : Pt) {a c : ℝ} (hac : a + c = 1) :
    κ * det2 (t - b) (a • v + c • w - b) =
      a * (κ * det2 (t - b) (v - b)) + c * (κ * det2 (t - b) (w - b)) := by
  simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination κ * ((t 0 - b 0) * b 1 - (t 1 - b 1) * b 0) * hac

lemma conv_ge (κ : ℝ) (t b : Pt) : Convex ℝ {v : Pt | 0 ≤ κ * det2 (t - b) (v - b)} := by
  intro v hv w hw a c ha hc hac
  simp only [Set.mem_setOf_eq] at hv hw ⊢
  rw [psi_aff κ t b v w hac]
  exact add_nonneg (mul_nonneg ha hv) (mul_nonneg hc hw)

lemma conv_le (κ : ℝ) (t b : Pt) : Convex ℝ {v : Pt | κ * det2 (t - b) (v - b) ≤ 0} := by
  intro v hv w hw a c ha hc hac
  simp only [Set.mem_setOf_eq] at hv hw ⊢
  rw [psi_aff κ t b v w hac]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hv) (mul_nonpos_of_nonneg_of_nonpos hc hw)

/-- The trapezoid `b h t z` with `bh ∥ zt` (both along `n`) and `bz` along `e`. -/
lemma trap {b e n h t z : Pt} {p q X : ℝ} (hp : 0 < p) (hq : 0 < q) (hX : 0 < X) (hκ : det2 e n ≠ 0)
    (hh : h = b + p • n) (ht : t = b + X • e + q • n) (hz : z = b + X • e) :
    area (convexHull ℝ {b, h, t, z}) = X * (p + q) * |det2 e n| / 2 := by
  have d1 : det2 (h - b) (t - b) = -(p * X) * det2 e n := by
    rw [hh, ht]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have d2 : det2 (t - b) (z - b) = -(q * X) * det2 e n := by
    rw [ht, hz]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have d3 : det2 (t - b) (h - b) = (p * X) * det2 e n := by
    rw [hh, ht]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have dtt : det2 (t - b) (t - b) = 0 := by simp only [det2]; ring
  have dbb : det2 (t - b) (b - b) = 0 := by rw [sub_self]; simp [det2]
  have i1 : AffineIndependent ℝ ![b, h, t] :=
    affInd_iff.2 (by rw [d1]; exact mul_ne_zero (neg_ne_zero.2 (mul_pos hp hX).ne') hκ)
  have i2 : AffineIndependent ℝ ![b, t, z] :=
    affInd_iff.2 (by rw [d2]; exact mul_ne_zero (neg_ne_zero.2 (mul_pos hq hX).ne') hκ)
  have hκ2 : 0 < det2 e n ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hκ))
  have s1 : convexHull ℝ {b, h, t} ⊆ {v | 0 ≤ det2 e n * det2 (t - b) (v - b)} := by
    refine convexHull_min ?_ (conv_ge _ t b)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [Set.mem_setOf_eq]
    rcases hv with rfl | rfl | rfl
    · rw [dbb, mul_zero]
    · rw [d3]
      have : det2 e n * (p * X * det2 e n) = p * X * det2 e n ^ 2 := by ring
      rw [this]; exact (mul_pos (mul_pos hp hX) hκ2).le
    · rw [dtt, mul_zero]
  have s2 : convexHull ℝ {b, t, z} ⊆ {v | det2 e n * det2 (t - b) (v - b) ≤ 0} := by
    refine convexHull_min ?_ (conv_le _ t b)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [Set.mem_setOf_eq]
    rcases hv with rfl | rfl | rfl
    · rw [dbb, mul_zero]
    · rw [dtt, mul_zero]
    · rw [d2]
      have : det2 e n * (-(q * X) * det2 e n) = -(q * X * det2 e n ^ 2) := by ring
      rw [this]; exact neg_nonpos.2 (mul_pos (mul_pos hq hX) hκ2).le
  have hdisj : Disjoint (interior (convexHull ℝ {b, h, t})) (interior (convexHull ℝ {b, t, z})) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_interior) w ⟨hw1, hw2⟩
    have hz0 : ∀ v ∈ Metric.ball w ε, det2 e n * det2 (t - b) (v - b) = 0 := fun v hv =>
      le_antisymm (s2 (interior_subset (hball hv).2)) (s1 (interior_subset (hball hv).1))
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * (‖n‖ + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hmem : w + δ • n ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, hδ]
      have h2 : ‖n‖ < 2 * (‖n‖ + 1) := by linarith [norm_nonneg n]
      calc ε / (2 * (‖n‖ + 1)) * ‖n‖ < ε / (2 * (‖n‖ + 1)) * (2 * (‖n‖ + 1)) := by
            apply mul_lt_mul_of_pos_left h2; positivity
        _ = ε := by field_simp
    have h1 := hz0 _ hmem
    have h2 := hz0 w (Metric.mem_ball_self hε)
    have key : det2 e n * det2 (t - b) (w + δ • n - b) - det2 e n * det2 (t - b) (w - b) =
        δ * X * det2 e n ^ 2 := by
      rw [ht]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, sub_zero] at key
    have : 0 < δ * X * det2 e n ^ 2 := mul_pos (mul_pos hδ0 hX) hκ2
    linarith
  have hset : convexHull ℝ {b, h, t, z} =
      ⋃ i : Fin 2, convexHull ℝ {![b, b] i, ![h, t] i, ![t, z] i} := by
    ext w
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    constructor
    · intro hw
      rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_insert (Set.insert_nonempty _ _),
        convexHull_pair] at hw
      obtain ⟨b', hb', w1, hw1, a1, c1, ha1, hc1, hac1, rfl⟩ := mem_convexJoin.1 hw
      rw [Set.mem_singleton_iff] at hb'
      subst b'
      obtain ⟨h', hh', w2, hw2, a2, c2, ha2, hc2, hac2, rfl⟩ := mem_convexJoin.1 hw1
      rw [Set.mem_singleton_iff] at hh'
      subst h'
      obtain ⟨a3, c3, ha3, hc3, hac3, rfl⟩ := hw2
      obtain rfl : a1 = 1 - c1 := by linarith
      obtain rfl : a2 = 1 - c2 := by linarith
      obtain rfl : a3 = 1 - c3 := by linarith
      have hc1' : c1 ≤ 1 := by linarith
      have hc2' : c2 ≤ 1 := by linarith
      have hc3' : c3 ≤ 1 := by linarith
      have hs1 : c1 * c2 ≤ 1 := by nlinarith
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = c1 * (1 - c2) * p + c1 * c2 * (1 - c3) * q := ⟨_, rfl⟩
      have hρ0 : 0 ≤ ρ := by
        rw [hρ]
        have := mul_nonneg (mul_nonneg hc1 (sub_nonneg.2 hc2')) hp.le
        have := mul_nonneg (mul_nonneg (mul_nonneg hc1 hc2) (sub_nonneg.2 hc3')) hq.le
        linarith
      by_cases hc : ρ ≤ c1 * c2 * q
      · right
        have e : (1 - c1) • b + c1 • ((1 - c2) • h + c2 • ((1 - c3) • t + c3 • z)) =
            (1 - c1 * c2) • b + (ρ / q) • t + (c1 * c2 - ρ / q) • z := by
          rw [hh, ht, hz, hρ]
          apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> ring
        rw [e]
        exact mem3 (by linarith) (div_nonneg hρ0 hq.le) (sub_nonneg.2 ((div_le_iff₀ hq).2 hc)) (by ring)
      · left
        push_neg at hc
        have e : (1 - c1) • b + c1 • ((1 - c2) • h + c2 • ((1 - c3) • t + c3 • z)) =
            (1 - c1 * c2 - (ρ - c1 * c2 * q) / p) • b + ((ρ - c1 * c2 * q) / p) • h + (c1 * c2) • t := by
          rw [hh, ht, hz, hρ]
          apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> ring
        rw [e]
        have hle : (ρ - c1 * c2 * q) / p ≤ 1 - c1 * c2 := by
          rw [div_le_iff₀ hp, hρ]
          nlinarith [mul_nonneg (sub_nonneg.2 hc1') hp.le, mul_nonneg (mul_nonneg (mul_nonneg hc1 hc2) hc3) hq.le]
        exact mem3 (by linarith) (div_nonneg (by linarith) hp.le) (mul_nonneg hc1 hc2) (by ring)
    · rintro (hw | hw)
      · exact convexHull_mono (by intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢; tauto) hw
      · exact convexHull_mono (by intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢; tauto) hw
  have hind : ∀ i : Fin 2, AffineIndependent ℝ ![![b, b] i, ![h, t] i, ![t, z] i] := by
    intro i; fin_cases i
    · exact i1
    · exact i2
  have hdisjF : Pairwise fun i j : Fin 2 =>
      Disjoint (interior (convexHull ℝ {![b, b] i, ![h, t] i, ![t, z] i}))
        (interior (convexHull ℝ {![b, b] j, ![h, t] j, ![t, z] j})) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  rw [hset, area_union ![b, b] ![h, t] ![t, z] hind hdisjF, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [d1, d2, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos (mul_pos hp hX), abs_of_pos (mul_pos hq hX)]
  ring

/-! ### Cutting off of an area -/

lemma par_core {O A B E X Y : Pt} (hab : det2 (A - O) (B - O) ≠ 0) (hE : E = A + B - O)
    {α β : ℝ} (hX : X = O + α • (A - O)) (hY : Y = O + β • (B - O))
    (hc : Collinear ℝ ({E, X, Y} : Set Pt)) :
    dist A X * dist B Y = dist O A * dist O B := by
  have hdet : det2 (X - E) (Y - E) = 0 := by
    by_contra h
    exact (affineIndependent_iff_not_collinear_set.1 (affInd_iff.2 h)) hc
  have key : ((α - 1) * (β - 1) - 1) * det2 (A - O) (B - O) = 0 := by
    rw [hX, hY, hE] at hdet
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hdet ⊢
    linear_combination hdet
  have hαβ : (α - 1) * (β - 1) = 1 := by
    have := (mul_eq_zero.1 key).resolve_right hab; linarith
  have d1 : dist A X = |α - 1| * ‖O - A‖ := by
    rw [hX, dist_eq_norm, show A - (O + α • (A - O)) = (α - 1) • (O - A) by module, norm_smul,
      Real.norm_eq_abs]
  have d2 : dist B Y = |β - 1| * ‖O - B‖ := by
    rw [hY, dist_eq_norm, show B - (O + β • (B - O)) = (β - 1) • (O - B) by module, norm_smul,
      Real.norm_eq_abs]
  rw [d1, d2, dist_eq_norm, dist_eq_norm]
  calc |α - 1| * ‖O - A‖ * (|β - 1| * ‖O - B‖) = |(α - 1) * (β - 1)| * (‖O - A‖ * ‖O - B‖) := by
        rw [abs_mul]; ring
    _ = ‖O - A‖ * ‖O - B‖ := by rw [hαβ, abs_one, one_mul]

end Hb

/-! ## Conics IV.51–57 -/

/-- apollonius-conics-books-i-iv-iv-51 (Conics IV.51): "If a hyperbola touches each of the opposite sections, the
section opposite to it will meet neither of the opposite sections." The opposite sections are `br O u v`,
`br O (-u) v`; the hyperbola is `br O' u' v'`, touching them at `P` and `Q`; its opposite is `br O' (-u') v'`. -/
def c26 : Prop :=
  ∀ O u v O' u' v' : Pt, LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u', v'] →
    Hb.opp O u v ≠ Hb.opp O' u' v' →
    ∀ P Q dP dQ : Pt,
      P ∈ Hb.br O' u' v' → P ∈ Hb.br O u v → Hb.touch O' u' v' O u v P dP →
      Q ∈ Hb.br O' u' v' → Q ∈ Hb.br O (-u) v → Hb.touch O' u' v' O u v Q dQ →
      ∀ R ∈ Hb.br O' (-u') v', R ∉ Hb.br O u v ∧ R ∉ Hb.br O (-u) v

/-- apollonius-conics-books-i-iv-iv-52 (Conics IV.52): "If each of the opposite sections touches each of [other]
opposite sections at one point, having the concavities the same way, they will not meet at another point." -/
def c27 : Prop :=
  ∀ O₁ u₁ v₁ O₂ u₂ v₂ : Pt, LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
    Hb.opp O₁ u₁ v₁ ≠ Hb.opp O₂ u₂ v₂ →
    ∀ P Q dP dQ : Pt,
      P ∈ Hb.br O₁ u₁ v₁ → P ∈ Hb.br O₂ u₂ v₂ → Hb.touch O₁ u₁ v₁ O₂ u₂ v₂ P dP →
      Hb.sameSide (Hb.br O₁ u₁ v₁) (Hb.br O₂ u₂ v₂) P dP →
      Q ∈ Hb.br O₁ (-u₁) v₁ → Q ∈ Hb.br O₂ (-u₂) v₂ → Hb.touch O₁ u₁ v₁ O₂ u₂ v₂ Q dQ →
      Hb.sameSide (Hb.br O₁ (-u₁) v₁) (Hb.br O₂ (-u₂) v₂) Q dQ →
      ∀ R ∈ Hb.opp O₁ u₁ v₁ ∩ Hb.opp O₂ u₂ v₂, R = P ∨ R = Q

/-- apollonius-conics-books-i-iv-iv-53 (Conics IV.53): "If a hyperbola touches one of the opposite sections at two
points, the section opposite to it will not meet the other of the opposite sections." -/
def c28 : Prop :=
  ∀ O u v O' u' v' : Pt, LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u', v'] →
    Hb.opp O u v ≠ Hb.opp O' u' v' →
    ∀ P Q dP dQ : Pt, P ≠ Q →
      P ∈ Hb.br O' u' v' → P ∈ Hb.br O u v → Hb.touch O' u' v' O u v P dP →
      Q ∈ Hb.br O' u' v' → Q ∈ Hb.br O u v → Hb.touch O' u' v' O u v Q dQ →
      ∀ R ∈ Hb.br O' (-u') v', R ∉ Hb.br O (-u) v

/-- apollonius-conics-books-i-iv-iv-54 (Conics IV.54): "If a hyperbola touches one of the opposite sections, having
its convexities reversed, the section opposite to it will not meet the other of the opposite sections." -/
def c29 : Prop :=
  ∀ O u v O' u' v' : Pt, LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u', v'] →
    Hb.opp O u v ≠ Hb.opp O' u' v' →
    ∀ P d : Pt, P ∈ Hb.br O u v → P ∈ Hb.br O' u' v' → Hb.touch O u v O' u' v' P d →
      Hb.oppSide (Hb.br O u v) (Hb.br O' u' v') P d →
      ∀ R ∈ Hb.br O' (-u') v', R ∉ Hb.br O (-u) v

/-- apollonius-conics-books-i-iv-iv-55 (Conics IV.55): "Opposite sections do not cut opposite sections in more
than four points." -/
def c30 : Prop :=
  ∀ O₁ u₁ v₁ O₂ u₂ v₂ : Pt, LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
    Hb.opp O₁ u₁ v₁ ≠ Hb.opp O₂ u₂ v₂ →
    ∀ F : Finset Pt, ↑F ⊆ Hb.opp O₁ u₁ v₁ ∩ Hb.opp O₂ u₂ v₂ → F.card ≤ 4

/-- apollonius-conics-books-i-iv-iv-56 (Conics IV.56): "If opposite sections touch opposite sections at one point,
they will not meet at more than two other points." -/
def c31 : Prop :=
  ∀ O₁ u₁ v₁ O₂ u₂ v₂ : Pt, LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
    Hb.opp O₁ u₁ v₁ ≠ Hb.opp O₂ u₂ v₂ →
    ∀ P d : Pt, Hb.touch O₁ u₁ v₁ O₂ u₂ v₂ P d →
    ∀ F : Finset Pt, ↑F ⊆ Hb.opp O₁ u₁ v₁ ∩ Hb.opp O₂ u₂ v₂ → P ∉ F → F.card ≤ 2

/-- apollonius-conics-books-i-iv-iv-57 (Conics IV.57): "If opposite sections touch opposite sections at two
points, they will not meet at another point." -/
def c32 : Prop :=
  ∀ O₁ u₁ v₁ O₂ u₂ v₂ : Pt, LinearIndependent ℝ ![u₁, v₁] → LinearIndependent ℝ ![u₂, v₂] →
    Hb.opp O₁ u₁ v₁ ≠ Hb.opp O₂ u₂ v₂ →
    ∀ P Q dP dQ : Pt, P ≠ Q → Hb.touch O₁ u₁ v₁ O₂ u₂ v₂ P dP → Hb.touch O₁ u₁ v₁ O₂ u₂ v₂ Q dQ →
      ∀ R ∈ Hb.opp O₁ u₁ v₁ ∩ Hb.opp O₂ u₂ v₂, R = P ∨ R = Q

theorem c26_true : c26 := by
  intro O u v O' u' v' h h' hne P Q dP dQ hPH hPA htP hQH hQB htQ R hR
  have hD := Hb.det_ne h
  have hD' := Hb.det_ne h'
  have hPQ : P ≠ Q := by rintro rfl; exact Hb.br_disj hD hPA hQB
  have key := Hb.two_touch h' h (Ne.symm hne) hPQ htP htQ
  constructor
  · intro hRA
    rcases key R ⟨Hb.brn_sub hR, Hb.br_sub hRA⟩ with rfl | rfl
    · exact Hb.br_disj hD' hPH hR
    · exact Hb.br_disj hD' hQH hR
  · intro hRB
    rcases key R ⟨Hb.brn_sub hR, Hb.brn_sub hRB⟩ with rfl | rfl
    · exact Hb.br_disj hD' hPH hR
    · exact Hb.br_disj hD' hQH hR

theorem c27_true : c27 := by
  intro O₁ u₁ v₁ O₂ u₂ v₂ h₁ h₂ hne P Q dP dQ hP1 _ htP _ hQ1 _ htQ _
  have hPQ : P ≠ Q := by rintro rfl; exact Hb.br_disj (Hb.det_ne h₁) hP1 hQ1
  exact Hb.two_touch h₁ h₂ hne hPQ htP htQ

theorem c28_true : c28 := by
  intro O u v O' u' v' h h' hne P Q dP dQ hPQ hPH _ htP hQH _ htQ R hR hRB
  have hD' := Hb.det_ne h'
  rcases Hb.two_touch h' h (Ne.symm hne) hPQ htP htQ R ⟨Hb.brn_sub hR, Hb.brn_sub hRB⟩ with rfl | rfl
  · exact Hb.br_disj hD' hPH hR
  · exact Hb.br_disj hD' hQH hR

theorem c29_true : c29 := by
  intro O u v O' u' v' h h' _ P d hPA hPH ht hside R hRH hRB
  have hD := Hb.det_ne h
  have hD' := Hb.det_ne h'
  obtain ⟨x, y, x', y', hP, hxy, hP', hxy', hd, hdd⟩ := ht
  obtain ⟨xa, ya, hPa, -, hxa⟩ := hPA
  obtain ⟨xh, yh, hPh, -, hxh⟩ := hPH
  have hx : 0 < x := by rw [(Hb.xcoord hD hP hPa).1]; exact hxa
  have hx' : 0 < x' := by rw [(Hb.xcoord hD' hP' hPh).1]; exact hxh
  have g1 : ∀ X Y : ℝ, det2 d (O + X • u + Y • v - P) = (1 - (x * X - y * Y)) * det2 u v := by
    intro X Y; rw [hd, hP]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hxy
  have g2 : ∀ X Y : ℝ, det2 (y' • u' + x' • v') (O' + X • u' + Y • v' - P) =
      (1 - (x' * X - y' * Y)) * det2 u' v' := by
    intro X Y; rw [hP']
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u' 0 * v' 1 - u' 1 * v' 0) * hxy'
  -- the tangent `d` is not zero
  have hd0 : d ≠ 0 := by
    intro h0
    rw [hd] at h0
    have := (LinearIndependent.pair_iff.1 h) y x h0
    linarith [this.2]
  -- the second side function is a multiple of the first
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ w : Pt, det2 (y' • u' + x' • v') w = κ * det2 d w := by
    by_cases h0 : d 0 = 0
    · have h1 : d 1 ≠ 0 := by
        intro h1; exact hd0 (ext2 (by simpa using h0) (by simpa using h1))
      refine ⟨(y' • u' + x' • v') 1 / d 1, fun w => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff h1]
      simp only [det2] at hdd ⊢
      linear_combination (-(w 1)) * hdd
    · refine ⟨(y' • u' + x' • v') 0 / d 0, fun w => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      simp only [det2] at hdd ⊢
      linear_combination (-(w 0)) * hdd
  -- points of the two sections with a strict sign
  have hyx : -x < y ∧ y < x := by
    constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith
  have hyx' : -x' < y' ∧ y' < x' := by
    constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith
  have gA0 := g1 ((5 * x + 3 * y) / 4) ((3 * x + 5 * y) / 4)
  have hR0 : O + ((5 * x + 3 * y) / 4) • u + ((3 * x + 5 * y) / 4) • v ∈ Hb.br O u v :=
    ⟨_, _, rfl, by linear_combination hxy, by linarith⟩
  have gH1 := g2 ((5 * x' + 3 * y') / 4) ((3 * x' + 5 * y') / 4)
  have hR1 : O' + ((5 * x' + 3 * y') / 4) • u' + ((3 * x' + 5 * y') / 4) • v' ∈ Hb.br O' u' v' :=
    ⟨_, _, rfl, by linear_combination hxy', by linarith⟩
  have v0 : 1 - (x * ((5 * x + 3 * y) / 4) - y * ((3 * x + 5 * y) / 4)) = -(1 / 4) := by
    linear_combination (-(5 / 4 : ℝ)) * hxy
  have v1 : 1 - (x' * ((5 * x' + 3 * y') / 4) - y' * ((3 * x' + 5 * y') / 4)) = -(1 / 4) := by
    linear_combination (-(5 / 4 : ℝ)) * hxy'
  rw [v0] at gA0; rw [v1] at gH1
  rw [hκ] at gH1
  -- R on the opposite sections
  obtain ⟨Xh, Yh, hRh, hXYh, hXh⟩ := hRH
  obtain ⟨Xb, Yb, hRb, hXYb, hXb⟩ := hRB
  have hRh' : R = O' + (-Xh) • u' + Yh • v' := by rw [hRh]; module
  have hRb' : R = O + (-Xb) • u + Yb • v := by rw [hRb]; module
  have gB := g1 (-Xb) Yb
  rw [← hRb'] at gB
  have gH := g2 (-Xh) Yh
  rw [← hRh', hκ] at gH
  have tB : 2 ≤ 1 - (x * -Xb - y * Yb) := by
    have := Hb.minkowski hx hxy hXb (Y := -Yb) (by linear_combination hXYb); linarith
  have tH : 2 ≤ 1 - (x' * -Xh - y' * Yh) := by
    have := Hb.minkowski hx' hxy' hXh (Y := -Yh) (by linear_combination hXYh); linarith
  set gR := det2 d (R - P)
  set g1v := det2 d (O' + ((5 * x' + 3 * y') / 4) • u' + ((3 * x' + 5 * y') / 4) • v' - P)
  have hprod : (κ * g1v) * (κ * gR) < 0 := by
    rw [gH1, gH]
    have hsq : 0 < det2 u' v' ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD'))
    have : -(1 / 4) * det2 u' v' * ((1 - (x' * -Xh - y' * Yh)) * det2 u' v') =
        -(1 / 4 * (1 - (x' * -Xh - y' * Yh))) * det2 u' v' ^ 2 := by ring
    rw [this]; exact mul_neg_of_neg_of_pos (by linarith) hsq
  have hneg : g1v * gR < 0 := by
    have : κ ^ 2 * (g1v * gR) < 0 := by
      rw [show κ ^ 2 * (g1v * gR) = (κ * g1v) * (κ * gR) by ring]; exact hprod
    exact neg_of_mul_neg_right this (sq_nonneg κ)
  rcases hside with ⟨hA, hH⟩ | ⟨hA, hH⟩
  · have a0 := hA _ hR0
    rw [gA0] at a0
    have hDn : det2 u v < 0 := by
      rcases lt_or_gt_of_ne hD with h1 | h1
      · exact h1
      · linarith
    have : gR < 0 := by rw [gB]; exact mul_neg_of_pos_of_neg (by linarith) hDn
    have h1 := hH _ hR1
    have := mul_nonneg_of_nonpos_of_nonpos h1 this.le
    linarith
  · have a0 := hA _ hR0
    rw [gA0] at a0
    have hDp : 0 < det2 u v := by
      rcases lt_or_gt_of_ne hD with h1 | h1
      · linarith
      · exact h1
    have : 0 < gR := by rw [gB]; exact mul_pos (by linarith) hDp
    have h1 := hH _ hR1
    have := mul_nonneg h1 this.le
    linarith

theorem c30_true : c30 := by
  intro O₁ u₁ v₁ O₂ u₂ v₂ h₁ h₂ hne F hF
  obtain ⟨p, f, hp, hdeg, hinj, hroot, -⟩ := Hb.core h₁ h₂ hne
  have hinjF : Set.InjOn f F := hinj.mono (fun x hx => (hF hx).1)
  rw [← Finset.card_image_of_injOn hinjF]
  have hs := Hb.sum_count_le (p := p) (F.image f)
  have : (F.image f).card ≤ ∑ t ∈ F.image f, p.roots.count t := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 ht
    exact Hb.count1 hp (hroot P (hF hP))
  omega

theorem c31_true : c31 := by
  intro O₁ u₁ v₁ O₂ u₂ v₂ h₁ h₂ hne P d ht F hF hPF
  obtain ⟨p, f, hp, hdeg, hinj, hroot, hder⟩ := Hb.core h₁ h₂ hne
  have mP := Hb.touch_mem ht
  have hinjF : Set.InjOn f F := hinj.mono (fun x hx => (hF hx).1)
  have hnot : f P ∉ F.image f := by
    intro hm
    obtain ⟨Q, hQ, hfQ⟩ := Finset.mem_image.1 hm
    have := hinj (hF hQ).1 mP.1 hfQ
    exact hPF (this ▸ hQ)
  have hs := Hb.sum_count_le (p := p) (insert (f P) (F.image f))
  rw [Finset.sum_insert hnot] at hs
  have cP := Hb.count2 hp (hder P d ht) (hroot P mP)
  have : (F.image f).card ≤ ∑ t ∈ F.image f, p.roots.count t := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ht
    exact Hb.count1 hp (hroot Q (hF hQ))
  rw [Finset.card_image_of_injOn hinjF] at this
  omega

theorem c32_true : c32 := by
  intro O₁ u₁ v₁ O₂ u₂ v₂ h₁ h₂ hne P Q dP dQ hPQ htP htQ
  exact Hb.two_touch h₁ h₂ hne hPQ htP htQ

/-! ## Fragments -/

/-- apollonius-conics-books-i-iv-fr59-eccentric (Ptolemy, *Syntaxis* XII.1): "if, under the eccentric hypothesis
(possible only for the three planets that reach every elongation from the sun), the centre of the eccentric moves
about the centre of the zodiac in the order of the signs with the speed of the sun, and the star on the eccentric
about its centre in the reverse order with the speed of the anomaly, and a straight line is drawn through the
centre of the zodiac, that is the eye, cutting the eccentric circle so that half of the whole of it has to the
lesser of the segments made by the eye the ratio of the speed of the eccentric to the speed of the star, then the
star, when at the point where the line cuts the perigee arc of the eccentric, will make the appearance of a
station." `Q` is the other end of the chord through the eye and the star `P` at time `t₀`; `EP < EQ`. -/
def c33 : Prop :=
  ∀ e R ω₁ ω₂ α φ t₀ qx qy : ℝ, 0 < e → e < R → 0 < ω₁ → 0 < ω₂ →
    (qx - e * cos (ω₁ * t₀ + α)) ^ 2 + (qy - e * sin (ω₁ * t₀ + α)) ^ 2 = R ^ 2 →
    (qx ≠ Hb.plx e R ω₁ ω₂ α φ t₀ ∨ qy ≠ Hb.ply e R ω₁ ω₂ α φ t₀) →
    (∃ μ : ℝ, qx = μ * Hb.plx e R ω₁ ω₂ α φ t₀ ∧ qy = μ * Hb.ply e R ω₁ ω₂ α φ t₀) →
    Hb.plx e R ω₁ ω₂ α φ t₀ ^ 2 + Hb.ply e R ω₁ ω₂ α φ t₀ ^ 2 < qx ^ 2 + qy ^ 2 →
    √((qx - Hb.plx e R ω₁ ω₂ α φ t₀) ^ 2 + (qy - Hb.ply e R ω₁ ω₂ α φ t₀) ^ 2) / 2 /
      √(Hb.plx e R ω₁ ω₂ α φ t₀ ^ 2 + Hb.ply e R ω₁ ω₂ α φ t₀ ^ 2) = ω₁ / ω₂ →
    Hb.plx e R ω₁ ω₂ α φ t₀ * deriv (Hb.ply e R ω₁ ω₂ α φ) t₀ -
      Hb.ply e R ω₁ ω₂ α φ t₀ * deriv (Hb.plx e R ω₁ ω₂ α φ) t₀ = 0

theorem c33_true : c33 := by
  intro e R ω₁ ω₂ α φ t₀ qx qy he heR hω₁ hω₂ hQ hne hμ hlt hratio
  have h1 : HasDerivAt (fun t => ω₁ * t + α) ω₁ t₀ := by
    simpa using ((hasDerivAt_id' t₀).const_mul ω₁).add_const α
  have h2 : HasDerivAt (fun t => ω₁ * t + α + φ - ω₂ * t) (ω₁ - ω₂) t₀ := by
    exact ((h1.add_const φ).sub ((hasDerivAt_id' t₀).const_mul ω₂)).congr_deriv (by ring)
  have dx : HasDerivAt (Hb.plx e R ω₁ ω₂ α φ)
      (-(e * sin (ω₁ * t₀ + α) * ω₁) - R * sin (ω₁ * t₀ + α + φ - ω₂ * t₀) * (ω₁ - ω₂)) t₀ := by
    exact ((h1.cos.const_mul e).add (h2.cos.const_mul R)).congr_deriv (by ring)
  have dy : HasDerivAt (Hb.ply e R ω₁ ω₂ α φ)
      (e * cos (ω₁ * t₀ + α) * ω₁ + R * cos (ω₁ * t₀ + α + φ - ω₂ * t₀) * (ω₁ - ω₂)) t₀ := by
    exact ((h1.sin.const_mul e).add (h2.sin.const_mul R)).congr_deriv (by ring)
  rw [dx.deriv, dy.deriv]
  obtain ⟨μ, rfl, rfl⟩ := hμ
  simp only [Hb.plx, Hb.ply] at *
  set c₁ := cos (ω₁ * t₀ + α)
  set s₁ := sin (ω₁ * t₀ + α)
  set c₂ := cos (ω₁ * t₀ + α + φ - ω₂ * t₀)
  set s₂ := sin (ω₁ * t₀ + α + φ - ω₂ * t₀)
  have p1 : s₁ ^ 2 + c₁ ^ 2 = 1 := sin_sq_add_cos_sq _
  have p2 : s₂ ^ 2 + c₂ ^ 2 = 1 := sin_sq_add_cos_sq _
  set X := e * c₁ + R * c₂
  set Y := e * s₁ + R * s₂
  have hμ1 : μ ≠ 1 := by
    rintro rfl; rcases hne with h | h <;> exact h (one_mul _)
  have hN : 0 < X ^ 2 + Y ^ 2 := by
    rcases (add_nonneg (sq_nonneg X) (sq_nonneg Y)).lt_or_eq with h | h
    · exact h
    · have e1 : (μ * X) ^ 2 + (μ * Y) ^ 2 = μ ^ 2 * (X ^ 2 + Y ^ 2) := by ring
      rw [e1, ← h] at hlt; simp at hlt
  have hkey0 : (μ - 1) * ((μ + 1) * (X ^ 2 + Y ^ 2) - 2 * (X * (e * c₁) + Y * (e * s₁))) = 0 := by
    linear_combination hQ - R ^ 2 * p2
  have hkey : (μ + 1) * (X ^ 2 + Y ^ 2) = 2 * (X * (e * c₁) + Y * (e * s₁)) := by
    have := (mul_eq_zero.1 hkey0).resolve_left (sub_ne_zero.2 hμ1); linarith
  have hNM : X ^ 2 + Y ^ 2 - 2 * (X * (e * c₁) + Y * (e * s₁)) = R ^ 2 - e ^ 2 := by
    linear_combination R ^ 2 * p2 - e ^ 2 * p1
  have hμneg : μ < -1 := by
    have hR2 : 0 < R ^ 2 - e ^ 2 := by nlinarith
    have hm0 : μ < 0 := by nlinarith
    have : 1 < μ ^ 2 := by nlinarith
    nlinarith
  have hsq : (μ * X - X) ^ 2 + (μ * Y - Y) ^ 2 = (1 - μ) ^ 2 * (X ^ 2 + Y ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hratio
  have hsN : 0 < √(X ^ 2 + Y ^ 2) := Real.sqrt_pos.2 hN
  have hω : ω₂ * (1 - μ) = 2 * ω₁ := by
    field_simp at hratio; linarith
  linear_combination (-((X ^ 2 + Y ^ 2) / 2)) * hω + (-(ω₂ / 2)) * hkey

/-! apollonius-conics-books-i-iv-fr62 (Fragmentum mathematicum Bobiense): "The ancients supposed that the ignition
takes place about the centre of the mirror; Apollonius very properly showed this to be false in his work on
mirrors, and explained where the burning will take place in his work on the burning-mirror." Not statable: a claim
about where burning occurs (the physical world) and a report of what Apollonius showed; the place is not given. -/

/-! ## Conics V.1–8 -/

/-- apollonius-conics-books-v-vii-v-1 (Conics V.1): "If in a hyperbola or ellipse half the parameter belonging to
a diameter is erected as a perpendicular at the end of the diameter, and from its end a line is drawn to the
centre of the section, and from a point of the section an ordinate to the diameter, then the square on this
ordinate equals twice the quadrilateral" `bhtz` (`zt` drawn from the foot `z` parallel to `bh`, meeting `dh` at
`t`). For the ellipse the foot lies between the vertex and the centre, as in the figure (V.2, V.3 treat the other
cases). "Ellipse" excludes the circle, which Apollonius names separately. -/
def c35 : Prop :=
  ∀ (b e n w d z a h t : Pt) (ℓ D x y : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → ‖w‖ = 1 →
    LinearIndependent ℝ ![e, w] → 0 < ℓ → 0 < D → 0 < x →
    ((d = b - (D / 2) • e ∧ y ^ 2 = ℓ * x + ℓ / D * x ^ 2) ∨
      (d = b + (D / 2) • e ∧ x < D / 2 ∧ y ^ 2 = ℓ * x - ℓ / D * x ^ 2 ∧
        ¬ ∃ (c : Pt) (r : ℝ), {P : Pt | ∃ p q : ℝ, P = b + p • e + q • w ∧ q ^ 2 = ℓ * p - ℓ / D * p ^ 2} =
          Metric.sphere c r)) →
    z = b + x • e → a = z + y • w → h = b + (ℓ / 2) • n →
    t ∈ line[ℝ, d, h] → (∃ r : ℝ, t = z + r • n) →
    dist a z ^ 2 = 2 * area (convexHull ℝ {b, h, t, z})

/-- apollonius-conics-books-v-vii-v-2 (Conics V.2): "If the ordinate in the ellipse passes through the centre `d`,
the square on `ad` equals twice the triangle" on the half-parameter `bh` and the centre. The ellipse is not a
circle. -/
def c36 : Prop :=
  ∀ (b e n w d a h : Pt) (ℓ D y : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → ‖w‖ = 1 →
    LinearIndependent ℝ ![e, w] → 0 < ℓ → 0 < D →
    (¬ ∃ (c : Pt) (r : ℝ), {P : Pt | ∃ p q : ℝ, P = b + p • e + q • w ∧ q ^ 2 = ℓ * p - ℓ / D * p ^ 2} =
        Metric.sphere c r) →
    d = b + (D / 2) • e → a = d + y • w → h = b + (ℓ / 2) • n →
    y ^ 2 = ℓ * (D / 2) - ℓ / D * (D / 2) ^ 2 →
    dist a d ^ 2 = 2 * area (convexHull ℝ {b, h, d})

/-- apollonius-conics-books-v-vii-v-3 (Conics V.3): "If the ordinate in the ellipse falls on the other side of the
centre `d`, as `az`, and half the parameter is taken, the line `hd` drawn and produced, and from `z` a parallel to
`bh`, `zf`, drawn to meet it, then the square on `az` equals twice the difference of the two triangles `bhd` and
`dzf`." The ellipse is not a circle. -/
def c37 : Prop :=
  ∀ (b e n w d z a h f : Pt) (ℓ D x y : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → ‖w‖ = 1 →
    LinearIndependent ℝ ![e, w] → 0 < ℓ → 0 < D →
    (¬ ∃ (c : Pt) (r : ℝ), {P : Pt | ∃ p q : ℝ, P = b + p • e + q • w ∧ q ^ 2 = ℓ * p - ℓ / D * p ^ 2} =
        Metric.sphere c r) → D / 2 < x → x < D →
    d = b + (D / 2) • e → z = b + x • e → a = z + y • w → h = b + (ℓ / 2) • n →
    y ^ 2 = ℓ * x - ℓ / D * x ^ 2 → f ∈ line[ℝ, h, d] → (∃ r : ℝ, f = z + r • n) →
    dist a z ^ 2 = 2 * (area (convexHull ℝ {b, h, d}) - area (convexHull ℝ {d, z, f}))

/-- apollonius-conics-books-v-vii-v-4 (Conics V.4): "If a point is taken on the axis of a parabola whose distance
from the vertex equals half the parameter, and lines are drawn from it to the section, the shortest of them is the
line to the vertex; those nearer to it are shorter than those farther, and their squares exceed the square of the
shortest by the square of the abscissa cut off towards the vertex by the ordinate from the end of each line." -/
def c38 : Prop :=
  ∀ (V e n G : Pt) (ℓ : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → 0 < ℓ → G = V + (ℓ / 2) • e →
    (∀ x y : ℝ, y ^ 2 = ℓ * x → dist G V ≤ dist G (V + x • e + y • n)) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = ℓ * x₁ → y₂ ^ 2 = ℓ * x₂ → x₁ < x₂ →
      dist G (V + x₁ • e + y₁ • n) < dist G (V + x₂ • e + y₂ • n)) ∧
    (∀ x y : ℝ, y ^ 2 = ℓ * x → dist G (V + x • e + y • n) ^ 2 = dist G V ^ 2 + x ^ 2)

/-- apollonius-conics-books-v-vii-v-5 (Conics V.5): "If a point is taken on the axis of the hyperbola at a distance
from the vertex equal to half the parameter, the same holds as for the parabola, except that the excess of the
squares of the lines over the square of the shortest equals a rectangle on the line between the foot of the
ordinate and the vertex, similar to the rectangle contained by the transverse diameter and a line equal to the sum
of the transverse diameter and the parameter, the transverse diameter corresponding to that line." -/
def c39 : Prop :=
  ∀ (V e n G : Pt) (ℓ D : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → 0 < ℓ → 0 < D →
    G = V + (ℓ / 2) • e →
    (∀ x y : ℝ, 0 ≤ x → y ^ 2 = ℓ * x + ℓ / D * x ^ 2 → dist G V ≤ dist G (V + x • e + y • n)) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → y₁ ^ 2 = ℓ * x₁ + ℓ / D * x₁ ^ 2 →
      y₂ ^ 2 = ℓ * x₂ + ℓ / D * x₂ ^ 2 → x₁ < x₂ →
      dist G (V + x₁ • e + y₁ • n) < dist G (V + x₂ • e + y₂ • n)) ∧
    (∀ x y : ℝ, 0 ≤ x → y ^ 2 = ℓ * x + ℓ / D * x ^ 2 →
      dist G (V + x • e + y • n) ^ 2 = dist G V ^ 2 + x * (x * (D + ℓ) / D))

/-- apollonius-conics-books-v-vii-v-6 (Conics V.6): "If the section is an ellipse and the axis its major axis, the
rest as before, the shortest of the lines drawn from that point is the one equal to half the parameter, the longest
the remainder of the axis; of the others, those nearer the shortest are shorter than those farther, and the square
of each exceeds the square of the shortest by a rectangle on the line between the foot of its ordinate and the
vertex, similar to the rectangle whose sides are the transverse diameter and its difference from the parameter, the
transverse diameter corresponding to that line." -/
def c40 : Prop :=
  ∀ (V e n G V' : Pt) (ℓ D : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → 0 < ℓ → ℓ < D →
    G = V + (ℓ / 2) • e → V' = V + D • e →
    (∀ x y : ℝ, y ^ 2 = ℓ * x - ℓ / D * x ^ 2 →
      dist G V ≤ dist G (V + x • e + y • n) ∧ dist G (V + x • e + y • n) ≤ dist G V') ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = ℓ * x₁ - ℓ / D * x₁ ^ 2 → y₂ ^ 2 = ℓ * x₂ - ℓ / D * x₂ ^ 2 → x₁ < x₂ →
      dist G (V + x₁ • e + y₁ • n) < dist G (V + x₂ • e + y₂ • n)) ∧
    (∀ x y : ℝ, y ^ 2 = ℓ * x - ℓ / D * x ^ 2 →
      dist G (V + x • e + y • n) ^ 2 = dist G V ^ 2 + x * (x * (D - ℓ) / D))

/-- apollonius-conics-books-v-vii-v-7 (Conics V.7): "If on the said shortest line, in any of the three sections, a
point is taken and lines are drawn from it to the section, the shortest of them is the line between this point and
the vertex of the section, and of the others drawn in this half of the section those nearer it are shorter than
those farther." `κ = 0, 1/D, -1/D` give the parabola, the hyperbola and the ellipse (about its major axis); `H` is on
the shortest line `VG`, `VG = ℓ/2`. -/
def c41 : Prop :=
  ∀ (V e n H : Pt) (ℓ D h κ : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → 0 < ℓ → 0 < D → 0 < h →
    h ≤ ℓ / 2 → H = V + h • e → (κ = 0 ∨ κ = 1 / D ∨ (κ = -(1 / D) ∧ ℓ < D)) →
    (∀ x y : ℝ, 0 ≤ x → y ^ 2 = ℓ * x + κ * ℓ * x ^ 2 → dist H V ≤ dist H (V + x • e + y • n)) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → y₁ ^ 2 = ℓ * x₁ + κ * ℓ * x₁ ^ 2 →
      y₂ ^ 2 = ℓ * x₂ + κ * ℓ * x₂ ^ 2 → x₁ < x₂ →
      dist H (V + x₁ • e + y₁ • n) < dist H (V + x₂ • e + y₂ • n))

/-- apollonius-conics-books-v-vii-v-8 (Conics V.8): "If a point is taken on the axis of the parabola whose distance
from the vertex is greater than half the parameter, and from it a line equal to half the parameter is cut off
towards the vertex, the ordinate at its end produced to the section, and from that point a line drawn to the point
taken, this line is the shortest of the lines from that point to the section, of the others on both sides of it the
nearer are shorter than the farther, and the square of each exceeds the square of the shortest by the square of the
line between the feet of their two ordinates on the axis." -/
def c42 : Prop :=
  ∀ (V e n G P₀ : Pt) (ℓ g y₀ : ℝ), ‖e‖ = 1 → ‖n‖ = 1 → inner ℝ e n = 0 → 0 < ℓ → ℓ / 2 < g →
    G = V + g • e → 0 < y₀ → y₀ ^ 2 = ℓ * (g - ℓ / 2) → P₀ = V + (g - ℓ / 2) • e + y₀ • n →
    (∀ x y : ℝ, y ^ 2 = ℓ * x → dist G P₀ ≤ dist G (V + x • e + y • n)) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → y₁ ^ 2 = ℓ * x₁ → y₂ ^ 2 = ℓ * x₂ → g - ℓ / 2 ≤ x₁ → x₁ < x₂ →
      dist G (V + x₁ • e + y₁ • n) < dist G (V + x₂ • e + y₂ • n)) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → y₁ ^ 2 = ℓ * x₁ → y₂ ^ 2 = ℓ * x₂ → x₂ < x₁ → x₁ ≤ g - ℓ / 2 →
      dist G (V + x₁ • e + y₁ • n) < dist G (V + x₂ • e + y₂ • n)) ∧
    (∀ x y : ℝ, y ^ 2 = ℓ * x →
      dist G (V + x • e + y • n) ^ 2 = dist G P₀ ^ 2 + (x - (g - ℓ / 2)) ^ 2)

theorem c35_true : c35 := by
  intro b e n w d z a h t ℓ D x y he hn hen hw _ hℓ hD hx hcase hz ha hh ht htr
  rw [Hb.dist_ord hw ha]
  obtain ⟨r, hr⟩ := htr
  obtain ⟨s, hs⟩ := mem_line_iff.1 ht
  have hk := Hb.det_en he hn hen
  have hk0 : det2 e n ≠ 0 := by intro h0; rw [h0, abs_zero] at hk; norm_num at hk
  have heq : z + r • n = d + s • (h - d) := by rw [← hr, ← hs]
  subst hr hz hh
  have e1 := congrArg (fun p => det2 (p - b) n) heq
  have e2 := congrArg (fun p => det2 e (p - b)) heq
  rcases hcase with ⟨hd, hy⟩ | ⟨hd, hxD, hy, -⟩
  · subst hd
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
    have q1 : (x - (s - 1) * (D / 2)) * det2 e n = 0 := by simp only [det2]; linear_combination e1
    have q2 : (r - s * (ℓ / 2)) * det2 e n = 0 := by simp only [det2]; linear_combination e2
    have hs' := (mul_eq_zero.1 q1).resolve_right hk0
    have hr' := (mul_eq_zero.1 q2).resolve_right hk0
    have hr0 : 0 < r := by
      have : 1 < s := by nlinarith
      nlinarith
    rw [Hb.trap (p := ℓ / 2) (q := r) (X := x) (by positivity) hr0 hx hk0 rfl rfl rfl, hk, hy]
    have hsx : s = 1 + 2 * x / D := by field_simp; linarith
    rw [show r = s * (ℓ / 2) by linarith, hsx]; field_simp; ring
  · subst hd
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
    have q1 : (x - (1 - s) * (D / 2)) * det2 e n = 0 := by simp only [det2]; linear_combination e1
    have q2 : (r - s * (ℓ / 2)) * det2 e n = 0 := by simp only [det2]; linear_combination e2
    have hs' := (mul_eq_zero.1 q1).resolve_right hk0
    have hr' := (mul_eq_zero.1 q2).resolve_right hk0
    have hr0 : 0 < r := by
      have : 0 < s := by nlinarith
      nlinarith
    rw [Hb.trap (p := ℓ / 2) (q := r) (X := x) (by positivity) hr0 hx hk0 rfl rfl rfl, hk, hy]
    have hsx : s = 1 - 2 * x / D := by field_simp; linarith
    rw [show r = s * (ℓ / 2) by linarith, hsx]; field_simp; ring

theorem c36_true : c36 := by
  intro b e n w d a h ℓ D y he hn hen hw _ hℓ hD _ hd ha hh hy
  rw [Hb.dist_ord hw ha]
  have hdet : det2 (h - b) (d - b) = -((ℓ / 2) * (D / 2)) * det2 e n := by
    rw [hh, hd]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hk := Hb.det_en he hn hen
  have hne : det2 (h - b) (d - b) ≠ 0 := by
    rw [hdet]; intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have : 0 < ℓ / 2 * (D / 2) := by positivity
      linarith
    · rw [h1, abs_zero] at hk; norm_num at hk
  rw [area_tri (affInd_iff.2 hne), hdet, abs_mul, abs_neg, hk, abs_of_pos (by positivity)]
  rw [hy]; field_simp; ring

theorem c37_true : c37 := by
  intro b e n w d z a h f ℓ D x y he hn hen hw _ hℓ hD _ hx1 hx2 hd hz ha hh hy hf hfr
  rw [Hb.dist_ord hw ha]
  obtain ⟨r, hr⟩ := hfr
  obtain ⟨s, hs⟩ := mem_line_iff.1 hf
  have hk := Hb.det_en he hn hen
  have hk0 : det2 e n ≠ 0 := by intro h0; rw [h0, abs_zero] at hk; norm_num at hk
  have heq : z + r • n = h + s • (d - h) := by rw [← hr, ← hs]
  subst hd hz hh
  have e1 := congrArg (fun p => det2 (p - b) n) heq
  have e2 := congrArg (fun p => det2 e (p - b)) heq
  simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2
  have q1 : (x - s * (D / 2)) * det2 e n = 0 := by simp only [det2]; linear_combination e1
  have q2 : (r - ℓ / 2 * (1 - s)) * det2 e n = 0 := by simp only [det2]; linear_combination e2
  have hs' : s = 2 * x / D := by
    have := (mul_eq_zero.1 q1).resolve_right hk0; field_simp; linarith
  have hr' : r = ℓ / 2 * (1 - s) := by
    have := (mul_eq_zero.1 q2).resolve_right hk0; linarith
  have hdet1 : det2 (b + (ℓ / 2) • n - b) (b + (D / 2) • e - b) = -((ℓ / 2) * (D / 2)) * det2 e n := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet2 : det2 (b + x • e - (b + (D / 2) • e)) (f - (b + (D / 2) • e)) = (x - D / 2) * r * det2 e n := by
    rw [hr]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hrneg : r < 0 := by
    rw [hr', hs']
    have : 1 - 2 * x / D < 0 := by
      rw [sub_neg, lt_div_iff₀ hD]; linarith
    nlinarith
  have hne1 : det2 (b + (ℓ / 2) • n - b) (b + (D / 2) • e - b) ≠ 0 := by
    have : 0 < ℓ / 2 * (D / 2) := by positivity
    rw [hdet1]; exact mul_ne_zero (by linarith) hk0
  have hne2 : det2 (b + x • e - (b + (D / 2) • e)) (f - (b + (D / 2) • e)) ≠ 0 := by
    rw [hdet2]; exact mul_ne_zero (mul_ne_zero (by linarith) hrneg.ne) hk0
  have a1 : |-(ℓ / 2 * (D / 2)) * det2 e n| = ℓ / 2 * (D / 2) := by
    rw [abs_mul, abs_neg, hk, mul_one, abs_of_pos (by positivity)]
  have a2 : |(x - D / 2) * r * det2 e n| = (x - D / 2) * (-r) := by
    rw [abs_mul, hk, mul_one, abs_mul, abs_of_pos (by linarith : (0:ℝ) < x - D / 2), abs_of_neg hrneg]
  rw [area_tri (affInd_iff.2 hne1), area_tri (affInd_iff.2 hne2), hdet1, hdet2, a1, a2]
  rw [hy, hr', hs']; field_simp; ring

section c38s
open Hb

theorem c38_true : c38 := by
  intro V e n G ℓ he hn hen hℓ hG
  subst hG
  have key : ∀ x y : ℝ, y ^ 2 = ℓ * x →
      dist (V + (ℓ / 2) • e) (V + x • e + y • n) ^ 2 = dist (V + (ℓ / 2) • e) V ^ 2 + x ^ 2 := by
    intro x y h; rw [dA he hn hen, dB he hn hen]; linear_combination h
  have hx0 : ∀ x y : ℝ, y ^ 2 = ℓ * x → 0 ≤ x := by
    intro x y h; nlinarith [sq_nonneg y]
  refine ⟨fun x y h => ?_, fun x₁ y₁ x₂ y₂ h₁ h₂ h12 => ?_, key⟩
  · have := key x y h
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V), dist_nonneg (x := V + (ℓ / 2) • e)
      (y := V + x • e + y • n), sq_nonneg x]
  · have k1 := key x₁ y₁ h₁
    have k2 := key x₂ y₂ h₂
    have := hx0 x₁ y₁ h₁
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₂ • e + y₂ • n)]

theorem c39_true : c39 := by
  intro V e n G ℓ D he hn hen hℓ hD hG
  subst hG
  have key : ∀ x y : ℝ, 0 ≤ x → y ^ 2 = ℓ * x + ℓ / D * x ^ 2 →
      dist (V + (ℓ / 2) • e) (V + x • e + y • n) ^ 2 =
        dist (V + (ℓ / 2) • e) V ^ 2 + x * (x * (D + ℓ) / D) := by
    intro x y _ h
    rw [dA he hn hen, dB he hn hen]
    have : x * (x * (D + ℓ) / D) = x ^ 2 + ℓ / D * x ^ 2 := by field_simp
    rw [this]; linear_combination h
  have hc : ∀ x : ℝ, x * (x * (D + ℓ) / D) = (1 + ℓ / D) * x ^ 2 := by intro x; field_simp
  have hpos : 0 < 1 + ℓ / D := by positivity
  refine ⟨fun x y hx h => ?_, fun x₁ y₁ x₂ y₂ hx₁ hx₂ h₁ h₂ h12 => ?_, key⟩
  · have := key x y hx h
    rw [hc] at this
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V), dist_nonneg (x := V + (ℓ / 2) • e)
      (y := V + x • e + y • n), sq_nonneg x]
  · have k1 := key x₁ y₁ hx₁ h₁
    have k2 := key x₂ y₂ hx₂ h₂
    rw [hc] at k1 k2
    have : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₂ • e + y₂ • n)]

theorem c40_true : c40 := by
  intro V e n G V' ℓ D he hn hen hℓ hlD hG hV'
  subst hG hV'
  have hD : 0 < D := by linarith
  have key : ∀ x y : ℝ, y ^ 2 = ℓ * x - ℓ / D * x ^ 2 →
      dist (V + (ℓ / 2) • e) (V + x • e + y • n) ^ 2 =
        dist (V + (ℓ / 2) • e) V ^ 2 + x * (x * (D - ℓ) / D) := by
    intro x y h
    rw [dA he hn hen, dB he hn hen]
    have : x * (x * (D - ℓ) / D) = x ^ 2 - ℓ / D * x ^ 2 := by field_simp
    rw [this]; linear_combination h
  have hc : ∀ x : ℝ, x * (x * (D - ℓ) / D) = (1 - ℓ / D) * x ^ 2 := by intro x; field_simp
  have hpos : 0 < 1 - ℓ / D := by rw [sub_pos, div_lt_one hD]; exact hlD
  have hrange : ∀ x y : ℝ, y ^ 2 = ℓ * x - ℓ / D * x ^ 2 → 0 ≤ x ∧ x ≤ D := by
    intro x y h
    have h1 : x * (D - x) = D / ℓ * y ^ 2 := by rw [h]; field_simp
    have h2 : 0 ≤ x * (D - x) := by rw [h1]; positivity
    constructor <;> nlinarith
  have hfar : dist (V + (ℓ / 2) • e) (V + D • e) ^ 2 = (ℓ / 2 - D) ^ 2 := by
    have := dA he hn hen V (ℓ / 2) D 0
    simpa using this
  refine ⟨fun x y h => ⟨?_, ?_⟩, fun x₁ y₁ x₂ y₂ h₁ h₂ h12 => ?_, key⟩
  · have := key x y h
    rw [hc] at this
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V), dist_nonneg (x := V + (ℓ / 2) • e)
      (y := V + x • e + y • n), sq_nonneg x, mul_nonneg hpos.le (sq_nonneg x)]
  · have := key x y h
    rw [hc, dB he hn hen] at this
    obtain ⟨hx0, hxD⟩ := hrange x y h
    have hx2 : x ^ 2 ≤ D ^ 2 := by nlinarith
    have : dist (V + (ℓ / 2) • e) (V + x • e + y • n) ^ 2 ≤ dist (V + (ℓ / 2) • e) (V + D • e) ^ 2 := by
      rw [this, hfar]
      have : (1 - ℓ / D) * x ^ 2 ≤ (1 - ℓ / D) * D ^ 2 := mul_le_mul_of_nonneg_left hx2 hpos.le
      have e2 : (1 - ℓ / D) * D ^ 2 = D ^ 2 - ℓ * D := by field_simp
      nlinarith
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V + D • e), dist_nonneg (x := V + (ℓ / 2) • e)
      (y := V + x • e + y • n)]
  · have k1 := key x₁ y₁ h₁
    have k2 := key x₂ y₂ h₂
    rw [hc] at k1 k2
    have := (hrange x₁ y₁ h₁).1
    have : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
    have : (1 - ℓ / D) * x₁ ^ 2 < (1 - ℓ / D) * x₂ ^ 2 := mul_lt_mul_of_pos_left this hpos
    nlinarith [dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + (ℓ / 2) • e) (y := V + x₂ • e + y₂ • n)]

theorem c41_true : c41 := by
  intro V e n H ℓ D h κ he hn hen hℓ hD hh hhl hH hκ
  subst hH
  have hk : 0 < 1 + κ * ℓ := by
    rcases hκ with rfl | rfl | ⟨rfl, hlD⟩
    · norm_num
    · positivity
    · have : ℓ / D < 1 := by rw [div_lt_one hD]; exact hlD
      have e1 : -(1 / D) * ℓ = -(ℓ / D) := by ring
      rw [e1]; linarith
  have key : ∀ x y : ℝ, y ^ 2 = ℓ * x + κ * ℓ * x ^ 2 →
      dist (V + h • e) (V + x • e + y • n) ^ 2 = h ^ 2 + (ℓ - 2 * h) * x + (1 + κ * ℓ) * x ^ 2 := by
    intro x y hy; rw [dA he hn hen]; linear_combination hy
  refine ⟨fun x y hx hy => ?_, fun x₁ y₁ x₂ y₂ hx₁ hx₂ _ _ h₁ h₂ h12 => ?_⟩
  · have k := key x y hy
    have k0 : dist (V + h • e) V ^ 2 = h ^ 2 := dB he hn hen V h
    have : 0 ≤ (ℓ - 2 * h) * x + (1 + κ * ℓ) * x ^ 2 := by
      have : 0 ≤ ℓ - 2 * h := by linarith
      positivity
    nlinarith [dist_nonneg (x := V + h • e) (y := V), dist_nonneg (x := V + h • e) (y := V + x • e + y • n)]
  · have k1 := key x₁ y₁ h₁
    have k2 := key x₂ y₂ h₂
    have : (ℓ - 2 * h) * x₁ + (1 + κ * ℓ) * x₁ ^ 2 < (ℓ - 2 * h) * x₂ + (1 + κ * ℓ) * x₂ ^ 2 := by
      have a1 : (ℓ - 2 * h) * x₁ ≤ (ℓ - 2 * h) * x₂ := mul_le_mul_of_nonneg_left h12.le (by linarith)
      have a2 : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
      have a3 := mul_lt_mul_of_pos_left a2 hk
      linarith
    nlinarith [dist_nonneg (x := V + h • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + h • e) (y := V + x₂ • e + y₂ • n)]

theorem c42_true : c42 := by
  intro V e n G P₀ ℓ g y₀ he hn hen hℓ hg hG hy0 hy0e hP0
  subst hG hP0
  have key : ∀ x y : ℝ, y ^ 2 = ℓ * x →
      dist (V + g • e) (V + x • e + y • n) ^ 2 =
        dist (V + g • e) (V + (g - ℓ / 2) • e + y₀ • n) ^ 2 + (x - (g - ℓ / 2)) ^ 2 := by
    intro x y h; rw [dA he hn hen, dA he hn hen]; linear_combination h - hy0e
  refine ⟨fun x y h => ?_, fun x₁ y₁ x₂ y₂ _ _ h₁ h₂ hx h12 => ?_,
    fun x₁ y₁ x₂ y₂ _ _ h₁ h₂ h21 hx => ?_, key⟩
  · have := key x y h
    nlinarith [dist_nonneg (x := V + g • e) (y := V + (g - ℓ / 2) • e + y₀ • n),
      dist_nonneg (x := V + g • e) (y := V + x • e + y • n), sq_nonneg (x - (g - ℓ / 2))]
  · have k1 := key x₁ y₁ h₁
    have k2 := key x₂ y₂ h₂
    have : (x₁ - (g - ℓ / 2)) ^ 2 < (x₂ - (g - ℓ / 2)) ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := V + g • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + g • e) (y := V + x₂ • e + y₂ • n)]
  · have k1 := key x₁ y₁ h₁
    have k2 := key x₂ y₂ h₂
    have : (x₁ - (g - ℓ / 2)) ^ 2 < (x₂ - (g - ℓ / 2)) ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := V + g • e) (y := V + x₁ • e + y₁ • n),
      dist_nonneg (x := V + g • e) (y := V + x₂ • e + y₂ • n)]

end c38s

/-! ## *Cutting off of an Area*, *Determinate Section* -/

/-- apollonius-cutting-off-of-an-area-c01 (Pappus VII.7): "Through the given point to draw a straight line cutting
off from two straight lines given in position, towards the points given on them, (segments) containing an area
equal to the given." Lines `A₁B₁`, `A₂B₂` with given points `G₁`, `G₂` on them, given point `E` on neither, given
area `K₁K₂ · K₃K₄`. Pappus gives the problem limits (diorismi) and loci, so it is stated as: whenever a line
through `E` cuts off the given area, one such line is constructible from the data (R6, R8). -/
def c43 : Prop :=
  ∀ E A₁ B₁ A₂ B₂ G₁ G₂ K₁ K₂ K₃ K₄ : Pt, A₁ ≠ B₁ → A₂ ≠ B₂ →
    line[ℝ, A₁, B₁] ≠ line[ℝ, A₂, B₂] → E ∉ line[ℝ, A₁, B₁] → E ∉ line[ℝ, A₂, B₂] →
    G₁ ∈ line[ℝ, A₁, B₁] → G₂ ∈ line[ℝ, A₂, B₂] → K₁ ≠ K₂ → K₃ ≠ K₄ →
    (∃ Z₁ Z₂ : Pt, Z₁ ∈ line[ℝ, A₁, B₁] ∧ Z₂ ∈ line[ℝ, A₂, B₂] ∧ Collinear ℝ ({E, Z₁, Z₂} : Set Pt) ∧
      dist G₁ Z₁ * dist G₂ Z₂ = dist K₁ K₂ * dist K₃ K₄) →
    ∃ Z₁ Z₂ : Pt, Constructible {E, A₁, B₁, A₂, B₂, G₁, G₂, K₁, K₂, K₃, K₄} Z₁ ∧
      Constructible {E, A₁, B₁, A₂, B₂, G₁, G₂, K₁, K₂, K₃, K₄} Z₂ ∧
      Z₁ ∈ line[ℝ, A₁, B₁] ∧ Z₂ ∈ line[ℝ, A₂, B₂] ∧ Collinear ℝ ({E, Z₁, Z₂} : Set Pt) ∧
      dist G₁ Z₁ * dist G₂ Z₂ = dist K₁ K₂ * dist K₃ K₄

/-- apollonius-cutting-off-of-an-area-c04 (Pappus VII.67): "the seventh locus of the Cutting off of an Area is
omitted as obvious: for if both the parallels fall on the end-points, whatever line is drawn cuts off a given area;
for it becomes equal to the rectangle under the (lines) between the end-points and the meeting-point of the two
straight lines given in position from the beginning." Lines `OA`, `OB` meeting at `O`; the parallels through the
given point `E` to `OB` and to `OA` fall on the given points `A` and `B`; any line through `E` meeting the lines at
`X`, `Y` gives `AX · BY = OA · OB`. -/
def c44 : Prop :=
  ∀ O A B E X Y : Pt, AffineIndependent ℝ ![O, A, B] →
    (∃ r : ℝ, E - A = r • (B - O)) → (∃ r : ℝ, E - B = r • (A - O)) →
    X ∈ line[ℝ, O, A] → Y ∈ line[ℝ, O, B] → Collinear ℝ ({E, X, Y} : Set Pt) →
    dist A X * dist B Y = dist O A * dist O B

theorem c44_true : c44 := by
  intro O A B E X Y hind ⟨r, hr⟩ ⟨s, hs⟩ hX hY hc
  have hab := affInd_iff.1 hind
  have c0 := congrArg (· 0) hr; have c1 := congrArg (· 1) hr
  have d0 := congrArg (· 0) hs; have d1 := congrArg (· 1) hs
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1 d0 d1
  have hr1 : (1 - r) * det2 (A - O) (B - O) = 0 := by
    simp only [det2, PiLp.sub_apply]
    linear_combination (A 0 - O 0) * (c1 - d1) - (A 1 - O 1) * (c0 - d0)
  have hr1' : r = 1 := by have := (mul_eq_zero.1 hr1).resolve_right hab; linarith
  have hE : E = A + B - O := by
    rw [hr1', one_smul, sub_eq_iff_eq_add] at hr; rw [hr]; abel
  obtain ⟨α, hα⟩ := mem_line_iff.1 hX
  obtain ⟨β, hβ⟩ := mem_line_iff.1 hY
  exact Hb.par_core hab hE hα hβ hc

/-- apollonius-determinate-section-prob (Pappus VII.9): "to cut a given infinite straight line at one point so that,
of the straight lines cut off towards the points given on it, either the square on one or the rectangle contained by
two has a given ratio either to the square on one, or to the rectangle contained by one cut off and one given
outside, or to the rectangle contained by two cut off, on whichever side of the given points it is required."
The disjunctions are parameters: `A = B` gives the square on one, `C = D` the square on one, `useK` the line `K₁K₂`
given outside; the ratio is `R₁R₂ : R₃R₄`; the required side is the stretch of the line, bounded by the given points,
that contains a sample point `P₀`. The problem has limits (diorismi), so: whenever it has a solution there, it has
one constructible from the data (R6). -/
def c45 : Prop :=
  ∀ (L₁ L₂ A B C D K₁ K₂ R₁ R₂ R₃ R₄ P₀ : Pt) (useK : Bool), L₁ ≠ L₂ →
    A ∈ line[ℝ, L₁, L₂] → B ∈ line[ℝ, L₁, L₂] → C ∈ line[ℝ, L₁, L₂] → D ∈ line[ℝ, L₁, L₂] →
    K₁ ≠ K₂ → R₁ ≠ R₂ → R₃ ≠ R₄ →
    let cond : Pt → Prop := fun P => dist A P * dist B P =
      dist R₁ R₂ / dist R₃ R₄ * (dist C P * (if useK then dist K₁ K₂ else dist D P))
    let region : Pt → Prop := fun P => P ∈ line[ℝ, L₁, L₂] ∧
      ∀ X ∈ ({A, B, C, D} : Set Pt), ¬ Wbtw ℝ P₀ X P
    region P₀ → cond P₀ →
    ∃ P, Constructible {L₁, L₂, A, B, C, D, K₁, K₂, R₁, R₂, R₃, R₄} P ∧ region P ∧ cond P

/-- apollonius-determinate-section-vii-142 (Pappus VII.142): "It is reduced to the Determinate Section: given three
straight lines ΘΔ, ΔΚ, Λ, to cut ΔΚ at Η and make the ratio of the rectangle ΘΗ·ΗΚ to the rectangle Λ·ΗΔ" given.
Points `Θ, Δ, Η, Κ` in this order on a line (the figure); the line `Λ = L₁L₂`, the ratio `P₁P₂ : Q₁Q₂`. -/
def c46 : Prop :=
  ∀ Θ Δ K L₁ L₂ P₁ P₂ Q₁ Q₂ : Pt, Sbtw ℝ Θ Δ K → L₁ ≠ L₂ → P₁ ≠ P₂ → Q₁ ≠ Q₂ →
    ∃ H : Pt, Constructible {Θ, Δ, K, L₁, L₂, P₁, P₂, Q₁, Q₂} H ∧ Sbtw ℝ Δ H K ∧
      dist Θ H * dist H K / (dist L₁ L₂ * dist H Δ) = dist P₁ P₂ / dist Q₁ Q₂

/-! ## *General Treatise* (Proclus) -/

/-- apollonius-general-treatise-axiom1 (Proclus, in Eucl. 194–195): "Let A be equal to B, and this to C; I say
that A is also equal to C. For since A is equal to B it occupies the same place as it, and since B is equal to C
it occupies the same place as it too; so A occupies the same place as C. Therefore they are equal." The
common notion so proved, for magnitudes. -/
def c47 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = b → b = c → a = c

theorem c47_true : c47 := fun _ _ _ _ _ _ hab hbc => hab.trans hbc

/-- apollonius-general-treatise-i-10 (Proclus, in Eucl. 279–280): "Let AB be the finite straight line to be
bisected; with centre A and radius AB let a circle be drawn, and again with centre B and radius BA another circle,
and let the line CD be joined to the intersections of the circles. This bisects the straight line AB." `M` is
where `CD` meets `AB`. -/
def c48 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ C D M : Pt, Constructible {A, B} C ∧ Constructible {A, B} D ∧ Constructible {A, B} M ∧ C ≠ D ∧
      dist C A = dist A B ∧ dist C B = dist A B ∧ dist D A = dist A B ∧ dist D B = dist A B ∧
      M ∈ line[ℝ, C, D] ∧ Wbtw ℝ A M B ∧ dist A M = dist M B

/-- apollonius-general-treatise-i-11 (Proclus, in Eucl. 282): "Take any point D on AC, and from CB cut off CE equal
to CD; with centre D and radius DE draw a circle, and again with centre E and radius DE; and from their meeting
point Z draw ZC. I say that this is the perpendicular." -/
def c49 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → Wbtw ℝ A D C → D ≠ C →
    ∃ E Z : Pt, Constructible {A, B, C, D} E ∧ Constructible {A, B, C, D} Z ∧ Sbtw ℝ D C E ∧
      dist C E = dist C D ∧ dist Z D = dist D E ∧ dist Z E = dist D E ∧ Z ≠ C ∧
      inner ℝ (Z - C) (B - A) = 0

/-- apollonius-general-treatise-i-23 (Proclus, in Eucl. 335–336): "Taking any angle CDE and a straight line AB, with
centre D and radius CD he draws the arc CE, and likewise with centre A and radius AB the arc ZB, and cutting off ZB
equal to CE joins AZ; and he declares the angles at A and D, standing on equal arcs, equal. One must assume first
that AB is equal to CD, so that the circles are equal." -/
def c50 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → AffineIndependent ℝ ![C, D, E] → dist D C = dist A B → dist D E = dist D C →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ dist A Z = dist A B ∧ dist Z B = dist C E ∧
      ∠ B A Z = ∠ C D E

theorem c48_true : c48 := by
  intro A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  have hs : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, sqrt3_sq]
  have hn := nsq_pos hAB
  refine ⟨apex A B (√3 / 2), apex A B (-(√3 / 2)), (1 / 2 : ℝ) • (A + B), C_apex hA hB hAB sqrt3_sq,
    C_apex hA hB hAB hs, C_mid hA hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : det2 (apex A B (-(√3 / 2)) - apex A B (√3 / 2)) (B - A)
        = 2 * (√3 / 2) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
      simp [apex, det2]; ring
    rw [← h, sub_self] at h0
    have hz : det2 (0 : Pt) (B - A) = 0 := by simp [det2]
    have : (0 : ℝ) < 2 * (√3 / 2) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by positivity
    linarith
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * sqrt3_sq
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * sqrt3_sq
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hs
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hs
  · rw [mem_line_iff]; exact ⟨1 / 2, ext2 (by simp [apex]; ring) (by simp [apex]; ring)⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      ext2 (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply]; ring)⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp; ring

theorem c49_true : c49 := by
  intro A B C D hACB hADC hDC
  have hA : Constructible {A, B, C, D} A := .base (by simp)
  have hB : Constructible {A, B, C, D} B := .base (by simp)
  have hC : Constructible {A, B, C, D} C := .base (by simp)
  have hD : Constructible {A, B, C, D} D := .base (by simp)
  have hE := C_reflect hD hC
  have hn := nsq_pos hDC
  have hDE : D ≠ C + (C - D) := by
    intro h0
    have e0 := congrArg (· 0) h0; have e1 := congrArg (· 1) h0
    simp at e0 e1
    have : (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 = 0 := by
      have a0 : C 0 - D 0 = 0 := by linarith
      have a1 : C 1 - D 1 = 0 := by linarith
      rw [a0, a1]; ring
    linarith
  have hZ := C_apex hD hE hDE sqrt3_sq
  have hin : inner ℝ (apex D (C + (C - D)) (√3 / 2) - C) (B - A) = 0 := by
    obtain ⟨⟨t, -, rfl⟩, -, -⟩ := hACB
    obtain ⟨t', -, rfl⟩ := hADC
    rw [inner2]; simp [apex, AffineMap.lineMap_apply]; ring
  refine ⟨C + (C - D), apex D (C + (C - D)) (√3 / 2), hE, hZ, ?_, ?_, ?_, ?_, ?_, hin⟩
  · refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      ext2 (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply]; ring)⟩, hDC.symm, ?_⟩
    intro h0
    have e0 := congrArg (· 0) h0; have e1 := congrArg (· 1) h0
    simp at e0 e1
    have : (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 = 0 := by
      have a0 : C 0 - D 0 = 0 := by linarith
      have a1 : C 1 - D 1 = 0 := by linarith
      rw [a0, a1]; ring
    linarith
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp; ring
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination (((C 0 + (C 0 - D 0)) - D 0) ^ 2 + ((C 1 + (C 1 - D 1)) - D 1) ^ 2) * sqrt3_sq
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination (((C 0 + (C 0 - D 0)) - D 0) ^ 2 + ((C 1 + (C 1 - D 1)) - D 1) ^ 2) * sqrt3_sq
  · intro h0
    have h1 : dist (apex D (C + (C - D)) (√3 / 2)) D ^ 2 = dist D (C + (C - D)) ^ 2 := by
      rw [dist_sq2, dist_sq2]; simp [apex]
      linear_combination (((C 0 + (C 0 - D 0)) - D 0) ^ 2 + ((C 1 + (C 1 - D 1)) - D 1) ^ 2) * sqrt3_sq
    rw [h0, dist_sq2, dist_sq2] at h1
    simp at h1
    nlinarith

theorem c50_true : c50 := by
  intro A B C D E hAB hCDE hDC hDE
  have hA : Constructible {A, B, C, D, E} A := .base (by simp)
  have hB : Constructible {A, B, C, D, E} B := .base (by simp)
  have hC : Constructible {A, B, C, D, E} C := .base (by simp)
  have hE : Constructible {A, B, C, D, E} E := .base (by simp)
  obtain ⟨T, hT, hBT⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hB hC hE
  set θ := ∠ C D E with hθ
  obtain ⟨J, hJ⟩ : ∃ J : Pt, J = !₂[-(B 1 - A 1), B 0 - A 0] := ⟨_, rfl⟩
  set Z := A + cos θ • (B - A) + sin θ • J with hZ
  have hpy := sin_sq_add_cos_sq θ
  have hAZ : dist A Z = dist A B := by
    apply dist_eq_of_sq; rw [dist_sq2, dist_sq2, hZ, hJ]; simp
    linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hpy
  have law := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle C D E
  rw [dist_comm C D, dist_comm E D, hDE, hDC] at law
  have law2 : dist C E ^ 2 = 2 * dist A B ^ 2 * (1 - cos θ) := by rw [sq, law]; ring
  have hZB : dist Z B = dist C E := by
    apply dist_eq_of_sq
    rw [law2, dist_sq2, dist_sq2 A B, hZ, hJ]; simp
    linear_combination ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) * hpy
  refine ⟨Z, ?_, hAZ, hZB, ?_⟩
  · refine Constructible.circleCircle hA hB hB hT hAB ?_ ?_
    · rw [dist_comm, hAZ, dist_comm]
    · rw [hZB, dist_comm T B, hBT]
  · rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    have hn : ‖Z - A‖ = ‖B - A‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, hAZ, dist_comm]
    have hBA : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hAB.symm)
    have hi : inner ℝ (B - A) (Z - A) = cos θ * ‖B - A‖ ^ 2 := by
      rw [norm_sq2, inner2, hZ, hJ]; simp; ring
    rw [hn, hi, show cos θ * ‖B - A‖ ^ 2 / (‖B - A‖ * ‖B - A‖) = cos θ by field_simp]
    exact Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)

end OldestOpen.Listed.r3u22
