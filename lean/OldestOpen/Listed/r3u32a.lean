import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u32, half a: Geminus (in Proclus and Eutocius), Philo of Alexandria, Columella, Pliny.

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; space is `Ha.E3 = EuclideanSpace ℝ (Fin 3)`.
* A right angle, a coordinate frame or an axis direction is given by orthonormal vectors (`Ha.Frame2`, `Ha.Frame3`);
  every statement quantifies over all such frames, so no figure is placed on fixed axes.
* "Homoeomeric" (all parts fit all parts): any two arcs of equal length (`eVariationOn`) are carried onto one
  another by an isometry of space (`Ha.Homoeomeric`). A "line" in c04 is a continuous injective arc.
* Curves made by motion (helix, Archimedean plane spiral, conical and spherical spirals) are the paths of the
  motions, parametrised by time. The spherical spiral is Pappus's: a point moves uniformly along a great circle
  from the pole while the circle turns uniformly about the polar diameter; it is taken from pole to equator.
* Cones are produced indefinitely (Apollonius's definition) and have one nappe. An ellipse, parabola and
  hyperbola are the plane curves with the standard equations in some orthonormal frame of a plane; a hyperbola
  is one branch (as in Apollonius) and an ellipse is not a circle.
* The distance of a point from a straight line is `Metric.infDist`.
* Philo's "begetting" within the decad (Opif. 99): `n` begets if `n` times some number from 2 to 10 stays
  within ten; `n` is begotten if it is a product of two numbers from 2 to 10.
* Columella's spacing `d` divides the length and the breadth (feet, whole numbers); plants stand at the
  grid points.
-/

namespace OldestOpen.Listed.r3u32

open EuclideanGeometry
open OldestOpen.Euclid (Pt)

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace Ha

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Orthonormal pair in the plane. -/
def Frame2 (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0

/-- Orthonormal triple in space. -/
def Frame3 (e₁ e₂ e₃ : E3) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0

/-- Length of the arc of `γ` over `[a, b]`. -/
noncomputable def arcLen (γ : ℝ → E3) (a b : ℝ) : ENNReal := eVariationOn γ (Set.Icc a b)

/-- Homoeomeric: any two arcs (over parameter intervals in `D`) of equal length fit one another. -/
def Homoeomeric (γ : ℝ → E3) (D : Set ℝ) : Prop :=
  ∀ a b c d : ℝ, a < b → c < d → Set.Icc a b ⊆ D → Set.Icc c d ⊆ D →
    arcLen γ a b = arcLen γ c d → ∃ φ : E3 ≃ᵢ E3, φ '' (γ '' Set.Icc a b) = γ '' Set.Icc c d

/-- Cylindrical helix: a straight line turns uniformly about the axis while a point moves uniformly on it. -/
noncomputable def helix (O e₁ e₂ e₃ : E3) (r c t : ℝ) : E3 :=
  O + (r * Real.cos t) • e₁ + (r * Real.sin t) • e₂ + (c * t) • e₃

/-- Archimedes' plane spiral. -/
noncomputable def planeSpiral (O e₁ e₂ : E3) (a t : ℝ) : E3 :=
  O + (a * t) • (Real.cos t • e₁ + Real.sin t • e₂)

/-- Conical spiral: a point moves uniformly from the vertex along a generator that turns uniformly. -/
noncomputable def conicalSpiral (O e₁ e₂ e₃ : E3) (a β t : ℝ) : E3 :=
  O + (a * t) • (Real.sin β • (Real.cos t • e₁ + Real.sin t • e₂) + Real.cos β • e₃)

/-- Spherical spiral (Pappus). -/
noncomputable def sphericalSpiral (O e₁ e₂ e₃ : E3) (R k t : ℝ) : E3 :=
  O + R • (Real.sin (k * t) • (Real.cos t • e₁ + Real.sin t • e₂) + Real.cos (k * t) • e₃)

/-- Position of the point dividing the sliding segment in ratio `lam` (ends `O + a u`, `O + b v`). -/
def slidePos (O u v : Pt) (L lam : ℝ) : Set Pt :=
  {P | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = L ^ 2 ∧
    P = (O + a • u) + lam • ((O + b • v) - (O + a • u))}

/-- Quarter of the ellipse with semi-axes `α` along `u` and `β` along `v`. -/
def quarterEllipse (O u v : Pt) (α β : ℝ) : Set Pt :=
  {P | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 / α ^ 2 + y ^ 2 / β ^ 2 = 1 ∧ P = O + x • u + y • v}

/-- Solid cone: vertex `V`, base the disc of centre `C`, radius `r`, in the plane through `C` normal to `n`. -/
def solidCone (V C n : E3) (r : ℝ) : Set E3 :=
  {Y | ∃ X : E3, ∃ s : ℝ, ⟪X - C, n⟫ = 0 ∧ dist X C ≤ r ∧ 0 ≤ s ∧ s ≤ 1 ∧ Y = V + s • (X - V)}

/-- Hyperbola `x²/a² - y²/b² = 1` in the frame `O, u, v`. -/
def hypSet (O u v : Pt) (a b : ℝ) : Set Pt :=
  {P | ∃ x y : ℝ, P = O + x • u + y • v ∧ x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1}

/-- Its asymptote `y = (b / a) x`. -/
def asym (O u v : Pt) (a b : ℝ) : Set Pt := {P | ∃ t : ℝ, P = O + t • (a • u + b • v)}

/-- The straight line through `O` along `u`. -/
def ruleLine (O u : Pt) : Set Pt := {P | ∃ t : ℝ, P = O + t • u}

/-- Nicomedes' conchoid: pole `O - d v`, rule `ruleLine O u`, interval `k`; the point over `O + q u`. -/
noncomputable def conchoidPt (O u v : Pt) (d k q : ℝ) : Pt :=
  (O + q • u) + (k / ‖(O + q • u) - (O - d • v)‖) • ((O + q • u) - (O - d • v))

/-- Ellipse (not a circle) in some plane of space. -/
def IsEllipse (S : Set E3) : Prop :=
  ∃ (O e₁ e₂ : E3) (a b : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
    S = {X | ∃ x y : ℝ, X = O + x • e₁ + y • e₂ ∧ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1}

/-- Parabola in some plane of space. -/
def IsParabola (S : Set E3) : Prop :=
  ∃ (O e₁ e₂ : E3) (p : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ 0 < p ∧
    S = {X | ∃ x y : ℝ, X = O + x • e₁ + y • e₂ ∧ y ^ 2 = p * x}

/-- Hyperbola (one branch) in some plane of space. -/
def IsHyperbola (S : Set E3) : Prop :=
  ∃ (O e₁ e₂ : E3) (a b : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ 0 < a ∧ 0 < b ∧
    S = {X | ∃ x y : ℝ, X = O + x • e₁ + y • e₂ ∧ x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1 ∧ 0 < x}

/-- Right cone (one nappe, produced indefinitely): vertex `V`, unit axis `w`, half vertex angle `α`. -/
def rightCone (V w : E3) (α : ℝ) : Set E3 := {X | ⟪X - V, w⟫ = ‖X - V‖ * Real.cos α}

/-- Cone surface (one nappe) on the circle of centre `C`, radius `r`, normal `n`, with vertex `V`. -/
def coneSurf (V C n : E3) (r : ℝ) : Set E3 :=
  {Y | ∃ X : E3, ∃ s : ℝ, ⟪X - C, n⟫ = 0 ∧ dist X C = r ∧ 0 ≤ s ∧ Y = V + s • (X - V)}

/-- Shadow: points outside the body (ball `C, r`) that no straight ray from the light (ball `L, R`) reaches
without meeting the body. -/
def umbra (L C : E3) (R r : ℝ) : Set E3 :=
  {X | r < dist X C ∧ ∀ Y, dist Y L ≤ R → ∃ Z ∈ segment ℝ Y X, dist Z C ≤ r}

/-- Philo: `n` begets a number within the decad. -/
def begets (n : ℕ) : Prop := ∃ k ∈ Finset.Icc 2 10, n * k ≤ 10

/-- Philo: `n` is begotten by numbers within the decad. -/
def begotten (n : ℕ) : Prop := ∃ a ∈ Finset.Icc 2 10, ∃ b ∈ Finset.Icc 2 10, a * b = n

lemma frame3_inner {e₁ e₂ e₃ : E3} (h : Frame3 e₁ e₂ e₃) :
    ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₃, e₃⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧
      ⟪e₂, e₁⟫ = 0 ∧ ⟪e₃, e₁⟫ = 0 ∧ ⟪e₃, e₂⟫ = 0 := by
  obtain ⟨n1, n2, n3, i12, i13, i23⟩ := h
  refine ⟨by rw [real_inner_self_eq_norm_sq, n1]; norm_num, by rw [real_inner_self_eq_norm_sq, n2]; norm_num,
    by rw [real_inner_self_eq_norm_sq, n3]; norm_num, i12, i13, i23, ?_, ?_, ?_⟩
  · rw [real_inner_comm]; exact i12
  · rw [real_inner_comm]; exact i13
  · rw [real_inner_comm]; exact i23

lemma inner_uv {u v : Pt} (hF : Frame2 u v) (x y x' y' : ℝ) :
    ⟪x • u + y • v, x' • u + y' • v⟫ = x * x' + y * y' := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hF.1]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hF.2.1]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact hF.2.2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvv,
    hF.2.2, hvu]
  ring

lemma norm_sq_uv {u v : Pt} (hF : Frame2 u v) (x y : ℝ) : ‖x • u + y • v‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_uv hF]; ring

lemma inner_uv_u {u v : Pt} (hF : Frame2 u v) (x y : ℝ) : ⟪x • u + y • v, u⟫ = x := by
  have := inner_uv hF x y 1 0
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero] at this
  exact this

lemma infDist_line (P Q w : Pt) (hw : w ≠ 0) :
    Metric.infDist P {X : Pt | ∃ t : ℝ, X = Q + t • w} =
      Real.sqrt (‖P - Q‖ ^ 2 - ⟪P - Q, w⟫ ^ 2 / ‖w‖ ^ 2) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have key : ∀ t : ℝ, dist P (Q + t • w) ^ 2 =
      (‖P - Q‖ ^ 2 - ⟪P - Q, w⟫ ^ 2 / ‖w‖ ^ 2) + ‖w‖ ^ 2 * (t - ⟪P - Q, w⟫ / ‖w‖ ^ 2) ^ 2 := by
    intro t
    rw [dist_eq_norm, show P - (Q + t • w) = (P - Q) - t • w by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (show
      Q + (⟪P - Q, w⟫ / ‖w‖ ^ 2) • w ∈ {X : Pt | ∃ t : ℝ, X = Q + t • w} from
        ⟨⟪P - Q, w⟫ / ‖w‖ ^ 2, rfl⟩)).trans (le_of_eq ?_)
    rw [← Real.sqrt_sq dist_nonneg, key]
    simp
  · rw [Metric.le_infDist (s := {X : Pt | ∃ t : ℝ, X = Q + t • w}) ⟨Q, 0, by simp⟩]
    rintro _ ⟨t, rfl⟩
    rw [← Real.sqrt_sq dist_nonneg, key]
    apply Real.sqrt_le_sqrt
    have := sq_nonneg (t - ⟪P - Q, w⟫ / ‖w‖ ^ 2)
    nlinarith

lemma hyp_dist (O u v : Pt) (a b x y : ℝ) (hF : Frame2 u v) (ha : 0 < a) (hb : 0 < b) :
    Metric.infDist (O + x • u + y • v) (asym O u v a b) =
      Real.sqrt ((b * x - a * y) ^ 2 / (a ^ 2 + b ^ 2)) := by
  have hS : a ^ 2 + b ^ 2 ≠ 0 := (add_pos (pow_pos ha 2) (pow_pos hb 2)).ne'
  have hw : a • u + b • v ≠ 0 := by
    intro h0
    have := congrArg (fun z => ‖z‖ ^ 2) h0
    simp only [norm_sq_uv hF, norm_zero] at this
    exact hS (by simpa using this)
  unfold asym
  rw [infDist_line _ _ _ hw, show O + x • u + y • v - O = x • u + y • v by abel, norm_sq_uv hF,
    norm_sq_uv hF, inner_uv hF]
  congr 1
  field_simp
  ring

lemma conch_dist (O u v : Pt) (d k q : ℝ) (hF : Frame2 u v) (hd : 0 < d) (hk : 0 < k) :
    Metric.infDist (conchoidPt O u v d k q) (ruleLine O u) = k * d / Real.sqrt (q ^ 2 + d ^ 2) := by
  have hu : u ≠ 0 := by
    intro h0; have := hF.1; rw [h0, norm_zero] at this; norm_num at this
  have e1 : (O + q • u) - (O - d • v) = q • u + d • v := by abel
  have hρ : ‖q • u + d • v‖ = Real.sqrt (q ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_uv hF]
  have hρpos : 0 < Real.sqrt (q ^ 2 + d ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos hd 2))
  set ρ := Real.sqrt (q ^ 2 + d ^ 2)
  have e2 : conchoidPt O u v d k q - O = (q + k / ρ * q) • u + (k / ρ * d) • v := by
    unfold conchoidPt; rw [e1, hρ]; module
  unfold ruleLine
  rw [infDist_line _ _ _ hu, e2, norm_sq_uv hF, inner_uv_u hF, hF.1,
    show (q + k / ρ * q) ^ 2 + (k / ρ * d) ^ 2 - (q + k / ρ * q) ^ 2 / 1 ^ 2 = (k / ρ * d) ^ 2 by ring,
    Real.sqrt_sq (mul_pos (div_pos hk hρpos) hd).le]
  ring

lemma c03_gen (O u v : Pt) (L lam : ℝ) (hL : 0 < L) (h0 : 0 < lam) (h1 : lam < 1) :
    slidePos O u v L lam = quarterEllipse O u v ((1 - lam) * L) (lam * L) := by
  have hm : 0 < 1 - lam := by linarith
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  have s1 : ∀ a : ℝ, ((1 - lam) * a) ^ 2 / ((1 - lam) * L) ^ 2 = a ^ 2 / L ^ 2 := by
    intro a; rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hm.ne')]
  have s2 : ∀ b : ℝ, (lam * b) ^ 2 / (lam * L) ^ 2 = b ^ 2 / L ^ 2 := by
    intro b; rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 h0.ne')]
  ext P
  simp only [slidePos, quarterEllipse, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(1 - lam) * a, lam * b, mul_nonneg hm.le ha, mul_nonneg h0.le hb, ?_, by module⟩
    rw [s1, s2, ← add_div, hab, div_self hL2]
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, x = (1 - lam) * a := ⟨x / (1 - lam), by field_simp⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = lam * b := ⟨y / lam, by field_simp⟩
    rw [s1, s2, ← add_div, div_eq_one_iff_eq hL2] at hxy
    refine ⟨a, b, by nlinarith, by nlinarith, hxy, by module⟩

lemma card_mult (L d : ℕ) (hd : 0 < d) :
    ((Finset.range (L + 1)).filter (fun x => d ∣ x)).card = L / d + 1 := by
  have : (Finset.range (L + 1)).filter (fun x => d ∣ x) = (Finset.range (L / d + 1)).image (· * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, j, rfl⟩
      refine ⟨j, ?_, by ring⟩
      have h1 : j * d ≤ L := by rw [mul_comm]; omega
      have := (Nat.le_div_iff_mul_le hd).2 h1
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, dvd_mul_left d i⟩
      have h1 : i ≤ L / d := by omega
      have := Nat.mul_le_mul_right d h1
      have := Nat.div_mul_le_self L d
      omega
  rw [this, Finset.card_image_of_injective _ (mul_left_injective₀ hd.ne'), Finset.card_range]

end Ha

/-- geminus-theory-of-mathematics-helix-homoeomeric (Proclus in Eucl. 105.1-14). "... the helix drawn about
the cylinder, when a straight line moves about the surface of the cylinder and a point moves uniformly on it.
For a helix arises all of whose parts fit all alike, as Apollonius shows in his treatise on the cochlias. And
this property belongs to this helix alone among helices: the parts of the plane one are unlike one another, and
of the one drawn about the cone, and of the one about the sphere; the cylindrical one alone is homoeomeric, as
are also the straight line and the circular line." The last two clauses state the straight line and the circle
homoeomeric (R10). -/
def c01 : Prop :=
  (∀ (O e₁ e₂ e₃ : Ha.E3) (r c : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < r → c ≠ 0 →
    Ha.Homoeomeric (Ha.helix O e₁ e₂ e₃ r c) Set.univ) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (a : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < a →
    ¬ Ha.Homoeomeric (Ha.planeSpiral O e₁ e₂ a) (Set.Ici 0)) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (a β : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < a → 0 < β → β < Real.pi / 2 →
    ¬ Ha.Homoeomeric (Ha.conicalSpiral O e₁ e₂ e₃ a β) (Set.Ici 0)) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (R k : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < R → 0 < k →
    ¬ Ha.Homoeomeric (Ha.sphericalSpiral O e₁ e₂ e₃ R k) (Set.Icc 0 (Real.pi / (2 * k)))) ∧
  (∀ (O e₁ : Ha.E3), ‖e₁‖ = 1 → Ha.Homoeomeric (fun t : ℝ => O + t • e₁) Set.univ) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (r : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < r →
    Ha.Homoeomeric (fun t : ℝ => O + (r * Real.cos t) • e₁ + (r * Real.sin t) • e₂) Set.univ)

/-- geminus-theory-of-mathematics-mixed-lines (Proclus in Eucl. 105.25-106.8). "If you conceive a square and two
motions of equal speed, one along the length and one along the breadth, the diagonal will arise, being a straight
line." The point moving with both motions traces exactly the diagonal. -/
def c02 : Prop :=
  ∀ A B D : Pt, A ≠ B → dist A B = dist A D → ⟪B - A, D - A⟫ = 0 →
    (fun τ : ℝ => A + τ • (B - A) + τ • (D - A)) '' Set.Icc 0 1 = segment ℝ A (B + D - A)

theorem c02_true : c02 := by
  intro A B D _ _ _
  rw [segment_eq_image']
  congr 1
  funext τ
  module

/-- geminus-theory-of-mathematics-sliding-line (Proclus in Eucl. 106.8-19). "If one conceives in a right angle a
straight line being let down and describing a circle with its point of bisection ... the ends trace straight
lines, the point of bisection describes a circle, and the other points describe the ellipse." -/
def c03 : Prop :=
  ∀ (O u v : Pt) (L : ℝ), Ha.Frame2 u v → 0 < L →
    Ha.slidePos O u v L 0 = {P | ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ P = O + t • u} ∧
    Ha.slidePos O u v L 1 = {P | ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ P = O + t • v} ∧
    Ha.slidePos O u v L (1 / 2) =
      {P | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = (L / 2) ^ 2 ∧ P = O + x • u + y • v} ∧
    ∀ lam : ℝ, 0 < lam → lam < 1 → lam ≠ 1 / 2 →
      Ha.slidePos O u v L lam = Ha.quarterEllipse O u v ((1 - lam) * L) (lam * L)

theorem c03_true : c03 := by
  intro O u v L _ hL
  refine ⟨?_, ?_, ?_, fun lam h0 h1 _ => Ha.c03_gen O u v L lam hL h0 h1⟩
  · ext P
    simp only [Ha.slidePos, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, ha, by nlinarith, by module⟩
    · rintro ⟨t, ht0, htL, rfl⟩
      refine ⟨t, Real.sqrt (L ^ 2 - t ^ 2), ht0, Real.sqrt_nonneg _, ?_, by module⟩
      rw [Real.sq_sqrt (by nlinarith)]; ring
  · ext P
    simp only [Ha.slidePos, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨b, hb, by nlinarith, by module⟩
    · rintro ⟨t, ht0, htL, rfl⟩
      refine ⟨Real.sqrt (L ^ 2 - t ^ 2), t, Real.sqrt_nonneg _, ht0, ?_, by module⟩
      rw [Real.sq_sqrt (by nlinarith)]; ring
  · rw [Ha.c03_gen O u v L (1 / 2) hL (by norm_num) (by norm_num)]
    have hL2 : (L / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (half_pos hL).ne'
    have key : ∀ x y : ℝ, x ^ 2 / ((1 - 1 / 2) * L) ^ 2 + y ^ 2 / (1 / 2 * L) ^ 2 = 1 ↔
        x ^ 2 + y ^ 2 = (L / 2) ^ 2 := by
      intro x y
      rw [show (1 - 1 / 2 : ℝ) * L = L / 2 by ring, show (1 / 2 : ℝ) * L = L / 2 by ring, ← add_div,
        div_eq_one_iff_eq hL2]
    ext P
    simp only [Ha.quarterEllipse, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h, rfl⟩; exact ⟨x, y, hx, hy, (key x y).1 h, rfl⟩
    · rintro ⟨x, y, hx, hy, h, rfl⟩; exact ⟨x, y, hx, hy, (key x y).2 h, rfl⟩

/-- geminus-theory-of-mathematics-three-homoeomeric (Proclus in Eucl. 112.15-23). "Of the lines about solids
some are homoeomeric, as the helices about the cylinder, others not, as all the others. It follows from these
divisions that only three lines are homoeomeric: the straight, the circular and the cylindrical helix." -/
def c04 : Prop :=
  ∀ γ : ℝ → Ha.E3, ContinuousOn γ (Set.Icc 0 1) → Set.InjOn γ (Set.Icc 0 1) →
    (Ha.Homoeomeric γ (Set.Icc 0 1) ↔
      (∃ P Q : Ha.E3, P ≠ Q ∧ γ '' Set.Icc 0 1 ⊆ line[ℝ, P, Q]) ∨
      (∃ (C n : Ha.E3) (ρ : ℝ), n ≠ 0 ∧ 0 < ρ ∧ ∀ x ∈ γ '' Set.Icc 0 1, dist x C = ρ ∧ ⟪x - C, n⟫ = 0) ∨
      (∃ (O e₁ e₂ e₃ : Ha.E3) (r c : ℝ), Ha.Frame3 e₁ e₂ e₃ ∧ 0 < r ∧ c ≠ 0 ∧
        γ '' Set.Icc 0 1 ⊆ Set.range (Ha.helix O e₁ e₂ e₃ r c)))

/-- geminus-theory-of-mathematics-cone-sections (Proclus in Eucl. 118.10-19). "Conceiving a circle in the
underlying plane and a point aloft, and drawing a straight line from the point to the circumference and carrying
it round, we make a conical surface ... cutting it again we resolve it into the simple: drawing the section through
the vertex to the base we make a triangle, drawing it parallel to the base we make the cutting plane circular." -/
def c05 : Prop :=
  ∀ (V C n : Ha.E3) (r : ℝ), n ≠ 0 → 0 < r → ⟪V - C, n⟫ ≠ 0 →
    (∀ m X₀ : Ha.E3, m ≠ 0 → ⟪X₀ - C, n⟫ = 0 → dist X₀ C < r → ⟪X₀ - V, m⟫ = 0 →
      ∃ P Q : Ha.E3, ⟪P - C, n⟫ = 0 ∧ dist P C = r ∧ ⟪Q - C, n⟫ = 0 ∧ dist Q C = r ∧
        AffineIndependent ℝ ![V, P, Q] ∧
        Ha.solidCone V C n r ∩ {Y | ⟪Y - V, m⟫ = 0} = convexHull ℝ {V, P, Q}) ∧
    (∀ s₀ : ℝ, 0 < s₀ → s₀ < 1 → ∃ (C' : Ha.E3) (ρ : ℝ), 0 < ρ ∧
      Ha.solidCone V C n r ∩ {Y | ⟪Y - C, n⟫ = (1 - s₀) * ⟪V - C, n⟫} =
        {Y | ⟪Y - C, n⟫ = (1 - s₀) * ⟪V - C, n⟫ ∧ dist Y C' ≤ ρ})

theorem c05_true : c05 := by
  intro V C n r hn hr hh
  refine ⟨?_, ?_⟩
  · intro m X₀ hm hX0n hX0r hX0m
    have hli : LinearIndependent ℝ ![n, m] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg (fun z => ⟪z, X₀ - V⟫) hab
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1
      have e2 : ⟪n, X₀ - V⟫ = -⟪V - C, n⟫ := by
        rw [real_inner_comm, show X₀ - V = (X₀ - C) - (V - C) by abel, inner_sub_left, hX0n]; ring
      rw [e2, real_inner_comm (X₀ - V) m, hX0m] at h1
      have ha : a = 0 := by
        have : a * ⟪V - C, n⟫ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hh
      subst ha
      rw [zero_smul, zero_add] at hab
      exact ⟨rfl, (smul_eq_zero.1 hab).resolve_right hm⟩
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range ![n, m]))ᗮ = 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![n, m]))
      rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨d', hd'0, hspan⟩ := finrank_eq_one_iff'.1 hfin
    obtain ⟨d, hd⟩ : ∃ d : Ha.E3, d = d' := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := by rw [hd]; exact fun h0 => hd'0 ((Submodule.coe_eq_zero).1 h0)
    have hdW := d'.2
    have hdn : ⟪d, n⟫ = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 hdW n (Submodule.subset_span ⟨0, rfl⟩)
      rw [hd, real_inner_comm]; exact this
    have hdm : ⟪d, m⟫ = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 hdW m (Submodule.subset_span ⟨1, rfl⟩)
      rw [hd, real_inner_comm]; exact this
    have hline : ∀ z : Ha.E3, ⟪z, n⟫ = 0 → ⟪z, m⟫ = 0 → ∃ c : ℝ, z = c • d := by
      intro z hzn hzm
      have hz : z ∈ (Submodule.span ℝ (Set.range ![n, m]))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          fin_cases i
          · show ⟪n, z⟫ = 0
            rw [real_inner_comm]; exact hzn
          · show ⟪m, z⟫ = 0
            rw [real_inner_comm]; exact hzm
        | zero => simp
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
      obtain ⟨c, hc⟩ := hspan ⟨z, hz⟩
      exact ⟨c, by rw [hd, ← Submodule.coe_smul, hc]⟩
    -- the chord of the base cut by the plane
    obtain ⟨A, hAdef⟩ : ∃ A, A = ‖d‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = ⟪X₀ - C, d⟫ := ⟨_, rfl⟩
    obtain ⟨Cc, hCcdef⟩ : ∃ Cc, Cc = ‖X₀ - C‖ ^ 2 - r ^ 2 := ⟨_, rfl⟩
    have hA : 0 < A := by rw [hAdef]; exact pow_pos (norm_pos_iff.2 hd0) 2
    have hCc : Cc < 0 := by
      rw [dist_eq_norm] at hX0r
      rw [hCcdef]; nlinarith [norm_nonneg (X₀ - C)]
    obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = B ^ 2 - A * Cc := ⟨_, rfl⟩
    have hΔ : 0 < Δ := by rw [hΔdef]; nlinarith [sq_nonneg B, mul_pos hA (neg_pos.2 hCc)]
    have hsq := Real.sq_sqrt hΔ.le
    have hsqpos := Real.sqrt_pos.2 hΔ
    obtain ⟨t₁, ht₁⟩ : ∃ t, t = (-B - Real.sqrt Δ) / A := ⟨_, rfl⟩
    obtain ⟨t₂, ht₂⟩ : ∃ t, t = (-B + Real.sqrt Δ) / A := ⟨_, rfl⟩
    have e1 : A * t₁ = -B - Real.sqrt Δ := by rw [ht₁]; field_simp
    have e2 : A * t₂ = -B + Real.sqrt Δ := by rw [ht₂]; field_simp
    have htt : t₁ < t₂ := lt_of_mul_lt_mul_left (by rw [e1, e2]; linarith) hA.le
    have hfac : ∀ t : ℝ, A * t ^ 2 + 2 * B * t + Cc = A * (t - t₁) * (t - t₂) := by
      intro t
      apply mul_left_cancel₀ hA.ne'
      have : A * (A * (t - t₁) * (t - t₂)) = (A * t - A * t₁) * (A * t - A * t₂) := by ring
      rw [this, e1, e2]
      linear_combination hsq + hΔdef
    have hnorm : ∀ t : ℝ, ‖X₀ + t • d - C‖ ^ 2 = A * t ^ 2 + 2 * B * t + ‖X₀ - C‖ ^ 2 := by
      intro t
      rw [hAdef, hBdef, show X₀ + t • d - C = (X₀ - C) + t • d by abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hon : ∀ t : ℝ, A * t ^ 2 + 2 * B * t + Cc = 0 → dist (X₀ + t • d) C = r := by
      intro t ht
      have : ‖X₀ + t • d - C‖ ^ 2 = r ^ 2 := by rw [hnorm]; linarith
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), this, Real.sqrt_sq hr.le]
    have hbase : ∀ t : ℝ, ⟪X₀ + t • d - C, n⟫ = 0 := by
      intro t
      rw [show X₀ + t • d - C = (X₀ - C) + t • d by abel, inner_add_left, real_inner_smul_left, hX0n,
        hdn]; ring
    have hpl : ∀ t : ℝ, ⟪X₀ + t • d - V, m⟫ = 0 := by
      intro t
      rw [show X₀ + t • d - V = (X₀ - V) + t • d by abel, inner_add_left, real_inner_smul_left, hX0m,
        hdm]; ring
    obtain ⟨P, hPdef⟩ : ∃ P, P = X₀ + t₁ • d := ⟨_, rfl⟩
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = X₀ + t₂ • d := ⟨_, rfl⟩
    have hPn : ⟪P - C, n⟫ = 0 := by rw [hPdef]; exact hbase t₁
    have hQn : ⟪Q - C, n⟫ = 0 := by rw [hQdef]; exact hbase t₂
    have hPm : ⟪P - V, m⟫ = 0 := by rw [hPdef]; exact hpl t₁
    have hQm : ⟪Q - V, m⟫ = 0 := by rw [hQdef]; exact hpl t₂
    have hPr : dist P C = r := by
      rw [hPdef]; apply hon; rw [hfac]; ring
    have hQr : dist Q C = r := by
      rw [hQdef]; apply hon; rw [hfac]; ring
    have hPQ : P ≠ Q := by
      intro hEq
      have h0 : (t₂ - t₁) • d = 0 := by
        have : Q - P = (t₂ - t₁) • d := by rw [hPdef, hQdef]; module
        rw [← this, hEq, sub_self]
      rcases smul_eq_zero.1 h0 with h | h
      · linarith
      · exact hd0 h
    have hind : AffineIndependent ℝ ![V, P, Q] := by
      rw [affineIndependent_iff_not_collinear_set]
      intro hcol
      rw [collinear_iff_of_mem (p₀ := P) (by simp)] at hcol
      obtain ⟨w, hw⟩ := hcol
      obtain ⟨a, ha⟩ := hw V (by simp)
      obtain ⟨b, hb⟩ := hw Q (by simp)
      have hQn' := hQn
      rw [hb, vadd_eq_add, show b • w + P - C = (P - C) + b • w by abel, inner_add_left,
        real_inner_smul_left, hPn] at hQn'
      have hb0 : b ≠ 0 := by
        rintro rfl; apply hPQ; rw [hb]; simp
      have hwn : ⟪w, n⟫ = 0 := (mul_eq_zero.1 (by linarith : b * ⟪w, n⟫ = 0)).resolve_left hb0
      apply hh
      rw [ha, vadd_eq_add, show a • w + P - C = (P - C) + a • w by abel, inner_add_left,
        real_inner_smul_left, hPn, hwn]; ring
    refine ⟨P, Q, hPn, hPr, hQn, hQr, hind, ?_⟩
    rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left]
    ext Y
    simp only [Ha.solidCone, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨X, s, hXn, hXr, hs0, hs1, rfl⟩, hYm⟩
      rw [add_sub_cancel_left, real_inner_smul_left] at hYm
      rcases mul_eq_zero.1 hYm with hs | hXm
      · subst hs
        refine ⟨P, left_mem_segment ℝ P Q, ?_⟩
        rw [zero_smul, add_zero]; exact left_mem_segment ℝ V P
      · obtain ⟨u, hu⟩ := hline (X - X₀)
          (by rw [show X - X₀ = (X - C) - (X₀ - C) by abel, inner_sub_left, hXn, hX0n, sub_zero])
          (by rw [show X - X₀ = (X - V) - (X₀ - V) by abel, inner_sub_left, hXm, hX0m, sub_zero])
        have hXeq : X = X₀ + u • d := sub_eq_iff_eq_add'.1 hu
        have hle : A * (u - t₁) * (u - t₂) ≤ 0 := by
          rw [← hfac, hCcdef]
          have h1 := hnorm u
          rw [← hXeq, ← dist_eq_norm] at h1
          nlinarith [dist_nonneg (x := X) (y := C)]
        have hprod : (u - t₁) * (u - t₂) ≤ 0 := by
          by_contra hc
          push Not at hc
          nlinarith [mul_pos hA hc]
        have hu1 : t₁ ≤ u := by nlinarith
        have hu2 : u ≤ t₂ := by nlinarith
        refine ⟨X, ?_, ?_⟩
        · rw [segment_eq_image']
          refine ⟨(u - t₁) / (t₂ - t₁), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
          show P + ((u - t₁) / (t₂ - t₁)) • (Q - P) = X
          rw [show Q - P = (t₂ - t₁) • d by rw [hPdef, hQdef]; module, smul_smul,
            div_mul_cancel₀ _ (sub_ne_zero.2 htt.ne'), hXeq, hPdef]
          module
        · rw [segment_eq_image']; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    · rintro ⟨X, hXseg, hYseg⟩
      have hXball : X ∈ Metric.closedBall C r :=
        (convex_closedBall C r).segment_subset (Metric.mem_closedBall.2 hPr.le)
          (Metric.mem_closedBall.2 hQr.le) hXseg
      rw [segment_eq_image'] at hXseg hYseg
      obtain ⟨θ, -, rfl⟩ := hXseg
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hYseg
      refine ⟨⟨P + θ • (Q - P), s, ?_, Metric.mem_closedBall.1 hXball, hs0, hs1, rfl⟩, ?_⟩
      · rw [show P + θ • (Q - P) - C = (P - C) + θ • ((Q - C) - (P - C)) by module, inner_add_left,
          real_inner_smul_left, inner_sub_left (Q - C) (P - C) n, hPn, hQn]; ring
      · rw [add_sub_cancel_left, real_inner_smul_left,
          show P + θ • (Q - P) - V = (P - V) + θ • ((Q - V) - (P - V)) by module, inner_add_left,
          real_inner_smul_left, inner_sub_left (Q - V) (P - V) m, hPm, hQm]; ring
  · intro s₀ hs0 hs1
    refine ⟨V + s₀ • (C - V), s₀ * r, mul_pos hs0 hr, ?_⟩
    ext Y
    simp only [Ha.solidCone, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨X, s, hXn, hXr, -, -, rfl⟩, hpl⟩
      have e1 : V + s • (X - V) - C = (1 - s) • (V - C) + s • (X - C) := by module
      have key : (1 - s) * ⟪V - C, n⟫ = (1 - s₀) * ⟪V - C, n⟫ := by
        have := hpl
        rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hXn, mul_zero,
          add_zero] at this
        exact this
      have hs : s = s₀ := by have := mul_right_cancel₀ hh key; linarith
      subst hs
      refine ⟨hpl, ?_⟩
      rw [dist_eq_norm, show V + s • (X - V) - (V + s • (C - V)) = s • (X - C) by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs0, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hXr hs0.le
    · rintro ⟨hpl, hd⟩
      refine ⟨⟨V + s₀⁻¹ • (Y - V), s₀, ?_, ?_, hs0.le, hs1.le, ?_⟩, hpl⟩
      · rw [show V + s₀⁻¹ • (Y - V) - C = (V - C) + s₀⁻¹ • ((Y - C) - (V - C)) by module,
          inner_add_left, real_inner_smul_left, inner_sub_left (Y - C) (V - C) n, hpl,
          show (1 - s₀) * ⟪V - C, n⟫ - ⟪V - C, n⟫ = -(s₀ * ⟪V - C, n⟫) by ring, mul_neg,
          ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
        ring
      · have e : V + s₀⁻¹ • (Y - V) - C = s₀⁻¹ • (Y - (V + s₀ • (C - V))) := by
          rw [smul_sub s₀⁻¹ Y (V + s₀ • (C - V)), smul_add, smul_smul, inv_mul_cancel₀ hs0.ne',
            one_smul]
          module
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, ← dist_eq_norm,
          inv_mul_le_iff₀ hs0]
        exact hd
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]; abel

/-- geminus-theory-of-mathematics-asymptotic-not-parallel (Proclus in Eucl. 176.18-27). "Not meeting does not in
every case make lines parallel, for the circumferences of concentric circles do not meet ... one can conceive
helices drawn in order about straight lines, which produced with the straight lines to infinity never meet them." -/
def c06 : Prop :=
  (∀ (C : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ ≠ r₂ →
    Disjoint (Metric.sphere C r₁) (Metric.sphere C r₂)) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (r c : ℝ), Ha.Frame3 e₁ e₂ e₃ → 0 < r → c ≠ 0 →
    ∀ t s : ℝ, Ha.helix O e₁ e₂ e₃ r c t ≠ O + s • e₃)

theorem c06_true : c06 := by
  refine ⟨?_, ?_⟩
  · intro C r₁ r₂ _ _ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Metric.mem_sphere] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro O e₁ e₂ e₃ r c hF hr _ t s h
    obtain ⟨h11, h22, -, i12, i13, i23, i21, i31, i32⟩ := Ha.frame3_inner hF
    have hA := congrArg (fun X => ⟪X, e₁⟫) h
    have hB := congrArg (fun X => ⟪X, e₂⟫) h
    simp only [Ha.helix, inner_add_left, real_inner_smul_left, h11, h22, i12, i23, i21, i31, i32,
      mul_zero, mul_one, add_zero] at hA hB
    have hc : r * Real.cos t = 0 := by linarith
    have hs : r * Real.sin t = 0 := by linarith
    have key : (r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    rw [hc, hs] at key
    nlinarith

/-- geminus-theory-of-mathematics-asymptotes (Proclus in Eucl. 177.11-21). "Of the non-meeting lines in one plane,
some always stand the same distance from one another, others always lessen the distance, as the hyperbola towards
the straight line and the conchoid towards the straight line; for these, the distance always lessening, are always
non-meeting ... Of those always the same distance apart, the straight lines, never making the space between them
less, in one plane, are parallel." -/
def c07 : Prop :=
  (∀ (O u v : Pt) (a b : ℝ), Ha.Frame2 u v → 0 < a → 0 < b →
    Disjoint (Ha.hypSet O u v a b) (Ha.asym O u v a b) ∧
    ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ y₁ → 0 ≤ y₂ → x₁ < x₂ →
      x₁ ^ 2 / a ^ 2 - y₁ ^ 2 / b ^ 2 = 1 → x₂ ^ 2 / a ^ 2 - y₂ ^ 2 / b ^ 2 = 1 →
      Metric.infDist (O + x₂ • u + y₂ • v) (Ha.asym O u v a b) <
        Metric.infDist (O + x₁ • u + y₁ • v) (Ha.asym O u v a b)) ∧
  (∀ (O u v : Pt) (d k : ℝ), Ha.Frame2 u v → 0 < d → 0 < k →
    (∀ q : ℝ, Ha.conchoidPt O u v d k q ∉ Ha.ruleLine O u) ∧
    ∀ q₁ q₂ : ℝ, 0 ≤ q₁ → q₁ < q₂ →
      Metric.infDist (Ha.conchoidPt O u v d k q₂) (Ha.ruleLine O u) <
        Metric.infDist (Ha.conchoidPt O u v d k q₁) (Ha.ruleLine O u)) ∧
  (∀ A B C D : Pt, A ≠ B → C ≠ D → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    (∃ δ : ℝ, ∀ P ∈ line[ℝ, A, B], Metric.infDist P (line[ℝ, C, D] : Set Pt) = δ) →
    Disjoint (line[ℝ, A, B] : Set Pt) (line[ℝ, C, D] : Set Pt))

theorem c07_true : c07 := by
  refine ⟨?_, ?_, ?_⟩
  · intro O u v a b hF ha hb
    have hS : 0 < a ^ 2 + b ^ 2 := add_pos (pow_pos ha 2) (pow_pos hb 2)
    have hab : 0 < a ^ 2 * b ^ 2 := mul_pos (pow_pos ha 2) (pow_pos hb 2)
    have heq : ∀ x y : ℝ, x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1 →
        (b * x - a * y) * (b * x + a * y) = a ^ 2 * b ^ 2 := by
      intro x y h
      have : b ^ 2 * x ^ 2 - a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
        field_simp at h; linarith
      linear_combination this
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro P ⟨x, y, rfl, hxy⟩ hP
      have hp : b * x - a * y ≠ 0 := by
        intro h0; have := heq x y hxy; rw [h0, zero_mul] at this; linarith
      have h0 := Metric.infDist_zero_of_mem hP
      rw [Ha.hyp_dist O u v a b x y hF ha hb] at h0
      have : 0 < (b * x - a * y) ^ 2 / (a ^ 2 + b ^ 2) :=
        div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp))) hS
      exact (Real.sqrt_pos.2 this).ne' h0
    · intro x₁ y₁ x₂ y₂ hx₁ hy₁ hy₂ hlt h₁ h₂
      rw [Ha.hyp_dist O u v a b x₂ y₂ hF ha hb, Ha.hyp_dist O u v a b x₁ y₁ hF ha hb]
      have e₁ := heq x₁ y₁ h₁
      have e₂ := heq x₂ y₂ h₂
      have hq₁ : 0 < b * x₁ + a * y₁ := by
        rcases (add_nonneg (mul_nonneg hb.le hx₁) (mul_nonneg ha.le hy₁)).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at e₁; linarith
      have hp₁ : 0 < b * x₁ - a * y₁ := by nlinarith
      have hx2 : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
      have hdiff : a ^ 2 * (y₂ ^ 2 - y₁ ^ 2) = b ^ 2 * (x₂ ^ 2 - x₁ ^ 2) := by linear_combination e₁ - e₂
      have hy2 : y₁ ^ 2 < y₂ ^ 2 := by
        have := mul_pos (pow_pos hb 2) (sub_pos.2 hx2)
        rw [← hdiff] at this
        exact sub_pos.1 (pos_of_mul_pos_right this (pow_pos ha 2).le)
      have hy : y₁ < y₂ := by nlinarith
      have hq : b * x₁ + a * y₁ < b * x₂ + a * y₂ := by
        nlinarith [mul_pos hb (sub_pos.2 hlt), mul_pos ha (sub_pos.2 hy)]
      have hp₂ : 0 < b * x₂ - a * y₂ := by nlinarith
      have hlt2 : b * x₂ - a * y₂ < b * x₁ - a * y₁ := by nlinarith [mul_lt_mul_of_pos_left hq hp₁]
      apply Real.sqrt_lt_sqrt (div_nonneg (sq_nonneg _) hS.le)
      apply div_lt_div_of_pos_right _ hS
      nlinarith
  · intro O u v d k hF hd hk
    have hpos : ∀ q : ℝ, 0 < q ^ 2 + d ^ 2 := fun q => add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos hd 2)
    refine ⟨?_, ?_⟩
    · intro q hq
      have h0 := Metric.infDist_zero_of_mem hq
      rw [Ha.conch_dist O u v d k q hF hd hk] at h0
      have : 0 < k * d / Real.sqrt (q ^ 2 + d ^ 2) := div_pos (mul_pos hk hd) (Real.sqrt_pos.2 (hpos q))
      linarith
    · intro q₁ q₂ hq₁ hlt
      rw [Ha.conch_dist O u v d k q₁ hF hd hk, Ha.conch_dist O u v d k q₂ hF hd hk]
      apply div_lt_div_of_pos_left (mul_pos hk hd) (Real.sqrt_pos.2 (hpos q₁))
      apply Real.sqrt_lt_sqrt (hpos q₁).le
      nlinarith
  · rintro A B C D hAB hCD hne ⟨δ, hδ⟩
    rw [Set.disjoint_left]
    intro X hX1 hX2
    have h0 : δ = 0 := by rw [← hδ X hX1]; exact Metric.infDist_zero_of_mem hX2
    apply hne
    have hcl : IsClosed (line[ℝ, C, D] : Set Pt) :=
      (AffineSubspace.isClosed_direction_iff _).1 (Submodule.isClosed_of_finiteDimensional _)
    have hsub : line[ℝ, A, B] ≤ line[ℝ, C, D] := by
      intro P hP
      rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff_infDist_zero ⟨X, hX2⟩, hδ P hP, h0]
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ ⟨A, left_mem_affineSpan_pair ℝ A B⟩ hsub
    have hdir := AffineSubspace.direction_le hsub
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hdir ⊢
    exact Submodule.eq_of_le_of_finrank_eq hdir (by
      rw [finrank_span_singleton (vsub_ne_zero.2 hAB), finrank_span_singleton (vsub_ne_zero.2 hCD)])

/-- geminus-theory-of-mathematics-old-cone-sections (Eutocius in Apoll. Con. I, 168.17-170.18). "The ancients,
defining the cone as the revolution of a right-angled triangle about one of the sides about the right angle, took
all cones to be right and one section in each: in the right-angled the one now called parabola, in the
obtuse-angled the hyperbola, in the acute-angled the ellipse ... cutting by a plane at right angles to one side of
the cone." -/
def c08 : Prop :=
  ∀ (V w g : Ha.E3) (α d : ℝ), ‖w‖ = 1 → 0 < α → α < Real.pi / 2 → ‖g‖ = 1 →
    ⟪g, w⟫ = Real.cos α → 0 < d →
    (2 * α = Real.pi / 2 → Ha.IsParabola (Ha.rightCone V w α ∩ {X | ⟪X - V, g⟫ = d})) ∧
    (Real.pi / 2 < 2 * α → Ha.IsHyperbola (Ha.rightCone V w α ∩ {X | ⟪X - V, g⟫ = d})) ∧
    (2 * α < Real.pi / 2 → Ha.IsEllipse (Ha.rightCone V w α ∩ {X | ⟪X - V, g⟫ = d}))

/-- geminus-theory-of-mathematics-angle-sum-history (Eutocius 170.4-10). "As the ancients considered the two right
angles in each species of triangle, first in the equilateral, again in the isosceles and later in the scalene,
the later geometers proved the general theorem: in every triangle the three interior angles are equal to two
right angles." -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = Real.pi

theorem c09_true : c09 := by
  intro A B C h
  have hBA : B ≠ A := by simpa using h.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
  have := angle_add_angle_add_angle_eq_pi C hBA
  rw [angle_comm B C A, angle_comm C A B] at this
  linarith

/-- geminus-theory-of-mathematics-apollonius-general (Eutocius 170.18-24). "Later Apollonius of Perga observed
generally that in every cone, both right and scalene, all the sections arise according to the different
inclination of the plane to the cone." -/
def c10 : Prop :=
  ∀ (V C n : Ha.E3) (r : ℝ), n ≠ 0 → 0 < r → ⟪V - C, n⟫ ≠ 0 →
    (∃ (m : Ha.E3) (c : ℝ), m ≠ 0 ∧ Ha.IsParabola (Ha.coneSurf V C n r ∩ {Y | ⟪Y, m⟫ = c})) ∧
    (∃ (m : Ha.E3) (c : ℝ), m ≠ 0 ∧ Ha.IsHyperbola (Ha.coneSurf V C n r ∩ {Y | ⟪Y, m⟫ = c})) ∧
    (∃ (m : Ha.E3) (c : ℝ), m ≠ 0 ∧ Ha.IsEllipse (Ha.coneSurf V C n r ∩ {Y | ⟪Y, m⟫ = c}))

/-- philo-of-alexandria-decalogue-and-allegories-arithmological-passages-la15-seven (Legum allegoriae I.15).
"Further, it is the first after the perfect six ... The numbers within the decad either are begotten by or beget
those within the decad and the decad itself, but the seven neither begets any of the numbers within the decad
nor is begotten by any." -/
def c11 : Prop :=
  Nat.Perfect 6 ∧ 7 = 6 + 1 ∧
    (∀ n ∈ Finset.Icc 1 10, n ≠ 7 → Ha.begets n ∨ Ha.begotten n) ∧ ¬ Ha.begets 7 ∧ ¬ Ha.begotten 7

theorem c11_true : c11 := by
  refine ⟨?_, rfl, ?_⟩
  · unfold Nat.Perfect; decide
  · unfold Ha.begets Ha.begotten; decide

/-- philo-of-alexandria-on-numbers-lost-c02 (Vita Mosis II.115). "... since all things are in the tetrad ...
and the best consonances in music, the fourth in the epitritic ratio, the fifth in the hemiolic, the octave in the
double and the double octave in the quadruple." The ratios are 4 : 3 (a whole and a third), 3 : 2 (a whole and a
half), 2 : 1 and 4 : 1 (the double taken twice), and their terms lie in the tetrad 1, 2, 3, 4. -/
def c12 : Prop :=
  ((4 : ℚ) / 3 = 1 + 1 / 3 ∧ (3 : ℚ) / 2 = 1 + 1 / 2 ∧ (2 : ℚ) / 1 = 2 ∧ (4 : ℚ) / 1 = 4 ∧
    ((2 : ℚ) / 1) ^ 2 = 4 / 1) ∧
  ∀ p ∈ ({(4, 3), (3, 2), (2, 1), (4, 1)} : Finset (ℕ × ℕ)), p.1 ∈ Finset.Icc 1 4 ∧ p.2 ∈ Finset.Icc 1 4

theorem c12_true : c12 := ⟨by norm_num, by decide⟩

/-- philo-of-alexandria-arithmological-passages-s92 (Opif. 92). "Always the seventh number compounded from the unit
in double, triple or in general proportional numbers is both a cube and a square." The seventh term of
`1, a, a², ...` is `a⁶`. -/
def c13 : Prop := ∀ a : ℕ, 2 ≤ a → (∃ m : ℕ, a ^ 6 = m ^ 2) ∧ (∃ k : ℕ, a ^ 6 = k ^ 3)

theorem c13_true : c13 := fun a _ => ⟨⟨a ^ 3, by ring⟩, ⟨a ^ 2, by ring⟩⟩

/-- philo-of-alexandria-arithmological-passages-s97 (Opif. 97). "The right-angled triangle, which is the beginning
of qualities, consists of the numbers three, four and five; and three and four, which are the substance of the
seven, make the right angle." -/
def c14 : Prop :=
  ∀ (A B C : Pt) (k : ℝ), 0 < k → dist A B = 3 * k → dist A C = 4 * k → dist B C = 5 * k →
    ∠ B A C = Real.pi / 2 ∧ 3 + 4 = 7

theorem c14_true : c14 := by
  intro A B C k _ h1 h2 h3
  refine ⟨?_, rfl⟩
  rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C, h3, dist_comm B A,
    h1, dist_comm C A, h2]
  ring

/-- philo-of-alexandria-arithmological-passages-s100 (Opif. 100). "The seven alone, as I said, by nature neither
begets nor is begotten." Within the decad, exactly seven neither begets nor is begotten. -/
def c15 : Prop := ∀ n ∈ Finset.Icc 1 10, (¬ Ha.begets n ∧ ¬ Ha.begotten n ↔ n = 7)

theorem c15_true : c15 := by
  unfold c15 Ha.begets Ha.begotten; decide

/-- columella-de-re-rustica-book-5-land-measurement-q3 (De re rustica V.3.4-5). "Likewise if you wish to plant at
seven feet apart, take the seventh part of the length and of the breadth and add the corner units ... Finally,
whatever spacing you decide on, take that part of the length and breadth and add the said units." The number of
plants is (length / spacing + 1) times (breadth / spacing + 1); and, as the text goes on, the iugerum of
240 by 120 feet takes 81 plants along the length at 3 feet and 25 along the breadth at 5 feet, 2025 in all. -/
def c16 : Prop :=
  (∀ L W d : ℕ, 0 < L → 0 < W → 0 < d → d ∣ L → d ∣ W →
    ((Finset.range (L + 1) ×ˢ Finset.range (W + 1)).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card =
      (L / d + 1) * (W / d + 1)) ∧
  240 / 3 + 1 = 81 ∧ 120 / 5 + 1 = 25 ∧ 81 * 25 = 2025 ∧
  ((Finset.range 241 ×ˢ Finset.range 121).filter (fun p => 3 ∣ p.1 ∧ 5 ∣ p.2)).card = 2025

theorem c16_true : c16 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro L W d _ _ hd _ _
    rw [Finset.filter_product (fun x => d ∣ x) (fun y => d ∣ y), Finset.card_product, Ha.card_mult L d hd,
      Ha.card_mult W d hd]
  · have e1 : ((Finset.range 241).filter (fun x => 3 ∣ x)).card = 81 := Ha.card_mult 240 3 (by norm_num)
    have e2 : ((Finset.range 121).filter (fun x => 5 ∣ x)).card = 25 := Ha.card_mult 120 5 (by norm_num)
    rw [Finset.filter_product (fun x => 3 ∣ x) (fun y => 5 ∣ y), Finset.card_product, e1, e2]

/-- pliny-natural-history-mathematical-passages-ii-51 (NH II.51). "There are three shapes of shadow: if the matter
is equal to the light, it casts a shadow in the form of a column and without end; if the matter is greater than
the light, the shape of an upright top, narrowest at the bottom and likewise of infinite length; if the matter is
less than the light, the shape of a cone ending in a point." -/
def c18 : Prop :=
  ∀ (L C : Ha.E3) (R r : ℝ), 0 < R → 0 < r → R + r < dist L C →
    (r = R → ¬ Bornology.IsBounded (Ha.umbra L C R r) ∧
      ∀ X ∈ Ha.umbra L C R r, Metric.infDist X (line[ℝ, L, C] : Set Ha.E3) ≤ r) ∧
    (R < r → ¬ Bornology.IsBounded (Ha.umbra L C R r) ∧
      ∀ M : ℝ, ∃ X ∈ Ha.umbra L C R r, M < Metric.infDist X (line[ℝ, L, C] : Set Ha.E3)) ∧
    (r < R → Bornology.IsBounded (Ha.umbra L C R r) ∧
      ∃ T ∈ Ha.umbra L C R r, ∀ X ∈ Ha.umbra L C R r, X ≠ T → dist X C < dist T C)

end OldestOpen.Listed.r3u32
