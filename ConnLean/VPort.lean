import ConnLean.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 5.2 (Rational V-ports) and Lemma 5.3 Part 1 (Inward-disk property)

Formalization of:
- Step 1 of Lemma 5.2: Concrete 7-gon prototypes `C_in`, `C_out` and their horizontal reflections,
  with all five unscaled integer invariants.
- Step 2 of Lemma 5.2: Rational support tuning for admissible `(a, g)` and uniform perturbation
  bounds (Parts 1 and 2 of Lemma 5.2).
- Step 3 of Lemma 5.2: One-sided diagonal sliding cone `δ_x ≥ |δ_y|` for independently tuned
  input and output V-ports (Part 3 of Lemma 5.2).
- Lemma 5.3 Part 1: Inward-disk property (Eq. (10)) for convex polygons with `cot(α/2) ≤ 4/5`
  and nonincident vertex-to-support distances `≥ 3 ρ`.
-/

namespace ConnLean.VPort

open Complex

/-! ## Section 1: 2D Euclidean Geometry on `ℂ` and `GaussianRat` -/

/-- 2D dot product on `ℂ`. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- 2D cross product (signed area) on `ℂ`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- 2D dot product on `GaussianRat`. -/
def qdot (u v : GaussianRat) : ℚ := u.re * v.re + u.im * v.im

/-- 2D cross product on `GaussianRat`. -/
def qcross (u v : GaussianRat) : ℚ := u.re * v.im - u.im * v.re

/-- `ℓ_∞` norm of an integer vector. -/
def intLinf (n : ℤ × ℤ) : ℤ := max (|n.1|) (|n.2|)

/-- Convert an integer pair to `ℂ`. -/
def intPairToComplex (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

lemma dot_comm (u v : ℂ) : dot u v = dot v u := by
  unfold dot; ring

@[simp] lemma dot_add_left (u v w : ℂ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot; simp; ring

@[simp] lemma dot_add_right (u v w : ℂ) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; simp; ring

@[simp] lemma dot_sub_left (u v w : ℂ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot; simp; ring

@[simp] lemma dot_sub_right (u v w : ℂ) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; simp; ring

@[simp] lemma dot_neg_left (u v : ℂ) : dot (-u) v = -dot u v := by
  unfold dot; simp; ring

@[simp] lemma dot_neg_right (u v : ℂ) : dot u (-v) = -dot u v := by
  unfold dot; simp; ring

@[simp] lemma dot_smul_left (r : ℝ) (u v : ℂ) : dot (r • u) v = r * dot u v := by
  unfold dot; simp; ring

@[simp] lemma dot_smul_right (r : ℝ) (u v : ℂ) : dot u (r • v) = r * dot u v := by
  unfold dot; simp; ring

@[simp] lemma dot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by
  unfold dot
  rw [Complex.sq_norm, Complex.normSq_apply]

@[simp] lemma cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  unfold cross; simp; ring

@[simp] lemma cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  unfold cross; simp; ring

@[simp] lemma cross_sub_left (u v w : ℂ) : cross (u - v) w = cross u w - cross v w := by
  unfold cross; simp; ring

@[simp] lemma cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  unfold cross; simp; ring

@[simp] lemma cross_smul_left (r : ℝ) (u v : ℂ) : cross (r • u) v = r * cross u v := by
  unfold cross; simp; ring

@[simp] lemma cross_smul_right (r : ℝ) (u v : ℂ) : cross u (r • v) = r * cross u v := by
  unfold cross; simp; ring

lemma cross_antisymm (u v : ℂ) : cross u v = -cross v u := by
  unfold cross; ring

lemma dot_sq_add_cross_sq (u v : ℂ) : dot u v ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold dot cross
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

lemma abs_dot_le (u v : ℂ) : |dot u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : dot u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have h := dot_sq_add_cross_sq u v
    nlinarith [sq_nonneg (cross u v)]
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  nlinarith [sq_abs (dot u v), abs_nonneg (dot u v)]

lemma abs_cross_le (u v : ℂ) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : cross u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have h := dot_sq_add_cross_sq u v
    nlinarith [sq_nonneg (dot u v)]
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  nlinarith [sq_abs (cross u v), abs_nonneg (cross u v)]

lemma dot_mul_left (w u v : ℂ) : dot (w * u) v = dot u (starRingEnd ℂ w * v) := by
  unfold dot; simp; ring

lemma dot_mul_both (w u v : ℂ) : dot (w * u) (w * v) = ‖w‖ ^ 2 * dot u v := by
  unfold dot
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

lemma cross_mul_both (w u v : ℂ) : cross (w * u) (w * v) = ‖w‖ ^ 2 * cross u v := by
  unfold cross
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

lemma dot_conj_both (u v : ℂ) : dot (starRingEnd ℂ u) (starRingEnd ℂ v) = dot u v := by
  unfold dot; simp

lemma cross_conj_both (u v : ℂ) : cross (starRingEnd ℂ u) (starRingEnd ℂ v) = -cross u v := by
  unfold cross; simp; ring

lemma dot_I_mul_left (u v : ℂ) : dot (Complex.I * u) v = cross u v := by
  unfold dot cross; simp; ring

lemma dot_I_mul_right (u v : ℂ) : dot u (Complex.I * v) = -cross u v := by
  unfold dot cross; simp; ring

/-- Exact 2D Cramer identity: `(u × v) • z = (v · z) • (i u) - (u · z) • (i v)`. -/
lemma cramer_2d (u v z : ℂ) :
    (cross u v) • z = (dot v z) • (Complex.I * u) - (dot u z) • (Complex.I * v) := by
  apply Complex.ext <;> simp [dot, cross] <;> ring

lemma norm_mul_abs_cross_le (u v z : ℂ) :
    |cross u v| * ‖z‖ ≤ |dot v z| * ‖u‖ + |dot u z| * ‖v‖ := by
  have h := congrArg (‖·‖) (cramer_2d u v z)
  rw [norm_smul, Real.norm_eq_abs] at h
  calc |cross u v| * ‖z‖
      = ‖(dot v z) • (Complex.I * u) - (dot u z) • (Complex.I * v)‖ := h
    _ ≤ ‖(dot v z) • (Complex.I * u)‖ + ‖(dot u z) • (Complex.I * v)‖ := norm_sub_le _ _
    _ = |dot v z| * ‖u‖ + |dot u z| * ‖v‖ := by
        simp [Real.norm_eq_abs]

lemma qdot_toComplex (u v : GaussianRat) :
    (qdot u v : ℝ) = dot u.toComplex v.toComplex := by
  unfold qdot dot GaussianRat.toComplex; push_cast; rfl

lemma qcross_toComplex (u v : GaussianRat) :
    (qcross u v : ℝ) = cross u.toComplex v.toComplex := by
  unfold qcross cross GaussianRat.toComplex; push_cast; rfl

/-- Rational intersection of two lines `n₁ · x = b₁` and `n₂ · x = b₂`. -/
def ratLineIntersect (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) : GaussianRat :=
  let d := qcross n₁ n₂
  ⟨(b₁ * n₂.im - b₂ * n₁.im) / d, (n₁.re * b₂ - n₂.re * b₁) / d⟩

lemma qdot_ratLineIntersect_left (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) (hd : qcross n₁ n₂ ≠ 0) :
    qdot n₁ (ratLineIntersect n₁ n₂ b₁ b₂) = b₁ := by
  unfold qdot ratLineIntersect qcross at *
  field_simp [hd]
  ring

lemma qdot_ratLineIntersect_right (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) (hd : qcross n₁ n₂ ≠ 0) :
    qdot n₂ (ratLineIntersect n₁ n₂ b₁ b₂) = b₂ := by
  unfold qdot ratLineIntersect qcross at *
  have h : n₂.re * ((b₁ * n₂.im - b₂ * n₁.im) / (n₁.re * n₂.im - n₁.im * n₂.re)) +
      n₂.im * ((n₁.re * b₂ - n₂.re * b₁) / (n₁.re * n₂.im - n₁.im * n₂.re)) =
      b₂ * (n₁.re * n₂.im - n₁.im * n₂.re) / (n₁.re * n₂.im - n₁.im * n₂.re) := by
    field_simp [hd]
    ring
  rw [h, mul_div_cancel_right₀ b₂ hd]

lemma dot_ratLineIntersect_left (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) (hd : qcross n₁ n₂ ≠ 0) :
    dot n₁.toComplex (ratLineIntersect n₁ n₂ b₁ b₂).toComplex = (b₁ : ℝ) := by
  rw [← qdot_toComplex, qdot_ratLineIntersect_left n₁ n₂ b₁ b₂ hd]

lemma dot_ratLineIntersect_right (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) (hd : qcross n₁ n₂ ≠ 0) :
    dot n₂.toComplex (ratLineIntersect n₁ n₂ b₁ b₂).toComplex = (b₂ : ℝ) := by
  rw [← qdot_toComplex, qdot_ratLineIntersect_right n₁ n₂ b₁ b₂ hd]

/-- Halfplane intersection `{x ∈ ℂ | ∀ j, n j · x ≤ b j}`. -/
def polySet {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ) : Set ℂ :=
  {x | ∀ j : Fin m, dot (n j) x ≤ b j}

/-- Strict halfplane intersection `{x ∈ ℂ | ∀ j, n j · x < b j}`. -/
def strictPolySet {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ) : Set ℂ :=
  {x | ∀ j : Fin m, dot (n j) x < b j}

lemma continuous_dot_right (u : ℂ) : Continuous (fun x : ℂ => dot u x) := by
  unfold dot
  fun_prop

lemma isOpen_strictPolySet {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ) :
    IsOpen (strictPolySet n b) := by
  have h : strictPolySet n b = ⋂ j : Fin m, {x : ℂ | dot (n j) x < b j} := by
    ext x; simp [strictPolySet]
  rw [h]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (continuous_dot_right (n j)) continuous_const

lemma strictPolySet_subset_interior {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ) :
    strictPolySet n b ⊆ interior (polySet n b) := by
  apply interior_maximal
  · intro x hx j; exact le_of_lt (hx j)
  · exact isOpen_strictPolySet n b

lemma interior_polySet_eq_strictPolySet {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ)
    (hn : ∀ j, n j ≠ 0) :
    interior (polySet n b) = strictPolySet n b := by
  apply Set.Subset.antisymm
  · intro x hx j
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    have hnj : 0 < ‖n j‖ := norm_pos_iff.mpr (hn j)
    let y : ℂ := x + (ε / (2 * ‖n j‖)) • n j
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = (ε / (2 * ‖n j‖)) • n j := by simp [y]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [ne_of_gt hnj]
      linarith
    have hyC : dot (n j) y ≤ b j := hball hy j
    have hdot : dot (n j) y = dot (n j) x + (ε / (2 * ‖n j‖)) * ‖n j‖ ^ 2 := by
      show dot (n j) (x + (ε / (2 * ‖n j‖)) • n j) = _
      rw [dot_add_right, dot_smul_right, dot_self]
    rw [hdot] at hyC
    have hpos : 0 < (ε / (2 * ‖n j‖)) * ‖n j‖ ^ 2 := by positivity
    linarith
  · exact strictPolySet_subset_interior n b

lemma polySet_convex {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ)
    {x y : ℂ} (hx : x ∈ polySet n b) (hy : y ∈ polySet n b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ polySet n b := by
  intro j
  simp only [dot_add_right, dot_smul_right]
  nlinarith [hx j, hy j]

lemma strictPolySet_combo {m : ℕ} (n : Fin m → ℂ) (b : Fin m → ℝ)
    {x y : ℂ} (hx : x ∈ strictPolySet n b) (hy : y ∈ polySet n b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ strictPolySet n b := by
  intro j
  simp only [dot_add_right, dot_smul_right]
  nlinarith [hx j, hy j]

/-! ## Section 2: Step 1 — Concrete 7-gon Prototypes `C_in` and `C_out` -/

/-- An integer outward halfplane support `n · x ≤ b`. -/
structure IntSupport where
  n : ℤ × ℤ
  b : ℤ
  deriving DecidableEq, Repr

def IntSupport.dotInt (s : IntSupport) (v : ℤ × ℤ) : ℤ :=
  s.n.1 * v.1 + s.n.2 * v.2

def intCross (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1
def intDot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2
def intNormSq (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2

/-- Next index modulo 7. -/
def next7 (j : Fin 7) : Fin 7 := ⟨(j.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩

/-- Previous index modulo 7. -/
def prev7 (j : Fin 7) : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩

lemma next7_prev7 (j : Fin 7) : next7 (prev7 j) = j := by
  fin_cases j <;> decide

lemma prev7_next7 (j : Fin 7) : prev7 (next7 j) = j := by
  fin_cases j <;> decide

/-- A concrete unscaled 7-gon prototype satisfying all five invariants of Step 1 of Lemma 5.2,
    together with a bounding box implied by its supports. -/
structure Prototype7 where
  supports : Fin 7 → IntSupport
  verts : Fin 7 → ℤ × ℤ
  desigIdx : Fin 7
  desig_b_zero : (supports desigIdx).b = 0
  /-- Vertex `v_k` lies on supports `k - 1` and `k`. -/
  vert_on_prev : ∀ k : Fin 7, (supports (prev7 k)).dotInt (verts k) = (supports (prev7 k)).b
  vert_on_curr : ∀ k : Fin 7, (supports k).dotInt (verts k) = (supports k).b
  /-- Invariant (i): `n_j × n_{j+1} > 0` and `(n_j × n_{j+1})^2 / (‖n_j‖^2 ‖n_{j+1}‖^2) ≥ 1/2`. -/
  cross_pos : ∀ j : Fin 7, 0 < intCross (supports j).n (supports (next7 j)).n
  sine_sq_ge_half : ∀ j : Fin 7,
    intNormSq (supports j).n * intNormSq (supports (next7 j)).n ≤
      2 * (intCross (supports j).n (supports (next7 j)).n) ^ 2
  /-- Invariant (ii): nonincident vertex-to-support distances `≥ 1`. -/
  nonincident_pos : ∀ (k j : Fin 7), k ≠ j → k ≠ next7 j →
    0 < (supports j).b - (supports j).dotInt (verts k)
  nonincident_dist_ge_one : ∀ (k j : Fin 7), k ≠ j → k ≠ next7 j →
    intNormSq (supports j).n ≤ ((supports j).b - (supports j).dotInt (verts k)) ^ 2
  /-- Invariant (iii): vertex Euclidean norms `≤ √46241 < 216`. -/
  vert_normSq_le : ∀ k : Fin 7, intNormSq (verts k) ≤ 46241
  /-- Invariant (iv): half-angle cotangents `< 3/4`. -/
  cot_lt_three_quarters : ∀ j : Fin 7,
    let c := intCross (supports j).n (supports (next7 j)).n
    let d := intDot (supports j).n (supports (next7 j)).n
    let ns1 := intNormSq (supports j).n
    let ns2 := intNormSq (supports (next7 j)).n
    4 * c - 3 * d ≤ 0 ∨ (4 * c - 3 * d) ^ 2 < 9 * ns1 * ns2
  /-- Invariant (v): guaranteed rectangle `[rx0, rx1] × [ry0, ry1]` with corner-to-support
      distance `≥ 5` and corner norm squared `≤ 41725`. -/
  rx0 : ℤ
  rx1 : ℤ
  ry0 : ℤ
  ry1 : ℤ
  rx_le : rx0 ≤ rx1
  ry_le : ry0 ≤ ry1
  rect_corner_pos : ∀ (c : ℤ × ℤ),
    c ∈ [(rx0, ry0), (rx1, ry0), (rx1, ry1), (rx0, ry1)] →
    ∀ j : Fin 7, 0 < (supports j).b - (supports j).dotInt c
  rect_corner_dist_ge_five : ∀ (c : ℤ × ℤ),
    c ∈ [(rx0, ry0), (rx1, ry0), (rx1, ry1), (rx0, ry1)] →
    ∀ j : Fin 7, 25 * intNormSq (supports j).n ≤ ((supports j).b - (supports j).dotInt c) ^ 2
  rect_corner_normSq_le : ∀ (c : ℤ × ℤ),
    c ∈ [(rx0, ry0), (rx1, ry0), (rx1, ry1), (rx0, ry1)] →
    intNormSq c ≤ 41725

/-- Upper input 7-gon prototype `C_in` (toolkit.tex lines 119–120, 148–149). -/
def protoInUpperSupports : Fin 7 → IntSupport
  | ⟨0, _⟩ => ⟨(0, -1), -30⟩
  | ⟨1, _⟩ => ⟨(1, -1), 109⟩
  | ⟨2, _⟩ => ⟨(1, 0), 140⟩
  | ⟨3, _⟩ => ⟨(1, 1), 229⟩
  | ⟨4, _⟩ => ⟨(0, 1), 90⟩
  | ⟨5, _⟩ => ⟨(-2, 1), 264⟩
  | ⟨6, _⟩ => ⟨(-1, -1), 0⟩

def protoInUpperVerts : Fin 7 → ℤ × ℤ
  | ⟨0, _⟩ => (-30, 30)
  | ⟨1, _⟩ => (139, 30)
  | ⟨2, _⟩ => (140, 31)
  | ⟨3, _⟩ => (140, 89)
  | ⟨4, _⟩ => (139, 90)
  | ⟨5, _⟩ => (-87, 90)
  | ⟨6, _⟩ => (-88, 88)

def protoInUpper : Prototype7 where
  supports := protoInUpperSupports
  verts := protoInUpperVerts
  desigIdx := ⟨6, by omega⟩
  desig_b_zero := rfl
  vert_on_prev := by intro k; fin_cases k <;> decide
  vert_on_curr := by intro k; fin_cases k <;> decide
  cross_pos := by intro j; fin_cases j <;> decide
  sine_sq_ge_half := by intro j; fin_cases j <;> decide
  nonincident_pos := by intro k j h1 h2; fin_cases k <;> fin_cases j <;> simp_all [next7] <;> decide
  nonincident_dist_ge_one := by
    intro k j h1 h2; fin_cases k <;> fin_cases j <;> simp_all [next7] <;> decide
  vert_normSq_le := by intro k; fin_cases k <;> decide
  cot_lt_three_quarters := by intro j; fin_cases j <;> decide
  rx0 := -10
  rx1 := 90
  ry0 := 35
  ry1 := 85
  rx_le := by decide
  ry_le := by decide
  rect_corner_pos := by intro c hc j; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  rect_corner_dist_ge_five := by
    intro c hc j; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  rect_corner_normSq_le := by
    intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Upper output 7-gon prototype `C_out` (toolkit.tex lines 121–122, 150–151). -/
def protoOutUpperSupports : Fin 7 → IntSupport
  | ⟨0, _⟩ => ⟨(0, -1), -20⟩
  | ⟨1, _⟩ => ⟨(2, -1), -66⟩
  | ⟨2, _⟩ => ⟨(1, 1), 0⟩
  | ⟨3, _⟩ => ⟨(0, 1), 80⟩
  | ⟨4, _⟩ => ⟨(-1, 1), 279⟩
  | ⟨5, _⟩ => ⟨(-1, 0), 200⟩
  | ⟨6, _⟩ => ⟨(-1, -1), 179⟩

def protoOutUpperVerts : Fin 7 → ℤ × ℤ
  | ⟨0, _⟩ => (-199, 20)
  | ⟨1, _⟩ => (-23, 20)
  | ⟨2, _⟩ => (-22, 22)
  | ⟨3, _⟩ => (-80, 80)
  | ⟨4, _⟩ => (-199, 80)
  | ⟨5, _⟩ => (-200, 79)
  | ⟨6, _⟩ => (-200, 21)

def protoOutUpper : Prototype7 where
  supports := protoOutUpperSupports
  verts := protoOutUpperVerts
  desigIdx := ⟨2, by omega⟩
  desig_b_zero := rfl
  vert_on_prev := by intro k; fin_cases k <;> decide
  vert_on_curr := by intro k; fin_cases k <;> decide
  cross_pos := by intro j; fin_cases j <;> decide
  sine_sq_ge_half := by intro j; fin_cases j <;> decide
  nonincident_pos := by intro k j h1 h2; fin_cases k <;> fin_cases j <;> simp_all [next7] <;> decide
  nonincident_dist_ge_one := by
    intro k j h1 h2; fin_cases k <;> fin_cases j <;> simp_all [next7] <;> decide
  vert_normSq_le := by intro k; fin_cases k <;> decide
  cot_lt_three_quarters := by intro j; fin_cases j <;> decide
  rx0 := -190
  rx1 := -90
  ry0 := 25
  ry1 := 75
  rx_le := by decide
  ry_le := by decide
  rect_corner_pos := by intro c hc j; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  rect_corner_dist_ge_five := by
    intro c hc j; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  rect_corner_normSq_le := by
    intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Horizontal reflection of an integer support. -/
def IntSupport.reflectX (s : IntSupport) : IntSupport := ⟨(s.n.1, -s.n.2), s.b⟩

/-- Horizontal reflection of a 7-gon prototype (reversing index order to stay CCW). -/
def Prototype7.reflectX (P : Prototype7) : Prototype7 where
  supports j := (P.supports ⟨6 - j.1, by omega⟩).reflectX
  verts k :=
    let v := P.verts ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    (v.1, -v.2)
  desigIdx := ⟨6 - P.desigIdx.1, by omega⟩
  desig_b_zero := by
    have h : (6 - (6 - P.desigIdx.1)) = P.desigIdx.1 := by omega
    simp [IntSupport.reflectX, h, P.desig_b_zero]
  vert_on_prev := by
    intro k
    have h := P.vert_on_curr ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨6 - (prev7 k).1, by omega⟩ : Fin 7) = ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [prev7]; omega
    rw [hidx]
    simpa [IntSupport.dotInt, IntSupport.reflectX] using h
  vert_on_curr := by
    intro k
    have h := P.vert_on_prev ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨6 - k.1, by omega⟩ : Fin 7) = prev7 ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [prev7]; omega
    rw [hidx]
    simpa [IntSupport.dotInt, IntSupport.reflectX] using h
  cross_pos := by
    intro j
    let j' : Fin 7 := ⟨6 - (next7 j).1, by omega⟩
    have hidx : (⟨6 - j.1, by omega⟩ : Fin 7) = next7 j' := by
      apply Fin.ext; dsimp [next7, j']; omega
    have h := P.cross_pos j'
    rw [hidx]
    simp only [IntSupport.reflectX, intCross] at *
    linarith
  sine_sq_ge_half := by
    intro j
    let j' : Fin 7 := ⟨6 - (next7 j).1, by omega⟩
    have hidx : (⟨6 - j.1, by omega⟩ : Fin 7) = next7 j' := by
      apply Fin.ext; dsimp [next7, j']; omega
    have h := P.sine_sq_ge_half j'
    rw [hidx]
    simp only [IntSupport.reflectX, intCross, intNormSq] at *
    nlinarith
  nonincident_pos := by
    intro k j h1 h2
    let k' : Fin 7 := ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    let j' : Fin 7 := ⟨6 - j.1, by omega⟩
    have hk1 : k' ≠ j' := by fin_cases k <;> fin_cases j <;> simp_all [k', j', next7]
    have hk2 : k' ≠ next7 j' := by fin_cases k <;> fin_cases j <;> simp_all [k', j', next7]
    have h := P.nonincident_pos k' j' hk1 hk2
    simpa [IntSupport.reflectX, IntSupport.dotInt, k', j'] using h
  nonincident_dist_ge_one := by
    intro k j h1 h2
    let k' : Fin 7 := ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    let j' : Fin 7 := ⟨6 - j.1, by omega⟩
    have hk1 : k' ≠ j' := by fin_cases k <;> fin_cases j <;> simp_all [k', j', next7]
    have hk2 : k' ≠ next7 j' := by fin_cases k <;> fin_cases j <;> simp_all [k', j', next7]
    have h := P.nonincident_dist_ge_one k' j' hk1 hk2
    simp only [IntSupport.reflectX, IntSupport.dotInt, intNormSq, k', j'] at *
    nlinarith
  vert_normSq_le := by
    intro k
    have h := P.vert_normSq_le ⟨(7 - k.1) % 7, Nat.mod_lt _ (by omega)⟩
    simp only [intNormSq] at *
    nlinarith
  cot_lt_three_quarters := by
    intro j
    let j' : Fin 7 := ⟨6 - (next7 j).1, by omega⟩
    have hidx : (⟨6 - j.1, by omega⟩ : Fin 7) = next7 j' := by
      apply Fin.ext; dsimp [next7, j']; omega
    have h := P.cot_lt_three_quarters j'
    rw [hidx]
    simp only [IntSupport.reflectX, intCross, intDot, intNormSq] at *
    rcases h with h | h
    · left; linarith
    · right; nlinarith
  rx0 := P.rx0
  rx1 := P.rx1
  ry0 := -P.ry1
  ry1 := -P.ry0
  rx_le := P.rx_le
  ry_le := by linarith [P.ry_le]
  rect_corner_pos := by
    intro c hc j
    have hc' : (c.1, -c.2) ∈ [(P.rx0, P.ry0), (P.rx1, P.ry0), (P.rx1, P.ry1), (P.rx0, P.ry1)] := by
      simp at hc ⊢; rcases hc with rfl | rfl | rfl | rfl <;> simp
    have h := P.rect_corner_pos (c.1, -c.2) hc' ⟨6 - j.1, by omega⟩
    simpa [IntSupport.reflectX, IntSupport.dotInt] using h
  rect_corner_dist_ge_five := by
    intro c hc j
    have hc' : (c.1, -c.2) ∈ [(P.rx0, P.ry0), (P.rx1, P.ry0), (P.rx1, P.ry1), (P.rx0, P.ry1)] := by
      simp at hc ⊢; rcases hc with rfl | rfl | rfl | rfl <;> simp
    have h := P.rect_corner_dist_ge_five (c.1, -c.2) hc' ⟨6 - j.1, by omega⟩
    simp only [IntSupport.reflectX, IntSupport.dotInt, intNormSq] at *
    nlinarith
  rect_corner_normSq_le := by
    intro c hc
    have hc' : (c.1, -c.2) ∈ [(P.rx0, P.ry0), (P.rx1, P.ry0), (P.rx1, P.ry1), (P.rx0, P.ry1)] := by
      simp at hc ⊢; rcases hc with rfl | rfl | rfl | rfl <;> simp
    have h := P.rect_corner_normSq_le (c.1, -c.2) hc'
    simp only [intNormSq] at *
    nlinarith

/-- Lower input 7-gon prototype (horizontal reflection of `C_in`). -/
def protoInLower : Prototype7 := protoInUpper.reflectX

/-- Lower output 7-gon prototype (horizontal reflection of `C_out`). -/
def protoOutLower : Prototype7 := protoOutUpper.reflectX

/-! ## Section 3: Step 2 — Rational Support Tuning & Perturbation Bounds (Lemma 5.2 Parts 1–2) -/

/-- Admissible tuning parameters `(a, g)` for Lemma 5.2. -/
structure AdmissibleParams (a g : GaussianRat) : Prop where
  a_ne_zero : a ≠ 0
  g_unit : g.normSq = 1
  arg_a_le : |Complex.arg a.toComplex| ≤ 1 / 10 ^ 6
  arg_g_le : |Complex.arg g.toComplex| ≤ 1 / 10 ^ 6

/-- Designated unit frame `a / |a| ∈ ℂ`. -/
noncomputable def unitFrame (a : GaussianRat) : ℂ :=
  a.toComplex / (‖a.toComplex‖ : ℂ)

/-- Relative rotation `g * conj(a / |a|)` between nonport frame `g` and designated frame `a / |a|`. -/
noncomputable def relRot (a g : GaussianRat) : ℂ :=
  g.toComplex * starRingEnd ℂ (unitFrame a)

lemma norm_toComplex_sq (x : GaussianRat) : ‖x.toComplex‖ ^ 2 = (x.normSq : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [GaussianRat.toComplex, GaussianRat.normSq]
  push_cast
  ring

lemma toComplex_ne_zero_of_ne_zero {a : GaussianRat} (ha : a ≠ 0) : a.toComplex ≠ 0 := by
  intro h
  have h1 : ‖a.toComplex‖ ^ 2 = 0 := by simp [h]
  rw [norm_toComplex_sq] at h1
  have h2 : a.normSq = 0 := by exact_mod_cast h1
  exact ha ((GaussianRat.normSq_eq_zero_iff a).mp h2)

lemma norm_toComplex_pos {a : GaussianRat} (ha : a ≠ 0) : 0 < ‖a.toComplex‖ :=
  norm_pos_iff.mpr (toComplex_ne_zero_of_ne_zero ha)

lemma norm_unitFrame {a : GaussianRat} (ha : a ≠ 0) : ‖unitFrame a‖ = 1 := by
  unfold unitFrame
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (ne_of_gt (norm_toComplex_pos ha))

lemma norm_toComplex_eq_one {g : GaussianRat} (hg : g.normSq = 1) : ‖g.toComplex‖ = 1 := by
  have h := norm_toComplex_sq g
  rw [hg] at h
  push_cast at h
  have hnn : 0 ≤ ‖g.toComplex‖ := norm_nonneg _
  nlinarith

lemma norm_relRot {a g : GaussianRat} (hp : AdmissibleParams a g) : ‖relRot a g‖ = 1 := by
  unfold relRot
  rw [norm_mul, norm_toComplex_eq_one hp.g_unit, Complex.norm_conj, norm_unitFrame hp.a_ne_zero,
      mul_one]

lemma unitFrame_re {a : GaussianRat} (ha : a ≠ 0) :
    (unitFrame a).re = Real.cos (Complex.arg a.toComplex) := by
  unfold unitFrame
  rw [Complex.cos_arg (toComplex_ne_zero_of_ne_zero ha)]
  simp [Complex.div_ofReal_re]

lemma unitFrame_im (a : GaussianRat) :
    (unitFrame a).im = Real.sin (Complex.arg a.toComplex) := by
  unfold unitFrame
  rw [Complex.sin_arg]
  simp [Complex.div_ofReal_im]

lemma norm_relRot_sub_one_le {a g : GaussianRat} (hp : AdmissibleParams a g) :
    ‖relRot a g - 1‖ ≤ 2 / 10 ^ 6 := by
  have hgn : ‖g.toComplex‖ = 1 := norm_toComplex_eq_one hp.g_unit
  have hgne : g.toComplex ≠ 0 := by intro h; rw [h, norm_zero] at hgn; norm_num at hgn
  set θa := Complex.arg a.toComplex
  set θg := Complex.arg g.toComplex
  have hgre : g.toComplex.re = Real.cos θg := by
    rw [Complex.cos_arg hgne, hgn, div_one]
  have hgim : g.toComplex.im = Real.sin θg := by
    rw [Complex.sin_arg, hgn, div_one]
  have huare : (unitFrame a).re = Real.cos θa := unitFrame_re hp.a_ne_zero
  have huaim : (unitFrame a).im = Real.sin θa := unitFrame_im a
  have hwre : (relRot a g).re = Real.cos (θg - θa) := by
    unfold relRot
    simp only [mul_re, conj_re, conj_im, hgre, hgim, huare, huaim, Real.cos_sub]
    ring
  have hwim : (relRot a g).im = Real.sin (θg - θa) := by
    unfold relRot
    simp only [mul_im, conj_re, conj_im, hgre, hgim, huare, huaim, Real.sin_sub]
    ring
  set φ := θg - θa
  have hsq : ‖relRot a g - 1‖ ^ 2 ≤ φ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, hwre, hwim, sub_zero]
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul' (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at this
      have hcs2 := Real.cos_sq_add_sin_sq (φ / 2)
      linarith
    have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
      nlinarith [sq_abs (Real.sin (φ / 2)), sq_abs (φ / 2), abs_nonneg (Real.sin (φ / 2)),
                 abs_nonneg (φ / 2)]
    nlinarith
  have habs_phi : |φ| ≤ 2 / 10 ^ 6 := by
    calc |θg - θa| ≤ |θg| + |θa| := abs_sub θg θa
      _ ≤ 1 / 10 ^ 6 + 1 / 10 ^ 6 := add_le_add hp.arg_g_le hp.arg_a_le
      _ = 2 / 10 ^ 6 := by norm_num
  have hnn : 0 ≤ ‖relRot a g - 1‖ := norm_nonneg _
  nlinarith [sq_abs φ, abs_nonneg φ]

/-- Rational tuned outward normal for support `j` of prototype `P`. -/
def tunedNormal (P : Prototype7) (a g : GaussianRat) (j : Fin 7) : GaussianRat :=
  let nj := GaussianRat.ofIntPair (P.supports j).n
  if j = P.desigIdx then a * nj else g * nj

/-- Rational tuned RHS (unscaled) for support `j` of prototype `P`. -/
def tunedRhs (P : Prototype7) (j : Fin 7) : ℚ :=
  if j = P.desigIdx then 0
  else ((P.supports j).b : ℚ) - (intLinf (P.supports j).n : ℚ) / 50

/-- Unscaled rational tuned vertex `k` (intersection of consecutive tuned lines `k - 1` and `k`). -/
def tunedVertUnscaled (P : Prototype7) (a g : GaussianRat) (k : Fin 7) : GaussianRat :=
  ratLineIntersect (tunedNormal P a g (prev7 k)) (tunedNormal P a g k)
    (tunedRhs P (prev7 k)) (tunedRhs P k)

/-- Scaled rational tuned vertex `k` (at scale `1/10`). -/
def tunedVert (P : Prototype7) (a g : GaussianRat) (k : Fin 7) : GaussianRat :=
  let v := tunedVertUnscaled P a g k
  ⟨v.re / 10, v.im / 10⟩

/-- Tuned outward normal in the designated unit frame (`u_a = a / |a|`). -/
noncomputable def unitFrameNormal (P : Prototype7) (a g : GaussianRat) (j : Fin 7) : ℂ :=
  let nj := intPairToComplex (P.supports j).n
  if j = P.desigIdx then nj else relRot a g * nj

/-- Unscaled nominal prototype cap `{y | ∀ j, n_j · y ≤ b_j}`. -/
def nominalCapUnscaled (P : Prototype7) : Set ℂ :=
  polySet (fun j => intPairToComplex (P.supports j).n) (fun j => ((P.supports j).b : ℝ))

/-- Unscaled tuned cap in world coordinates. -/
noncomputable def tunedCapUnscaled (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  polySet (fun j => (tunedNormal P a g j).toComplex) (fun j => (tunedRhs P j : ℝ))

/-- Scaled tuned cap (scale `1/10`) in world coordinates. -/
noncomputable def tunedCap (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  polySet (fun j => (tunedNormal P a g j).toComplex) (fun j => (tunedRhs P j : ℝ) / 10)

/-- Unscaled tuned cap in the designated unit frame. -/
noncomputable def unitFrameCapUnscaled (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  polySet (unitFrameNormal P a g) (fun j => (tunedRhs P j : ℝ))

/-- Scaled tuned cap (scale `1/10`) in the designated unit frame. -/
noncomputable def unitFrameCap (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  polySet (unitFrameNormal P a g) (fun j => (tunedRhs P j : ℝ) / 10)

/-- Unscaled tuned vertex `k` in the designated unit frame. -/
noncomputable def unitFrameVertUnscaled (P : Prototype7) (a g : GaussianRat) (k : Fin 7) : ℂ :=
  starRingEnd ℂ (unitFrame a) * (tunedVertUnscaled P a g k).toComplex

/-- Scaled tuned vertex `k` in the designated unit frame. -/
noncomputable def unitFrameVert (P : Prototype7) (a g : GaussianRat) (k : Fin 7) : ℂ :=
  starRingEnd ℂ (unitFrame a) * (tunedVert P a g k).toComplex

lemma intPairToComplex_eq_ofIntPair (p : ℤ × ℤ) :
    (GaussianRat.ofIntPair p).toComplex = intPairToComplex p := by
  apply Complex.ext <;> simp [GaussianRat.ofIntPair, GaussianRat.toComplex, intPairToComplex]

lemma norm_intPairToComplex_sq (p : ℤ × ℤ) :
    ‖intPairToComplex p‖ ^ 2 = (intNormSq p : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [intPairToComplex, intNormSq]
  push_cast
  ring

lemma dot_intPairToComplex (u v : ℤ × ℤ) :
    dot (intPairToComplex u) (intPairToComplex v) = (intDot u v : ℝ) := by
  unfold dot intPairToComplex intDot; push_cast; rfl

lemma cross_intPairToComplex (u v : ℤ × ℤ) :
    cross (intPairToComplex u) (intPairToComplex v) = (intCross u v : ℝ) := by
  unfold cross intPairToComplex intCross; push_cast; rfl

lemma norm_support_pos (P : Prototype7) (j : Fin 7) :
    0 < ‖intPairToComplex (P.supports j).n‖ := by
  have hcp := P.cross_pos j
  have hne : intPairToComplex (P.supports j).n ≠ 0 := by
    intro h
    have hc : cross (intPairToComplex (P.supports j).n)
        (intPairToComplex (P.supports (next7 j)).n) = 0 := by
      rw [h]; unfold cross; simp
    rw [cross_intPairToComplex] at hc
    have : intCross (P.supports j).n (P.supports (next7 j)).n = 0 := by exact_mod_cast hc
    omega
  exact norm_pos_iff.mpr hne

lemma norm_unitFrameNormal (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    ‖unitFrameNormal P a g j‖ = ‖intPairToComplex (P.supports j).n‖ := by
  unfold unitFrameNormal
  split_ifs
  · rfl
  · rw [norm_mul, norm_relRot hp, one_mul]

lemma norm_unitFrameNormal_pos (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    0 < ‖unitFrameNormal P a g j‖ := by
  rw [norm_unitFrameNormal P hp j]
  exact norm_support_pos P j

lemma unitFrameNormal_ne_zero (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    unitFrameNormal P a g j ≠ 0 :=
  norm_pos_iff.mp (norm_unitFrameNormal_pos P hp j)

lemma tunedNormal_toComplex (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    (tunedNormal P a g j).toComplex =
      (if j = P.desigIdx then ‖a.toComplex‖ else 1) • (unitFrame a * unitFrameNormal P a g j) := by
  unfold tunedNormal unitFrameNormal
  split_ifs
  · rw [GaussianRat.toComplex_mul, intPairToComplex_eq_ofIntPair]
    have ha_pos := norm_toComplex_pos hp.a_ne_zero
    have ha_eq : a.toComplex = (‖a.toComplex‖ : ℂ) * unitFrame a := by
      unfold unitFrame
      have hne : (‖a.toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
      field_simp [hne]
    conv_lhs => rw [ha_eq, mul_assoc]
    simp [Complex.real_smul]
  · rw [GaussianRat.toComplex_mul, intPairToComplex_eq_ofIntPair, one_smul]
    unfold relRot
    have hmul : unitFrame a * starRingEnd ℂ (unitFrame a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitFrame hp.a_ne_zero]; simp
    calc g.toComplex * intPairToComplex (P.supports j).n
        = g.toComplex * (unitFrame a * starRingEnd ℂ (unitFrame a)) *
            intPairToComplex (P.supports j).n := by rw [hmul, mul_one]
      _ = unitFrame a * (g.toComplex * starRingEnd ℂ (unitFrame a) *
            intPairToComplex (P.supports j).n) := by ring

lemma mem_tunedCapUnscaled_iff (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (y : ℂ) :
    unitFrame a * y ∈ tunedCapUnscaled P a g ↔ y ∈ unitFrameCapUnscaled P a g := by
  have ha_pos : 0 < ‖a.toComplex‖ := norm_toComplex_pos hp.a_ne_zero
  have hua : ‖unitFrame a‖ = 1 := norm_unitFrame hp.a_ne_zero
  constructor <;> intro h j <;> specialize h j
  · change dot (tunedNormal P a g j).toComplex (unitFrame a * y) ≤ (tunedRhs P j : ℝ) at h
    rw [tunedNormal_toComplex P hp j, dot_smul_left, dot_mul_both, hua, one_pow, one_mul] at h
    change dot (unitFrameNormal P a g j) y ≤ (tunedRhs P j : ℝ)
    split_ifs at h with hj
    · rw [hj] at h ⊢
      have hrhs : (tunedRhs P P.desigIdx : ℝ) = 0 := by simp [tunedRhs]
      rw [hrhs] at h ⊢
      nlinarith
    · linarith
  · change dot (unitFrameNormal P a g j) y ≤ (tunedRhs P j : ℝ) at h
    change dot (tunedNormal P a g j).toComplex (unitFrame a * y) ≤ (tunedRhs P j : ℝ)
    rw [tunedNormal_toComplex P hp j, dot_smul_left, dot_mul_both, hua, one_pow, one_mul]
    split_ifs with hj
    · rw [hj] at h ⊢
      have hrhs : (tunedRhs P P.desigIdx : ℝ) = 0 := by simp [tunedRhs]
      rw [hrhs] at h ⊢
      nlinarith
    · linarith

/-- Unit normal of nominal support `j`. -/
noncomputable def nomUnitNormal (P : Prototype7) (j : Fin 7) : ℂ :=
  (‖intPairToComplex (P.supports j).n‖⁻¹) • intPairToComplex (P.supports j).n

/-- Unit normal of tuned support `j` in the designated unit frame. -/
noncomputable def tunedUnitNormal (P : Prototype7) (a g : GaussianRat) (j : Fin 7) : ℂ :=
  (‖unitFrameNormal P a g j‖⁻¹) • unitFrameNormal P a g j

lemma norm_nomUnitNormal (P : Prototype7) (j : Fin 7) : ‖nomUnitNormal P j‖ = 1 := by
  unfold nomUnitNormal
  have hp := norm_support_pos P j
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hp)]

lemma norm_tunedUnitNormal (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) : ‖tunedUnitNormal P a g j‖ = 1 := by
  unfold tunedUnitNormal
  have hpos := norm_unitFrameNormal_pos P hp j
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hpos)]

lemma norm_tunedUnitNormal_sub_nom_le (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (j : Fin 7) :
    ‖tunedUnitNormal P a g j - nomUnitNormal P j‖ ≤ 2 / 10 ^ 6 := by
  unfold tunedUnitNormal nomUnitNormal
  rw [norm_unitFrameNormal P hp j]
  unfold unitFrameNormal
  split_ifs
  · simp; norm_num
  · have h1 : (‖intPairToComplex (P.supports j).n‖⁻¹ •
        (relRot a g * intPairToComplex (P.supports j).n)) -
        ‖intPairToComplex (P.supports j).n‖⁻¹ • intPairToComplex (P.supports j).n =
        (relRot a g - 1) * (‖intPairToComplex (P.supports j).n‖⁻¹ •
          intPairToComplex (P.supports j).n) := by
      simp [Complex.real_smul]; ring
    rw [h1, norm_mul]
    have h2 : ‖‖intPairToComplex (P.supports j).n‖⁻¹ • intPairToComplex (P.supports j).n‖ = 1 :=
      norm_nomUnitNormal P j
    rw [h2, mul_one]
    exact norm_relRot_sub_one_le hp

/-- Nominal consecutive unit-normal cross product is `≥ 1/√2 > 0.707`. -/
lemma nomUnitNormal_cross_gt (P : Prototype7) (j : Fin 7) :
    (707 : ℝ) / 1000 < cross (nomUnitNormal P j) (nomUnitNormal P (next7 j)) := by
  unfold nomUnitNormal
  rw [cross_smul_left, cross_smul_right, cross_intPairToComplex]
  have h1 : 0 < ‖intPairToComplex (P.supports j).n‖ := norm_support_pos P j
  have h2 : 0 < ‖intPairToComplex (P.supports (next7 j)).n‖ := norm_support_pos P (next7 j)
  have hcp : (0 : ℝ) < (intCross (P.supports j).n (P.supports (next7 j)).n : ℝ) := by
    exact_mod_cast P.cross_pos j
  have hsq : (intNormSq (P.supports j).n : ℝ) * (intNormSq (P.supports (next7 j)).n : ℝ) ≤
      2 * ((intCross (P.supports j).n (P.supports (next7 j)).n : ℝ)) ^ 2 := by
    exact_mod_cast P.sine_sq_ge_half j
  rw [← norm_intPairToComplex_sq, ← norm_intPairToComplex_sq] at hsq
  set c := (intCross (P.supports j).n (P.supports (next7 j)).n : ℝ)
  set r := ‖intPairToComplex (P.supports j).n‖ * ‖intPairToComplex (P.supports (next7 j)).n‖
  have hr : 0 < r := by positivity
  have hval : ‖intPairToComplex (P.supports j).n‖⁻¹ *
      (‖intPairToComplex (P.supports (next7 j)).n‖⁻¹ * c) = c / r := by
    dsimp [r]; field_simp [ne_of_gt h1, ne_of_gt h2]
  rw [hval, lt_div_iff₀ hr]
  have hsq' : r ^ 2 ≤ 2 * c ^ 2 := by dsimp [r]; nlinarith
  nlinarith

lemma abs_cross_tuned_sub_nom_le (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    |cross (tunedUnitNormal P a g j) (tunedUnitNormal P a g (next7 j)) -
      cross (nomUnitNormal P j) (nomUnitNormal P (next7 j))| ≤ 4 / 10 ^ 6 := by
  set μ₁ := tunedUnitNormal P a g j
  set μ₂ := tunedUnitNormal P a g (next7 j)
  set ν₁ := nomUnitNormal P j
  set ν₂ := nomUnitNormal P (next7 j)
  have hdiff : cross μ₁ μ₂ - cross ν₁ ν₂ =
      cross (μ₁ - ν₁) μ₂ + cross ν₁ (μ₂ - ν₂) := by
    simp [cross_sub_left, cross_sub_right]
  rw [hdiff]
  have h1 := abs_cross_le (μ₁ - ν₁) μ₂
  have h2 := abs_cross_le ν₁ (μ₂ - ν₂)
  rw [norm_tunedUnitNormal P hp (next7 j), mul_one] at h1
  rw [norm_nomUnitNormal P j, one_mul] at h2
  calc |cross (μ₁ - ν₁) μ₂ + cross ν₁ (μ₂ - ν₂)|
      ≤ |cross (μ₁ - ν₁) μ₂| + |cross ν₁ (μ₂ - ν₂)| := abs_add_le _ _
    _ ≤ ‖μ₁ - ν₁‖ + ‖μ₂ - ν₂‖ := add_le_add h1 h2
    _ ≤ 2 / 10 ^ 6 + 2 / 10 ^ 6 :=
        add_le_add (norm_tunedUnitNormal_sub_nom_le P hp j)
          (norm_tunedUnitNormal_sub_nom_le P hp (next7 j))
    _ = 4 / 10 ^ 6 := by norm_num

lemma abs_dot_tuned_sub_nom_le (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    |dot (tunedUnitNormal P a g j) (tunedUnitNormal P a g (next7 j)) -
      dot (nomUnitNormal P j) (nomUnitNormal P (next7 j))| ≤ 4 / 10 ^ 6 := by
  set μ₁ := tunedUnitNormal P a g j
  set μ₂ := tunedUnitNormal P a g (next7 j)
  set ν₁ := nomUnitNormal P j
  set ν₂ := nomUnitNormal P (next7 j)
  have hdiff : dot μ₁ μ₂ - dot ν₁ ν₂ =
      dot (μ₁ - ν₁) μ₂ + dot ν₁ (μ₂ - ν₂) := by
    simp [dot_sub_left, dot_sub_right]
  rw [hdiff]
  have h1 := abs_dot_le (μ₁ - ν₁) μ₂
  have h2 := abs_dot_le ν₁ (μ₂ - ν₂)
  rw [norm_tunedUnitNormal P hp (next7 j), mul_one] at h1
  rw [norm_nomUnitNormal P j, one_mul] at h2
  calc |dot (μ₁ - ν₁) μ₂ + dot ν₁ (μ₂ - ν₂)|
      ≤ |dot (μ₁ - ν₁) μ₂| + |dot ν₁ (μ₂ - ν₂)| := abs_add_le _ _
    _ ≤ ‖μ₁ - ν₁‖ + ‖μ₂ - ν₂‖ := add_le_add h1 h2
    _ ≤ 2 / 10 ^ 6 + 2 / 10 ^ 6 :=
        add_le_add (norm_tunedUnitNormal_sub_nom_le P hp j)
          (norm_tunedUnitNormal_sub_nom_le P hp (next7 j))
    _ = 4 / 10 ^ 6 := by norm_num

/-- Tuned consecutive unit-normal sine (cross product) remains `> 0.7`. -/
theorem tuned_sine_gt (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    (7 : ℝ) / 10 < cross (tunedUnitNormal P a g j) (tunedUnitNormal P a g (next7 j)) := by
  have hnom := nomUnitNormal_cross_gt P j
  have herr := abs_cross_tuned_sub_nom_le P hp j
  linarith [abs_le.mp herr]

/-- Consecutive rational tuned normals have strictly positive cross product. -/
theorem tuned_qcross_pos (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    0 < qcross (tunedNormal P a g j) (tunedNormal P a g (next7 j)) := by
  suffices h : (0 : ℝ) < cross (tunedNormal P a g j).toComplex (tunedNormal P a g (next7 j)).toComplex by
    rw [← qcross_toComplex] at h
    exact_mod_cast h
  rw [tunedNormal_toComplex P hp j, tunedNormal_toComplex P hp (next7 j),
      cross_smul_left, cross_smul_right, cross_mul_both,
      norm_unitFrame hp.a_ne_zero, one_pow, one_mul]
  have h1 : 0 < (if j = P.desigIdx then ‖a.toComplex‖ else (1 : ℝ)) := by
    split_ifs <;> [exact norm_toComplex_pos hp.a_ne_zero; norm_num]
  have h2 : 0 < (if next7 j = P.desigIdx then ‖a.toComplex‖ else (1 : ℝ)) := by
    split_ifs <;> [exact norm_toComplex_pos hp.a_ne_zero; norm_num]
  have hs := tuned_sine_gt P hp j
  unfold tunedUnitNormal at hs
  rw [cross_smul_left, cross_smul_right] at hs
  have hn1 := norm_unitFrameNormal_pos P hp j
  have hn2 := norm_unitFrameNormal_pos P hp (next7 j)
  have hcr : 0 < cross (unitFrameNormal P a g j) (unitFrameNormal P a g (next7 j)) := by
    by_contra hle
    push Not at hle
    have : ‖unitFrameNormal P a g j‖⁻¹ * (‖unitFrameNormal P a g (next7 j)‖⁻¹ *
        cross (unitFrameNormal P a g j) (unitFrameNormal P a g (next7 j))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
    linarith
  positivity

/-- In the designated unit frame, `unitFrameVertUnscaled P a g k` lies on supports `k - 1` and `k`. -/
lemma dot_unitFrameVertUnscaled_prev (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k : Fin 7) :
    dot (unitFrameNormal P a g (prev7 k)) (unitFrameVertUnscaled P a g k) =
      (tunedRhs P (prev7 k) : ℝ) := by
  have hd : qcross (tunedNormal P a g (prev7 k)) (tunedNormal P a g k) ≠ 0 := by
    have h := tuned_qcross_pos P hp (prev7 k)
    rw [next7_prev7] at h
    exact ne_of_gt h
  have hdot := dot_ratLineIntersect_left (tunedNormal P a g (prev7 k)) (tunedNormal P a g k)
    (tunedRhs P (prev7 k)) (tunedRhs P k) hd
  change dot (tunedNormal P a g (prev7 k)).toComplex (tunedVertUnscaled P a g k).toComplex = _ at hdot
  rw [tunedNormal_toComplex P hp (prev7 k), dot_smul_left, dot_mul_left] at hdot
  change (if prev7 k = P.desigIdx then ‖a.toComplex‖ else 1) *
      dot (unitFrameNormal P a g (prev7 k)) (unitFrameVertUnscaled P a g k) =
      (tunedRhs P (prev7 k) : ℝ) at hdot
  split_ifs at hdot with h
  · rw [h] at hdot ⊢
    have hrhs : (tunedRhs P P.desigIdx : ℝ) = 0 := by simp [tunedRhs]
    rw [hrhs] at hdot ⊢
    have ha_pos := norm_toComplex_pos hp.a_ne_zero
    nlinarith
  · linarith

lemma dot_unitFrameVertUnscaled_curr (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k : Fin 7) :
    dot (unitFrameNormal P a g k) (unitFrameVertUnscaled P a g k) =
      (tunedRhs P k : ℝ) := by
  have hd : qcross (tunedNormal P a g (prev7 k)) (tunedNormal P a g k) ≠ 0 := by
    have h := tuned_qcross_pos P hp (prev7 k)
    rw [next7_prev7] at h
    exact ne_of_gt h
  have hdot := dot_ratLineIntersect_right (tunedNormal P a g (prev7 k)) (tunedNormal P a g k)
    (tunedRhs P (prev7 k)) (tunedRhs P k) hd
  change dot (tunedNormal P a g k).toComplex (tunedVertUnscaled P a g k).toComplex = _ at hdot
  rw [tunedNormal_toComplex P hp k, dot_smul_left, dot_mul_left] at hdot
  change (if k = P.desigIdx then ‖a.toComplex‖ else 1) *
      dot (unitFrameNormal P a g k) (unitFrameVertUnscaled P a g k) =
      (tunedRhs P k : ℝ) at hdot
  split_ifs at hdot with h
  · rw [h] at hdot ⊢
    have hrhs : (tunedRhs P P.desigIdx : ℝ) = 0 := by simp [tunedRhs]
    rw [hrhs] at hdot ⊢
    have ha_pos := norm_toComplex_pos hp.a_ne_zero
    nlinarith
  · linarith

lemma intLinf_le_norm (n : ℤ × ℤ) : (intLinf n : ℝ) ≤ ‖intPairToComplex n‖ := by
  have hsq : (intLinf n : ℝ) ^ 2 ≤ ‖intPairToComplex n‖ ^ 2 := by
    rw [norm_intPairToComplex_sq]
    unfold intLinf intNormSq
    push_cast
    rcases le_total |(n.1 : ℝ)| |(n.2 : ℝ)| with h | h
    · rw [max_eq_right h]; nlinarith [sq_abs (n.2 : ℝ), sq_nonneg (n.1 : ℝ)]
    · rw [max_eq_left h]; nlinarith [sq_abs (n.1 : ℝ), sq_nonneg (n.2 : ℝ)]
  have hnn : 0 ≤ (intLinf n : ℝ) := by
    unfold intLinf; push_cast; exact le_trans (abs_nonneg _) (le_max_left _ _)
  nlinarith [norm_nonneg (intPairToComplex n)]

lemma norm_le_sqrt_two_mul_intLinf (n : ℤ × ℤ) :
    ‖intPairToComplex n‖ ^ 2 ≤ 2 * (intLinf n : ℝ) ^ 2 := by
  rw [norm_intPairToComplex_sq]
  unfold intLinf intNormSq
  push_cast
  have h1 : |(n.1 : ℝ)| ≤ max |(n.1 : ℝ)| |(n.2 : ℝ)| := le_max_left _ _
  have h2 : |(n.2 : ℝ)| ≤ max |(n.1 : ℝ)| |(n.2 : ℝ)| := le_max_right _ _
  have hs1 : (n.1 : ℝ) ^ 2 ≤ (max |(n.1 : ℝ)| |(n.2 : ℝ)|) ^ 2 := by
    nlinarith [sq_abs (n.1 : ℝ), abs_nonneg (n.1 : ℝ)]
  have hs2 : (n.2 : ℝ) ^ 2 ≤ (max |(n.1 : ℝ)| |(n.2 : ℝ)|) ^ 2 := by
    nlinarith [sq_abs (n.2 : ℝ), abs_nonneg (n.2 : ℝ)]
  linarith

lemma norm_nomVert_lt (P : Prototype7) (k : Fin 7) :
    ‖intPairToComplex (P.verts k)‖ < 216 := by
  have hsq : ‖intPairToComplex (P.verts k)‖ ^ 2 ≤ 46241 := by
    rw [norm_intPairToComplex_sq]
    exact_mod_cast P.vert_normSq_le k
  have hnn := norm_nonneg (intPairToComplex (P.verts k))
  nlinarith

/-- Unscaled vertex perturbation bound: each vertex moves by `< 0.072 < 0.1`. -/
theorem tuned_vertex_perturbation (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k : Fin 7) :
    ‖unitFrameVertUnscaled P a g k - intPairToComplex (P.verts k)‖ < 1 / 10 := by
  set y := unitFrameVertUnscaled P a g k
  set v := intPairToComplex (P.verts k)
  set μ₁ := tunedUnitNormal P a g (prev7 k)
  set μ₂ := tunedUnitNormal P a g k
  have hv_norm : ‖v‖ < 216 := norm_nomVert_lt P k
  have hres : ∀ j : Fin 7,
      (P.supports j).dotInt (P.verts k) = (P.supports j).b →
      dot (unitFrameNormal P a g j) y = (tunedRhs P j : ℝ) →
      |dot (tunedUnitNormal P a g j) (y - v)| ≤ 25 / 1000 := by
    intro j hon hdoty
    have hnj_pos : 0 < ‖intPairToComplex (P.supports j).n‖ := norm_support_pos P j
    have hdotv : dot (intPairToComplex (P.supports j).n) v = ((P.supports j).b : ℝ) := by
      rw [dot_intPairToComplex]
      exact_mod_cast hon
    have hμ : dot (tunedUnitNormal P a g j) (y - v) =
        ((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) / ‖intPairToComplex (P.supports j).n‖ -
        dot (tunedUnitNormal P a g j - nomUnitNormal P j) v := by
      rw [dot_sub_right, dot_sub_left]
      unfold tunedUnitNormal nomUnitNormal
      rw [norm_unitFrameNormal P hp j, dot_smul_left, dot_smul_left, dot_smul_left, hdoty, hdotv]
      ring
    rw [hμ]
    have hdiff : |((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) /
        ‖intPairToComplex (P.supports j).n‖| ≤ 2 / 100 := by
      unfold tunedRhs
      split_ifs with hj
      · rw [hj, P.desig_b_zero]; simp; norm_num
      · push_cast
        have hsub : ((P.supports j).b : ℝ) - (intLinf (P.supports j).n : ℝ) / 50 -
            ((P.supports j).b : ℝ) = -(intLinf (P.supports j).n : ℝ) / 50 := by ring
        rw [hsub, abs_div, abs_of_pos hnj_pos, div_le_iff₀ hnj_pos]
        have hlinf_nn : 0 ≤ (intLinf (P.supports j).n : ℝ) := by
          unfold intLinf; push_cast; exact le_trans (abs_nonneg _) (le_max_left _ _)
        have hlinf_le := intLinf_le_norm (P.supports j).n
        rw [show |-(intLinf (P.supports j).n : ℝ) / 50| = (intLinf (P.supports j).n : ℝ) / 50 by
          rw [abs_div, abs_neg, abs_of_nonneg hlinf_nn]; norm_num]
        linarith
    have hrot : |dot (tunedUnitNormal P a g j - nomUnitNormal P j) v| ≤ (2 / 10 ^ 6) * 216 := by
      calc |dot (tunedUnitNormal P a g j - nomUnitNormal P j) v|
          ≤ ‖tunedUnitNormal P a g j - nomUnitNormal P j‖ * ‖v‖ := abs_dot_le _ _
        _ ≤ (2 / 10 ^ 6) * 216 :=
            mul_le_mul (norm_tunedUnitNormal_sub_nom_le P hp j) (le_of_lt hv_norm)
              (norm_nonneg _) (by norm_num)
    calc |((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) / ‖intPairToComplex (P.supports j).n‖ -
            dot (tunedUnitNormal P a g j - nomUnitNormal P j) v|
        ≤ |((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) / ‖intPairToComplex (P.supports j).n‖| +
          |dot (tunedUnitNormal P a g j - nomUnitNormal P j) v| := abs_sub _ _
      _ ≤ 2 / 100 + (2 / 10 ^ 6) * 216 := add_le_add hdiff hrot
      _ ≤ 25 / 1000 := by norm_num
  have hr1 : |dot μ₁ (y - v)| ≤ 25 / 1000 :=
    hres (prev7 k) (P.vert_on_prev k) (dot_unitFrameVertUnscaled_prev P hp k)
  have hr2 : |dot μ₂ (y - v)| ≤ 25 / 1000 :=
    hres k (P.vert_on_curr k) (dot_unitFrameVertUnscaled_curr P hp k)
  have hcram := norm_mul_abs_cross_le μ₁ μ₂ (y - v)
  rw [norm_tunedUnitNormal P hp (prev7 k), norm_tunedUnitNormal P hp k, mul_one, mul_one] at hcram
  have hsine : (7 : ℝ) / 10 < cross μ₁ μ₂ := by
    have h := tuned_sine_gt P hp (prev7 k)
    rwa [next7_prev7] at h
  have habs_cr : (7 : ℝ) / 10 < |cross μ₁ μ₂| := lt_of_lt_of_le hsine (le_abs_self _)
  have hnn : 0 ≤ ‖y - v‖ := norm_nonneg _
  nlinarith

/-- Part (1a) of Lemma 5.2: every scaled tuned vertex has norm `≤ 41`. -/
theorem tuned_vert_radius_le (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k : Fin 7) :
    ‖(tunedVert P a g k).toComplex‖ ≤ 41 := by
  have hnorm_eq : ‖(tunedVert P a g k).toComplex‖ = ‖unitFrameVertUnscaled P a g k‖ / 10 := by
    unfold unitFrameVertUnscaled tunedVert
    rw [norm_mul, Complex.norm_conj, norm_unitFrame hp.a_ne_zero, one_mul]
    have h1 : (⟨(tunedVertUnscaled P a g k).re / 10, (tunedVertUnscaled P a g k).im / 10⟩ :
        GaussianRat).toComplex = ((10 : ℝ)⁻¹ : ℂ) * (tunedVertUnscaled P a g k).toComplex := by
      apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
    rw [h1, norm_mul, norm_inv]
    simp
    ring
  rw [hnorm_eq]
  have hv := norm_nomVert_lt P k
  have hpert := tuned_vertex_perturbation P hp k
  have htri : ‖unitFrameVertUnscaled P a g k‖ ≤
      ‖unitFrameVertUnscaled P a g k - intPairToComplex (P.verts k)‖ +
        ‖intPairToComplex (P.verts k)‖ := by
    simpa using norm_add_le (unitFrameVertUnscaled P a g k - intPairToComplex (P.verts k))
      (intPairToComplex (P.verts k))
  linarith

/-- Part (1b) of Lemma 5.2: every tuned half-angle cotangent is `< 4/5`. -/
theorem tuned_cot_lt (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (j : Fin 7) :
    cross (tunedUnitNormal P a g j) (tunedUnitNormal P a g (next7 j)) /
      (1 + dot (tunedUnitNormal P a g j) (tunedUnitNormal P a g (next7 j))) < 4 / 5 := by
  set ν₁ := nomUnitNormal P j
  set ν₂ := nomUnitNormal P (next7 j)
  set μ₁ := tunedUnitNormal P a g j
  set μ₂ := tunedUnitNormal P a g (next7 j)
  have hnom_cot : 4 * cross ν₁ ν₂ < 3 * (1 + dot ν₁ ν₂) := by
    have h1 : 0 < ‖intPairToComplex (P.supports j).n‖ := norm_support_pos P j
    have h2 : 0 < ‖intPairToComplex (P.supports (next7 j)).n‖ := norm_support_pos P (next7 j)
    have hr : 0 < ‖intPairToComplex (P.supports j).n‖ * ‖intPairToComplex (P.supports (next7 j)).n‖ :=
      by positivity
    have hcr : cross ν₁ ν₂ = (intCross (P.supports j).n (P.supports (next7 j)).n : ℝ) /
        (‖intPairToComplex (P.supports j).n‖ * ‖intPairToComplex (P.supports (next7 j)).n‖) := by
      unfold ν₁ ν₂ nomUnitNormal
      rw [cross_smul_left, cross_smul_right, cross_intPairToComplex]
      field_simp [ne_of_gt h1, ne_of_gt h2]
    have hdt : dot ν₁ ν₂ = (intDot (P.supports j).n (P.supports (next7 j)).n : ℝ) /
        (‖intPairToComplex (P.supports j).n‖ * ‖intPairToComplex (P.supports (next7 j)).n‖) := by
      unfold ν₁ ν₂ nomUnitNormal
      rw [dot_smul_left, dot_smul_right, dot_intPairToComplex]
      field_simp [ne_of_gt h1, ne_of_gt h2]
    rw [hcr, hdt]
    set c := (intCross (P.supports j).n (P.supports (next7 j)).n : ℝ)
    set d := (intDot (P.supports j).n (P.supports (next7 j)).n : ℝ)
    set r := ‖intPairToComplex (P.supports j).n‖ * ‖intPairToComplex (P.supports (next7 j)).n‖
    suffices h : 4 * c < 3 * (r + d) by
      have h' : 4 * (c / r) = (4 * c) / r := by ring
      have h'' : 3 * (1 + d / r) = (3 * (r + d)) / r := by field_simp [ne_of_gt hr]
      rw [h', h'']
      exact div_lt_div_of_pos_right h hr
    have hcot := P.cot_lt_three_quarters j
    rcases hcot with hle | hlt
    · have hle' : 4 * c - 3 * d ≤ 0 := by dsimp [c, d]; exact_mod_cast hle
      linarith
    · have hlt' : (4 * c - 3 * d) ^ 2 < 9 * ((intNormSq (P.supports j).n : ℝ) *
          (intNormSq (P.supports (next7 j)).n : ℝ)) := by
        have := (Int.cast_lt (R := ℝ)).mpr hlt
        push_cast at this
        linarith
      rw [← norm_intPairToComplex_sq, ← norm_intPairToComplex_sq] at hlt'
      have hr2 : r ^ 2 = ‖intPairToComplex (P.supports j).n‖ ^ 2 *
          ‖intPairToComplex (P.supports (next7 j)).n‖ ^ 2 := by dsimp [r]; ring
      nlinarith
  have hnom_cr := nomUnitNormal_cross_gt P j
  have herr_cr := abs_cross_tuned_sub_nom_le P hp j
  have herr_dt := abs_dot_tuned_sub_nom_le P hp j
  have hden_pos : 0 < 1 + dot μ₁ μ₂ := by
    have h1 := (abs_le.mp herr_dt).1
    linarith
  rw [div_lt_iff₀ hden_pos]
  have hcr_ub := (abs_le.mp herr_cr).2
  have hdt_lb := (abs_le.mp herr_dt).1
  linarith

/-- Part (1c) of Lemma 5.2: unscaled nonincident vertex-to-support distance `> 0.8`
    (so scaled distance `> 0.08`). -/
theorem tuned_nonincident_dist_unscaled_gt (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k j : Fin 7) (h1 : k ≠ j) (h2 : k ≠ next7 j) :
    (8 : ℝ) / 10 <
      ((tunedRhs P j : ℝ) - dot (unitFrameNormal P a g j) (unitFrameVertUnscaled P a g k)) /
        ‖unitFrameNormal P a g j‖ := by
  have hnj_pos : 0 < ‖intPairToComplex (P.supports j).n‖ := norm_support_pos P j
  rw [norm_unitFrameNormal P hp j]
  have hnom_dist : 1 ≤ (((P.supports j).b : ℝ) -
      dot (intPairToComplex (P.supports j).n) (intPairToComplex (P.verts k))) /
      ‖intPairToComplex (P.supports j).n‖ := by
    rw [one_le_div hnj_pos, dot_intPairToComplex]
    have hpos : (0 : ℝ) < ((P.supports j).b : ℝ) - ((P.supports j).dotInt (P.verts k) : ℝ) := by
      exact_mod_cast P.nonincident_pos k j h1 h2
    have hsq : ‖intPairToComplex (P.supports j).n‖ ^ 2 ≤
        (((P.supports j).b : ℝ) - ((P.supports j).dotInt (P.verts k) : ℝ)) ^ 2 := by
      rw [norm_intPairToComplex_sq]
      exact_mod_cast P.nonincident_dist_ge_one k j h1 h2
    have hdot_eq : ((P.supports j).dotInt (P.verts k) : ℝ) =
        (intDot (P.supports j).n (P.verts k) : ℝ) := by
      unfold IntSupport.dotInt intDot; push_cast; rfl
    rw [← hdot_eq]
    nlinarith
  set y := unitFrameVertUnscaled P a g k
  set v := intPairToComplex (P.verts k)
  have hdecomp :
      ((tunedRhs P j : ℝ) - dot (unitFrameNormal P a g j) y) / ‖intPairToComplex (P.supports j).n‖ =
      (((P.supports j).b : ℝ) - dot (intPairToComplex (P.supports j).n) v) /
        ‖intPairToComplex (P.supports j).n‖ +
      ((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) / ‖intPairToComplex (P.supports j).n‖ -
      dot (tunedUnitNormal P a g j - nomUnitNormal P j) v -
      dot (tunedUnitNormal P a g j) (y - v) := by
    rw [dot_sub_left, dot_sub_right]
    unfold tunedUnitNormal nomUnitNormal
    rw [norm_unitFrameNormal P hp j, dot_smul_left, dot_smul_left, dot_smul_left]
    ring
  rw [hdecomp]
  have hinset : -(2 : ℝ) / 100 ≤
      ((tunedRhs P j : ℝ) - ((P.supports j).b : ℝ)) / ‖intPairToComplex (P.supports j).n‖ := by
    unfold tunedRhs
    split_ifs with hj
    · rw [hj, P.desig_b_zero]; simp; norm_num
    · push_cast
      have hsub : ((P.supports j).b : ℝ) - (intLinf (P.supports j).n : ℝ) / 50 -
          ((P.supports j).b : ℝ) = -(intLinf (P.supports j).n : ℝ) / 50 := by ring
      rw [hsub, le_div_iff₀ hnj_pos]
      have := intLinf_le_norm (P.supports j).n
      linarith
  have hrot : |dot (tunedUnitNormal P a g j - nomUnitNormal P j) v| ≤ (2 / 10 ^ 6) * 216 := by
    calc |dot (tunedUnitNormal P a g j - nomUnitNormal P j) v|
        ≤ ‖tunedUnitNormal P a g j - nomUnitNormal P j‖ * ‖v‖ := abs_dot_le _ _
      _ ≤ (2 / 10 ^ 6) * 216 :=
          mul_le_mul (norm_tunedUnitNormal_sub_nom_le P hp j) (le_of_lt (norm_nomVert_lt P k))
            (norm_nonneg _) (by norm_num)
  have hpert : |dot (tunedUnitNormal P a g j) (y - v)| < 1 / 10 := by
    calc |dot (tunedUnitNormal P a g j) (y - v)|
        ≤ ‖tunedUnitNormal P a g j‖ * ‖y - v‖ := abs_dot_le _ _
      _ = ‖y - v‖ := by rw [norm_tunedUnitNormal P hp j, one_mul]
      _ < 1 / 10 := tuned_vertex_perturbation P hp k
  linarith [(abs_le.mp hrot).2, (abs_lt.mp hpert).2]

/-- Part (1c) at scale `1/10`: scaled nonincident vertex-to-support distance `> 0.08`. -/
theorem tuned_nonincident_dist_gt (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (k j : Fin 7) (h1 : k ≠ j) (h2 : k ≠ next7 j) :
    (8 : ℝ) / 100 <
      ((tunedRhs P j : ℝ) / 10 - dot (unitFrameNormal P a g j) (unitFrameVert P a g k)) /
        ‖unitFrameNormal P a g j‖ := by
  have h := tuned_nonincident_dist_unscaled_gt P hp k j h1 h2
  have hv : unitFrameVert P a g k = (1 / 10 : ℝ) • unitFrameVertUnscaled P a g k := by
    unfold unitFrameVert unitFrameVertUnscaled tunedVert
    have h1 : (⟨(tunedVertUnscaled P a g k).re / 10, (tunedVertUnscaled P a g k).im / 10⟩ :
        GaussianRat).toComplex = (1 / 10 : ℝ) • (tunedVertUnscaled P a g k).toComplex := by
      apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
    rw [h1, mul_smul_comm]
  rw [hv, dot_smul_right]
  have heq : ((tunedRhs P j : ℝ) / 10 - 1 / 10 * dot (unitFrameNormal P a g j)
      (unitFrameVertUnscaled P a g k)) / ‖unitFrameNormal P a g j‖ =
      ((tunedRhs P j : ℝ) - dot (unitFrameNormal P a g j)
      (unitFrameVertUnscaled P a g k)) / ‖unitFrameNormal P a g j‖ / 10 := by ring
  linarith

/-- General containment lemma: any point `y ∈ unitFrameCapUnscaled P a g` with `‖y‖ < 402`
    lies in the nominal cap `nominalCapUnscaled P`. -/
lemma mem_nominalCapUnscaled_of_norm_lt (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) {y : ℂ}
    (hy : y ∈ unitFrameCapUnscaled P a g) (hnorm : ‖y‖ < 402) :
    y ∈ nominalCapUnscaled P := by
  intro j
  have hyj := hy j
  dsimp only at hyj
  unfold unitFrameNormal tunedRhs at hyj
  by_cases hj : j = P.desigIdx
  · rw [if_pos hj, if_pos hj] at hyj
    dsimp only
    rw [hj] at hyj ⊢
    rw [P.desig_b_zero]; simpa using hyj
  · rw [if_neg hj, if_neg hj] at hyj
    push_cast at hyj
    have hnj := norm_support_pos P j
    have hdiff : dot (intPairToComplex (P.supports j).n) y -
        dot (relRot a g * intPairToComplex (P.supports j).n) y ≤
        (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 402 := by
      have heq : intPairToComplex (P.supports j).n - relRot a g * intPairToComplex (P.supports j).n =
          -(relRot a g - 1) * intPairToComplex (P.supports j).n := by ring
      rw [← dot_sub_left, heq]
      calc dot (-(relRot a g - 1) * intPairToComplex (P.supports j).n) y
          ≤ |dot (-(relRot a g - 1) * intPairToComplex (P.supports j).n) y| := le_abs_self _
        _ ≤ ‖-(relRot a g - 1) * intPairToComplex (P.supports j).n‖ * ‖y‖ := abs_dot_le _ _
        _ = ‖relRot a g - 1‖ * ‖intPairToComplex (P.supports j).n‖ * ‖y‖ := by
            rw [norm_mul, norm_neg]
        _ ≤ (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 402 := by
            have h1 := norm_relRot_sub_one_le hp
            have h2 : ‖relRot a g - 1‖ * ‖intPairToComplex (P.supports j).n‖ ≤
                (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            exact mul_le_mul h2 (le_of_lt hnorm) (norm_nonneg y) (by positivity)
    have hlinf_lb : (14 : ℝ) / 1000 * ‖intPairToComplex (P.supports j).n‖ ≤
        (intLinf (P.supports j).n : ℝ) / 50 := by
      have h2 := norm_le_sqrt_two_mul_intLinf (P.supports j).n
      have hlinf_nn : 0 ≤ (intLinf (P.supports j).n : ℝ) := by
        unfold intLinf; push_cast; exact le_trans (abs_nonneg _) (le_max_left _ _)
      nlinarith
    change dot (intPairToComplex (P.supports j).n) y ≤ ((P.supports j).b : ℝ)
    linarith

/-- Guaranteed rectangle `[rx0, rx1] × [ry0, ry1]` lies in `interior (unitFrameCapUnscaled P a g)`. -/
theorem tuned_rect_subset_interior_unscaled (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) {y : ℂ}
    (hx0 : (P.rx0 : ℝ) ≤ y.re) (hx1 : y.re ≤ (P.rx1 : ℝ))
    (hy0 : (P.ry0 : ℝ) ≤ y.im) (hy1 : y.im ≤ (P.ry1 : ℝ)) :
    y ∈ interior (unitFrameCapUnscaled P a g) := by
  unfold unitFrameCapUnscaled
  rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero P hp)]
  -- Check strict inequality at all 4 corners
  have hcorner : ∀ c : ℤ × ℤ,
      c ∈ [(P.rx0, P.ry0), (P.rx1, P.ry0), (P.rx1, P.ry1), (P.rx0, P.ry1)] →
      intPairToComplex c ∈ strictPolySet (unitFrameNormal P a g) (fun j => (tunedRhs P j : ℝ)) := by
    intro c hc j
    have hnj_pos := norm_support_pos P j
    have hc_norm : ‖intPairToComplex c‖ < 205 := by
      have hsq : ‖intPairToComplex c‖ ^ 2 ≤ 41725 := by
        rw [norm_intPairToComplex_sq]
        exact_mod_cast P.rect_corner_normSq_le c hc
      nlinarith [norm_nonneg (intPairToComplex c)]
    have hnom_slack : 5 * ‖intPairToComplex (P.supports j).n‖ ≤
        ((P.supports j).b : ℝ) - dot (intPairToComplex (P.supports j).n) (intPairToComplex c) := by
      rw [dot_intPairToComplex]
      have hpos : (0 : ℝ) < ((P.supports j).b : ℝ) - ((P.supports j).dotInt c : ℝ) := by
        exact_mod_cast P.rect_corner_pos c hc j
      have hsq : 25 * ‖intPairToComplex (P.supports j).n‖ ^ 2 ≤
          (((P.supports j).b : ℝ) - ((P.supports j).dotInt c : ℝ)) ^ 2 := by
        rw [norm_intPairToComplex_sq]
        exact_mod_cast P.rect_corner_dist_ge_five c hc j
      have hdot_eq : ((P.supports j).dotInt c : ℝ) = (intDot (P.supports j).n c : ℝ) := by
        unfold IntSupport.dotInt intDot; push_cast; rfl
      rw [← hdot_eq]
      nlinarith
    have hrot : |dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n)
        (intPairToComplex c)| ≤ (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 205 := by
      have hsub_norm : ‖unitFrameNormal P a g j - intPairToComplex (P.supports j).n‖ ≤
          (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ := by
        unfold unitFrameNormal
        split_ifs
        · simp
        · rw [show relRot a g * intPairToComplex (P.supports j).n - intPairToComplex (P.supports j).n =
            (relRot a g - 1) * intPairToComplex (P.supports j).n by ring, norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_relRot_sub_one_le hp) (norm_nonneg _)
      calc |dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n) (intPairToComplex c)|
          ≤ ‖unitFrameNormal P a g j - intPairToComplex (P.supports j).n‖ *
              ‖intPairToComplex c‖ := abs_dot_le _ _
        _ ≤ (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 205 :=
            mul_le_mul hsub_norm (le_of_lt hc_norm) (norm_nonneg _) (by positivity)
    have hinset : ((P.supports j).b : ℝ) - (tunedRhs P j : ℝ) ≤
        ‖intPairToComplex (P.supports j).n‖ / 50 := by
      unfold tunedRhs
      split_ifs with hj
      · rw [hj, P.desig_b_zero]; simp; positivity
      · push_cast
        have := intLinf_le_norm (P.supports j).n
        linarith
    have hdot_split : dot (unitFrameNormal P a g j) (intPairToComplex c) =
        dot (intPairToComplex (P.supports j).n) (intPairToComplex c) +
        dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n) (intPairToComplex c) := by
      rw [dot_sub_left]; ring
    rw [hdot_split]
    linarith [(abs_le.mp hrot).2]
  -- Bilinear convex combination of the 4 corners
  intro j
  have h00 := hcorner (P.rx0, P.ry0) (by simp) j
  have h10 := hcorner (P.rx1, P.ry0) (by simp) j
  have h11 := hcorner (P.rx1, P.ry1) (by simp) j
  have h01 := hcorner (P.rx0, P.ry1) (by simp) j
  -- Write dot (n) y = n.re * y.re + n.im * y.im and bound using corners
  unfold dot at h00 h10 h11 h01 ⊢
  unfold intPairToComplex at h00 h10 h11 h01
  simp only at h00 h10 h11 h01
  set nx := (unitFrameNormal P a g j).re
  set ny := (unitFrameNormal P a g j).im
  rcases le_or_gt 0 nx with hnx | hnx <;> rcases le_or_gt 0 ny with hny | hny
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Helper: `dot (conj w * n) (conj w * y) = dot n y` when `‖w‖ = 1`. -/
lemma dot_conj_mul_both {w : ℂ} (hw : ‖w‖ = 1) (n y : ℂ) :
    dot (starRingEnd ℂ w * n) (starRingEnd ℂ w * y) = dot n y := by
  rw [dot_mul_both, Complex.norm_conj, hw, one_pow, one_mul]

/-- Bounding box norm `< 402` for `protoInUpper` in the designated unit frame. -/
lemma unitFrameCapUnscaled_norm_lt_inUpper {a g : GaussianRat} (hp : AdmissibleParams a g)
    {y : ℂ} (hy : y ∈ unitFrameCapUnscaled protoInUpper a g) : ‖y‖ < 402 := by
  set w := relRot a g
  have hw_norm : ‖w‖ = 1 := norm_relRot hp
  have hw_err : ‖w - 1‖ ≤ 2 / 10 ^ 6 := norm_relRot_sub_one_le hp
  have hwc : |w.re - 1| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_re_le_norm (w - 1); simpa using le_trans this hw_err
  have hws : |w.im| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_im_le_norm (w - 1); simpa using le_trans this hw_err
  set z := starRingEnd ℂ w * y
  have hz_norm : ‖z‖ = ‖y‖ := by rw [norm_mul, Complex.norm_conj, hw_norm, one_mul]
  have hdot_w : ∀ n : ℂ, dot (w * n) y = dot n z := fun n => dot_mul_left w n y
  have h0 := hy ⟨0, by omega⟩
  have h2 := hy ⟨2, by omega⟩
  have h4 := hy ⟨4, by omega⟩
  have h6 := hy ⟨6, by omega⟩
  simp only [unitFrameNormal, tunedRhs, protoInUpper, protoInUpperSupports, intPairToComplex,
             intLinf] at h0 h2 h4 h6
  norm_num at h0 h2 h4 h6
  rw [hdot_w] at h0 h2 h4
  have h6' : dot (starRingEnd ℂ w * ⟨-1, -1⟩) z ≤ 0 := by
    rwa [dot_conj_mul_both hw_norm]
  unfold dot at h0 h2 h4 h6'
  simp only [mul_re, mul_im, conj_re, conj_im] at h0 h2 h4 h6'
  have hc1 := (abs_le.mp hwc).1
  have hc2 := (abs_le.mp hwc).2
  have hs1 := (abs_le.mp hws).1
  have hs2 := (abs_le.mp hws).2
  have hzim_lb : 30 ≤ z.im := by linarith
  have hzim_ub : z.im ≤ 90 := by linarith
  have hzre_ub : z.re ≤ 140 := by linarith
  have hzre_lb : -92 ≤ z.re := by nlinarith
  have hz_sq : ‖z‖ ^ 2 < 402 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [← hz_norm]
  nlinarith [norm_nonneg z]

/-- Bounding box norm `< 402` for `protoOutUpper` in the designated unit frame. -/
lemma unitFrameCapUnscaled_norm_lt_outUpper {a g : GaussianRat} (hp : AdmissibleParams a g)
    {y : ℂ} (hy : y ∈ unitFrameCapUnscaled protoOutUpper a g) : ‖y‖ < 402 := by
  set w := relRot a g
  have hw_norm : ‖w‖ = 1 := norm_relRot hp
  have hw_err : ‖w - 1‖ ≤ 2 / 10 ^ 6 := norm_relRot_sub_one_le hp
  have hwc : |w.re - 1| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_re_le_norm (w - 1); simpa using le_trans this hw_err
  have hws : |w.im| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_im_le_norm (w - 1); simpa using le_trans this hw_err
  set z := starRingEnd ℂ w * y
  have hz_norm : ‖z‖ = ‖y‖ := by rw [norm_mul, Complex.norm_conj, hw_norm, one_mul]
  have hdot_w : ∀ n : ℂ, dot (w * n) y = dot n z := fun n => dot_mul_left w n y
  have h0 := hy ⟨0, by omega⟩
  have h2 := hy ⟨2, by omega⟩
  have h3 := hy ⟨3, by omega⟩
  have h5 := hy ⟨5, by omega⟩
  simp only [unitFrameNormal, tunedRhs, protoOutUpper, protoOutUpperSupports, intPairToComplex,
             intLinf] at h0 h2 h3 h5
  norm_num at h0 h2 h3 h5
  rw [hdot_w] at h0 h3 h5
  have h2' : dot (starRingEnd ℂ w * ⟨1, 1⟩) z ≤ 0 := by
    rwa [dot_conj_mul_both hw_norm]
  unfold dot at h0 h2' h3 h5
  simp only [mul_re, mul_im, conj_re, conj_im] at h0 h2' h3 h5
  have hc1 := (abs_le.mp hwc).1
  have hc2 := (abs_le.mp hwc).2
  have hs1 := (abs_le.mp hws).1
  have hs2 := (abs_le.mp hws).2
  have hzim_lb : 20 ≤ z.im := by linarith
  have hzim_ub : z.im ≤ 80 := by linarith
  have hzre_lb : -200 ≤ z.re := by linarith
  have hzre_ub : z.re ≤ 0 := by nlinarith
  have hz_sq : ‖z‖ ^ 2 < 402 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [← hz_norm]
  nlinarith [norm_nonneg z]

/-- Bounding box norm `< 402` for `protoInLower` in the designated unit frame. -/
lemma unitFrameCapUnscaled_norm_lt_inLower {a g : GaussianRat} (hp : AdmissibleParams a g)
    {y : ℂ} (hy : y ∈ unitFrameCapUnscaled protoInLower a g) : ‖y‖ < 402 := by
  set w := relRot a g
  have hw_norm : ‖w‖ = 1 := norm_relRot hp
  have hw_err : ‖w - 1‖ ≤ 2 / 10 ^ 6 := norm_relRot_sub_one_le hp
  have hwc : |w.re - 1| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_re_le_norm (w - 1); simpa using le_trans this hw_err
  have hws : |w.im| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_im_le_norm (w - 1); simpa using le_trans this hw_err
  set z := starRingEnd ℂ w * y
  have hz_norm : ‖z‖ = ‖y‖ := by rw [norm_mul, Complex.norm_conj, hw_norm, one_mul]
  have hdot_w : ∀ n : ℂ, dot (w * n) y = dot n z := fun n => dot_mul_left w n y
  have h0 := hy ⟨0, by omega⟩
  have h2 := hy ⟨2, by omega⟩
  have h4 := hy ⟨4, by omega⟩
  have h6 := hy ⟨6, by omega⟩
  simp only [unitFrameNormal, tunedRhs, protoInLower, Prototype7.reflectX, IntSupport.reflectX,
             protoInUpper, protoInUpperSupports, intPairToComplex, intLinf] at h0 h2 h4 h6
  norm_num at h0 h2 h4 h6
  rw [hdot_w] at h2 h4 h6
  have h0' : dot (starRingEnd ℂ w * ⟨-1, 1⟩) z ≤ 0 := by
    rwa [dot_conj_mul_both hw_norm]
  unfold dot at h0' h2 h4 h6
  simp only [mul_re, mul_im, conj_re, conj_im] at h0' h2 h4 h6
  have hc1 := (abs_le.mp hwc).1
  have hc2 := (abs_le.mp hwc).2
  have hs1 := (abs_le.mp hws).1
  have hs2 := (abs_le.mp hws).2
  have hzim_ub : z.im ≤ -30 := by linarith
  have hzim_lb : -90 ≤ z.im := by linarith
  have hzre_ub : z.re ≤ 140 := by linarith
  have hzre_lb : -92 ≤ z.re := by nlinarith
  have hz_sq : ‖z‖ ^ 2 < 402 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [← hz_norm]
  nlinarith [norm_nonneg z]

/-- Bounding box norm `< 402` for `protoOutLower` in the designated unit frame. -/
lemma unitFrameCapUnscaled_norm_lt_outLower {a g : GaussianRat} (hp : AdmissibleParams a g)
    {y : ℂ} (hy : y ∈ unitFrameCapUnscaled protoOutLower a g) : ‖y‖ < 402 := by
  set w := relRot a g
  have hw_norm : ‖w‖ = 1 := norm_relRot hp
  have hw_err : ‖w - 1‖ ≤ 2 / 10 ^ 6 := norm_relRot_sub_one_le hp
  have hwc : |w.re - 1| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_re_le_norm (w - 1); simpa using le_trans this hw_err
  have hws : |w.im| ≤ 2 / 10 ^ 6 := by
    have := Complex.abs_im_le_norm (w - 1); simpa using le_trans this hw_err
  set z := starRingEnd ℂ w * y
  have hz_norm : ‖z‖ = ‖y‖ := by rw [norm_mul, Complex.norm_conj, hw_norm, one_mul]
  have hdot_w : ∀ n : ℂ, dot (w * n) y = dot n z := fun n => dot_mul_left w n y
  have h1 := hy ⟨1, by omega⟩
  have h3 := hy ⟨3, by omega⟩
  have h4 := hy ⟨4, by omega⟩
  have h6 := hy ⟨6, by omega⟩
  simp only [unitFrameNormal, tunedRhs, protoOutLower, Prototype7.reflectX, IntSupport.reflectX,
             protoOutUpper, protoOutUpperSupports, intPairToComplex, intLinf] at h1 h3 h4 h6
  norm_num at h1 h3 h4 h6
  rw [hdot_w] at h1 h3 h6
  have h4' : dot (starRingEnd ℂ w * ⟨1, -1⟩) z ≤ 0 := by
    rwa [dot_conj_mul_both hw_norm]
  unfold dot at h1 h3 h4' h6
  simp only [mul_re, mul_im, conj_re, conj_im] at h1 h3 h4' h6
  have hc1 := (abs_le.mp hwc).1
  have hc2 := (abs_le.mp hwc).2
  have hs1 := (abs_le.mp hws).1
  have hs2 := (abs_le.mp hws).2
  have hzim_ub : z.im ≤ -20 := by linarith
  have hzim_lb : -80 ≤ z.im := by linarith
  have hzre_lb : -200 ≤ z.re := by linarith
  have hzre_ub : z.re ≤ 0 := by nlinarith
  have hz_sq : ‖z‖ ^ 2 < 402 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [← hz_norm]
  nlinarith [norm_nonneg z]

/-- Containment of each tuned cap inside its rotated nominal cap (in designated unit frame). -/
theorem unitFrameCapUnscaled_subset_nominal_inUpper {a g : GaussianRat} (hp : AdmissibleParams a g) :
    unitFrameCapUnscaled protoInUpper a g ⊆ nominalCapUnscaled protoInUpper :=
  fun _ hy => mem_nominalCapUnscaled_of_norm_lt protoInUpper hp hy
    (unitFrameCapUnscaled_norm_lt_inUpper hp hy)

theorem unitFrameCapUnscaled_subset_nominal_outUpper {a g : GaussianRat} (hp : AdmissibleParams a g) :
    unitFrameCapUnscaled protoOutUpper a g ⊆ nominalCapUnscaled protoOutUpper :=
  fun _ hy => mem_nominalCapUnscaled_of_norm_lt protoOutUpper hp hy
    (unitFrameCapUnscaled_norm_lt_outUpper hp hy)

theorem unitFrameCapUnscaled_subset_nominal_inLower {a g : GaussianRat} (hp : AdmissibleParams a g) :
    unitFrameCapUnscaled protoInLower a g ⊆ nominalCapUnscaled protoInLower :=
  fun _ hy => mem_nominalCapUnscaled_of_norm_lt protoInLower hp hy
    (unitFrameCapUnscaled_norm_lt_inLower hp hy)

theorem unitFrameCapUnscaled_subset_nominal_outLower {a g : GaussianRat} (hp : AdmissibleParams a g) :
    unitFrameCapUnscaled protoOutLower a g ⊆ nominalCapUnscaled protoOutLower :=
  fun _ hy => mem_nominalCapUnscaled_of_norm_lt protoOutLower hp hy
    (unitFrameCapUnscaled_norm_lt_outLower hp hy)

/-- Designated facet of `unitFrameCapUnscaled P a g`. -/
def unitFrameDesigFacetUnscaled (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  {y ∈ unitFrameCapUnscaled P a g | dot (unitFrameNormal P a g P.desigIdx) y = 0}

/-- Designated facet of `unitFrameCap P a g` (at scale `1/10`). -/
def unitFrameDesigFacet (P : Prototype7) (a g : GaussianRat) : Set ℂ :=
  {y ∈ unitFrameCap P a g | dot (unitFrameNormal P a g P.desigIdx) y = 0}

/-- Helper: a point `p : ℤ × ℤ` on the designated line with nominal slack `≥ 1` on all nonport
    supports and norm `< 205` lies on the tuned designated facet. -/
lemma mem_desigFacet_of_slack (P : Prototype7) {a g : GaussianRat} (hp : AdmissibleParams a g)
    (p : ℤ × ℤ)
    (hdesig : (P.supports P.desigIdx).dotInt p = 0)
    (hnorm : intNormSq p ≤ 41725)
    (hslack : ∀ j : Fin 7, j ≠ P.desigIdx →
      0 < (P.supports j).b - (P.supports j).dotInt p ∧
      intNormSq (P.supports j).n ≤ ((P.supports j).b - (P.supports j).dotInt p) ^ 2) :
    intPairToComplex p ∈ unitFrameDesigFacetUnscaled P a g := by
  have hp_norm : ‖intPairToComplex p‖ < 205 := by
    have hsq : ‖intPairToComplex p‖ ^ 2 ≤ 41725 := by
      rw [norm_intPairToComplex_sq]; exact_mod_cast hnorm
    nlinarith [norm_nonneg (intPairToComplex p)]
  have hdot_desig : dot (unitFrameNormal P a g P.desigIdx) (intPairToComplex p) = 0 := by
    simp only [unitFrameNormal, ↓reduceIte, dot_intPairToComplex]
    have : intDot (P.supports P.desigIdx).n p = (P.supports P.desigIdx).dotInt p := rfl
    rw [this, hdesig]; simp
  refine ⟨?_, hdot_desig⟩
  intro j
  by_cases hj : j = P.desigIdx
  · rw [hj, hdot_desig]; simp [tunedRhs]
  · have ⟨hpos_int, hsq_int⟩ := hslack j hj
    have hnj_pos := norm_support_pos P j
    have hnom_slack : ‖intPairToComplex (P.supports j).n‖ ≤
        ((P.supports j).b : ℝ) - dot (intPairToComplex (P.supports j).n) (intPairToComplex p) := by
      rw [dot_intPairToComplex]
      have hpos : (0 : ℝ) < ((P.supports j).b : ℝ) - ((P.supports j).dotInt p : ℝ) := by
        exact_mod_cast hpos_int
      have hsq : ‖intPairToComplex (P.supports j).n‖ ^ 2 ≤
          (((P.supports j).b : ℝ) - ((P.supports j).dotInt p : ℝ)) ^ 2 := by
        rw [norm_intPairToComplex_sq]; exact_mod_cast hsq_int
      have hdot_eq : ((P.supports j).dotInt p : ℝ) = (intDot (P.supports j).n p : ℝ) := by
        unfold IntSupport.dotInt intDot; push_cast; rfl
      rw [← hdot_eq]; nlinarith
    have hrot : |dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n)
        (intPairToComplex p)| ≤ (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 205 := by
      have hsub : ‖unitFrameNormal P a g j - intPairToComplex (P.supports j).n‖ ≤
          (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ := by
        unfold unitFrameNormal; rw [if_neg hj]
        rw [show relRot a g * intPairToComplex (P.supports j).n - intPairToComplex (P.supports j).n =
          (relRot a g - 1) * intPairToComplex (P.supports j).n by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_relRot_sub_one_le hp) (norm_nonneg _)
      calc |dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n) (intPairToComplex p)|
          ≤ ‖unitFrameNormal P a g j - intPairToComplex (P.supports j).n‖ *
              ‖intPairToComplex p‖ := abs_dot_le _ _
        _ ≤ (2 / 10 ^ 6) * ‖intPairToComplex (P.supports j).n‖ * 205 :=
            mul_le_mul hsub (le_of_lt hp_norm) (norm_nonneg _) (by positivity)
    have hinset : ((P.supports j).b : ℝ) - (tunedRhs P j : ℝ) ≤
        ‖intPairToComplex (P.supports j).n‖ / 50 := by
      unfold tunedRhs; rw [if_neg hj]; push_cast
      have := intLinf_le_norm (P.supports j).n; linarith
    have hdot_split : dot (unitFrameNormal P a g j) (intPairToComplex p) =
        dot (intPairToComplex (P.supports j).n) (intPairToComplex p) +
        dot (unitFrameNormal P a g j - intPairToComplex (P.supports j).n) (intPairToComplex p) := by
      rw [dot_sub_left]; ring
    rw [hdot_split]
    linarith [(abs_le.mp hrot).2]

/-- Part (2a) of Lemma 5.2 (unscaled): upper input designated facet contains `(-h, h)` for `h ∈ [35, 85]`. -/
theorem inUpper_desigFacet_contains {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 35 ≤ h) (hhi : h ≤ 85) :
    (⟨-h, h⟩ : ℂ) ∈ unitFrameDesigFacetUnscaled protoInUpper a g := by
  have hp1 : intPairToComplex (-35, 35) ∈ unitFrameDesigFacetUnscaled protoInUpper a g :=
    mem_desigFacet_of_slack protoInUpper hp (-35, 35) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoInUpper] <;> decide)
  have hp2 : intPairToComplex (-85, 85) ∈ unitFrameDesigFacetUnscaled protoInUpper a g :=
    mem_desigFacet_of_slack protoInUpper hp (-85, 85) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoInUpper] <;> decide)
  set t := (h - 35) / 50
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have heq : (⟨-h, h⟩ : ℂ) = (1 - t) • intPairToComplex (-35, 35) +
      t • intPairToComplex (-85, 85) := by
    apply Complex.ext <;> simp [intPairToComplex, t] <;> ring
  rw [heq]
  refine ⟨polySet_convex _ _ hp1.1 hp2.1 ht0 ht1, ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, hp1.2, hp2.2]
  ring

/-- Part (2b) of Lemma 5.2 (unscaled): upper output designated facet contains `(-h, h)` for `h ∈ [30, 70]`. -/
theorem outUpper_desigFacet_contains {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 30 ≤ h) (hhi : h ≤ 70) :
    (⟨-h, h⟩ : ℂ) ∈ unitFrameDesigFacetUnscaled protoOutUpper a g := by
  have hp1 : intPairToComplex (-30, 30) ∈ unitFrameDesigFacetUnscaled protoOutUpper a g :=
    mem_desigFacet_of_slack protoOutUpper hp (-30, 30) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoOutUpper] <;> decide)
  have hp2 : intPairToComplex (-70, 70) ∈ unitFrameDesigFacetUnscaled protoOutUpper a g :=
    mem_desigFacet_of_slack protoOutUpper hp (-70, 70) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoOutUpper] <;> decide)
  set t := (h - 30) / 40
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have heq : (⟨-h, h⟩ : ℂ) = (1 - t) • intPairToComplex (-30, 30) +
      t • intPairToComplex (-70, 70) := by
    apply Complex.ext <;> simp [intPairToComplex, t] <;> ring
  rw [heq]
  refine ⟨polySet_convex _ _ hp1.1 hp2.1 ht0 ht1, ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, hp1.2, hp2.2]
  ring

/-- Part (2c) of Lemma 5.2 (unscaled): lower input designated facet contains `(-h, -h)` for `h ∈ [35, 85]`. -/
theorem inLower_desigFacet_contains {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 35 ≤ h) (hhi : h ≤ 85) :
    (⟨-h, -h⟩ : ℂ) ∈ unitFrameDesigFacetUnscaled protoInLower a g := by
  have hp1 : intPairToComplex (-35, -35) ∈ unitFrameDesigFacetUnscaled protoInLower a g :=
    mem_desigFacet_of_slack protoInLower hp (-35, -35) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoInLower, Prototype7.reflectX, protoInUpper] <;> decide)
  have hp2 : intPairToComplex (-85, -85) ∈ unitFrameDesigFacetUnscaled protoInLower a g :=
    mem_desigFacet_of_slack protoInLower hp (-85, -85) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoInLower, Prototype7.reflectX, protoInUpper] <;> decide)
  set t := (h - 35) / 50
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have heq : (⟨-h, -h⟩ : ℂ) = (1 - t) • intPairToComplex (-35, -35) +
      t • intPairToComplex (-85, -85) := by
    apply Complex.ext <;> simp [intPairToComplex, t] <;> ring
  rw [heq]
  refine ⟨polySet_convex _ _ hp1.1 hp2.1 ht0 ht1, ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, hp1.2, hp2.2]
  ring

/-- Part (2d) of Lemma 5.2 (unscaled): lower output designated facet contains `(-h, -h)` for `h ∈ [30, 70]`. -/
theorem outLower_desigFacet_contains {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 30 ≤ h) (hhi : h ≤ 70) :
    (⟨-h, -h⟩ : ℂ) ∈ unitFrameDesigFacetUnscaled protoOutLower a g := by
  have hp1 : intPairToComplex (-30, -30) ∈ unitFrameDesigFacetUnscaled protoOutLower a g :=
    mem_desigFacet_of_slack protoOutLower hp (-30, -30) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoOutLower, Prototype7.reflectX, protoOutUpper] <;> decide)
  have hp2 : intPairToComplex (-70, -70) ∈ unitFrameDesigFacetUnscaled protoOutLower a g :=
    mem_desigFacet_of_slack protoOutLower hp (-70, -70) (by decide) (by decide) (by
      intro j hj; fin_cases j <;> simp_all [protoOutLower, Prototype7.reflectX, protoOutUpper] <;> decide)
  set t := (h - 30) / 40
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have heq : (⟨-h, -h⟩ : ℂ) = (1 - t) • intPairToComplex (-30, -30) +
      t • intPairToComplex (-70, -70) := by
    apply Complex.ext <;> simp [intPairToComplex, t] <;> ring
  rw [heq]
  refine ⟨polySet_convex _ _ hp1.1 hp2.1 ht0 ht1, ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, hp1.2, hp2.2]
  ring

/-- Scaling equivalence between `unitFrameCap` (scale `1/10`) and `unitFrameCapUnscaled`. -/
lemma mem_unitFrameCap_iff (P : Prototype7) (a g : GaussianRat) (y : ℂ) :
    y ∈ unitFrameCap P a g ↔ (10 : ℝ) • y ∈ unitFrameCapUnscaled P a g := by
  constructor <;> intro h j <;> specialize h j
  · change dot (unitFrameNormal P a g j) ((10 : ℝ) • y) ≤ (tunedRhs P j : ℝ)
    change dot (unitFrameNormal P a g j) y ≤ (tunedRhs P j : ℝ) / 10 at h
    rw [dot_smul_right]; linarith
  · change dot (unitFrameNormal P a g j) y ≤ (tunedRhs P j : ℝ) / 10
    change dot (unitFrameNormal P a g j) ((10 : ℝ) • y) ≤ (tunedRhs P j : ℝ) at h
    rw [dot_smul_right] at h; linarith

lemma mem_interior_unitFrameCap_iff (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) (y : ℂ) :
    y ∈ interior (unitFrameCap P a g) ↔ (10 : ℝ) • y ∈ interior (unitFrameCapUnscaled P a g) := by
  unfold unitFrameCap unitFrameCapUnscaled
  rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero P hp),
      interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero P hp)]
  constructor <;> intro h j <;> specialize h j
  · change dot (unitFrameNormal P a g j) ((10 : ℝ) • y) < (tunedRhs P j : ℝ)
    change dot (unitFrameNormal P a g j) y < (tunedRhs P j : ℝ) / 10 at h
    rw [dot_smul_right]; linarith
  · change dot (unitFrameNormal P a g j) y < (tunedRhs P j : ℝ) / 10
    change dot (unitFrameNormal P a g j) ((10 : ℝ) • y) < (tunedRhs P j : ℝ) at h
    rw [dot_smul_right] at h; linarith

lemma mem_unitFrameDesigFacet_iff (P : Prototype7) (a g : GaussianRat) (y : ℂ) :
    y ∈ unitFrameDesigFacet P a g ↔ (10 : ℝ) • y ∈ unitFrameDesigFacetUnscaled P a g := by
  unfold unitFrameDesigFacet unitFrameDesigFacetUnscaled
  simp only [Set.mem_setOf_eq, mem_unitFrameCap_iff, dot_smul_right]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

/-- Part (2) of Lemma 5.2 at scale `1/10`: designated facet intervals `[3.5, 8.5]` / `[3, 7]`
    and guaranteed interior rectangles `[-1, 9] × [3.5, 8.5]` / `[-19, -9] × [2.5, 7.5]`
    (and their horizontal reflections). -/
theorem inUpper_desigFacet_scaled {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 35 / 10 ≤ h) (hhi : h ≤ 85 / 10) :
    (⟨-h, h⟩ : ℂ) ∈ unitFrameDesigFacet protoInUpper a g := by
  rw [mem_unitFrameDesigFacet_iff]
  have heq : (10 : ℝ) • (⟨-h, h⟩ : ℂ) = ⟨-(10 * h), 10 * h⟩ := by
    apply Complex.ext <;> simp
  rw [heq]
  exact inUpper_desigFacet_contains hp (by linarith) (by linarith)

theorem outUpper_desigFacet_scaled {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 3 ≤ h) (hhi : h ≤ 7) :
    (⟨-h, h⟩ : ℂ) ∈ unitFrameDesigFacet protoOutUpper a g := by
  rw [mem_unitFrameDesigFacet_iff]
  have heq : (10 : ℝ) • (⟨-h, h⟩ : ℂ) = ⟨-(10 * h), 10 * h⟩ := by
    apply Complex.ext <;> simp
  rw [heq]
  exact outUpper_desigFacet_contains hp (by linarith) (by linarith)

theorem inLower_desigFacet_scaled {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 35 / 10 ≤ h) (hhi : h ≤ 85 / 10) :
    (⟨-h, -h⟩ : ℂ) ∈ unitFrameDesigFacet protoInLower a g := by
  rw [mem_unitFrameDesigFacet_iff]
  have heq : (10 : ℝ) • (⟨-h, -h⟩ : ℂ) = ⟨-(10 * h), -(10 * h)⟩ := by
    apply Complex.ext <;> simp
  rw [heq]
  exact inLower_desigFacet_contains hp (by linarith) (by linarith)

theorem outLower_desigFacet_scaled {a g : GaussianRat} (hp : AdmissibleParams a g)
    {h : ℝ} (hlo : 3 ≤ h) (hhi : h ≤ 7) :
    (⟨-h, -h⟩ : ℂ) ∈ unitFrameDesigFacet protoOutLower a g := by
  rw [mem_unitFrameDesigFacet_iff]
  have heq : (10 : ℝ) • (⟨-h, -h⟩ : ℂ) = ⟨-(10 * h), -(10 * h)⟩ := by
    apply Complex.ext <;> simp
  rw [heq]
  exact outLower_desigFacet_contains hp (by linarith) (by linarith)

theorem inUpper_rect_scaled {a g : GaussianRat} (hp : AdmissibleParams a g) {y : ℂ}
    (hx0 : -1 ≤ y.re) (hx1 : y.re ≤ 9) (hy0 : 35 / 10 ≤ y.im) (hy1 : y.im ≤ 85 / 10) :
    y ∈ interior (unitFrameCap protoInUpper a g) := by
  rw [mem_interior_unitFrameCap_iff _ hp]
  apply tuned_rect_subset_interior_unscaled protoInUpper hp <;>
    simp [protoInUpper] <;> linarith

theorem inLower_rect_scaled {a g : GaussianRat} (hp : AdmissibleParams a g) {y : ℂ}
    (hx0 : -1 ≤ y.re) (hx1 : y.re ≤ 9) (hy0 : -(85 / 10) ≤ y.im) (hy1 : y.im ≤ -(35 / 10)) :
    y ∈ interior (unitFrameCap protoInLower a g) := by
  rw [mem_interior_unitFrameCap_iff _ hp]
  apply tuned_rect_subset_interior_unscaled protoInLower hp <;>
    simp [protoInLower, Prototype7.reflectX, protoInUpper] <;> linarith

theorem outUpper_rect_scaled {a g : GaussianRat} (hp : AdmissibleParams a g) {y : ℂ}
    (hx0 : -19 ≤ y.re) (hx1 : y.re ≤ -9) (hy0 : 25 / 10 ≤ y.im) (hy1 : y.im ≤ 75 / 10) :
    y ∈ interior (unitFrameCap protoOutUpper a g) := by
  rw [mem_interior_unitFrameCap_iff _ hp]
  apply tuned_rect_subset_interior_unscaled protoOutUpper hp <;>
    simp [protoOutUpper] <;> linarith

theorem outLower_rect_scaled {a g : GaussianRat} (hp : AdmissibleParams a g) {y : ℂ}
    (hx0 : -19 ≤ y.re) (hx1 : y.re ≤ -9) (hy0 : -(75 / 10) ≤ y.im) (hy1 : y.im ≤ -(25 / 10)) :
    y ∈ interior (unitFrameCap protoOutLower a g) := by
  rw [mem_interior_unitFrameCap_iff _ hp]
  apply tuned_rect_subset_interior_unscaled protoOutLower hp <;>
    simp [protoOutLower, Prototype7.reflectX, protoOutUpper] <;> linarith

/-! ## Section 4: Step 3 — One-Sided Diagonal Sliding Cone (Lemma 5.2 Part 3) -/

/-- Translate a set `S ⊆ ℂ` by `δ : ℂ`. -/
def translateSet (δ : ℂ) (S : Set ℂ) : Set ℂ := {y | y - δ ∈ S}

/-- At `δ = 0`, independently tuned input and output V-ports (in their common designated unit frame)
    have pairwise disjoint cap interiors and share segments `[3.5, 7]` / `[-7, -3.5]` on their
    upper and lower designated facets. -/
theorem vport_at_zero_disjoint_and_shared
    {a_in g_in a_out g_out : GaussianRat}
    (hin : AdmissibleParams a_in g_in) (hout : AdmissibleParams a_out g_out) :
    Disjoint (interior (unitFrameCap protoInUpper a_in g_in))
             (interior (unitFrameCap protoOutUpper a_out g_out)) ∧
    Disjoint (interior (unitFrameCap protoInLower a_in g_in))
             (interior (unitFrameCap protoOutLower a_out g_out)) ∧
    Disjoint (interior (unitFrameCap protoInUpper a_in g_in))
             (interior (unitFrameCap protoOutLower a_out g_out)) ∧
    Disjoint (interior (unitFrameCap protoInLower a_in g_in))
             (interior (unitFrameCap protoOutUpper a_out g_out)) ∧
    (∀ h : ℝ, 35 / 10 ≤ h → h ≤ 7 →
      (⟨-h, h⟩ : ℂ) ∈ unitFrameDesigFacet protoInUpper a_in g_in ∩
                      unitFrameDesigFacet protoOutUpper a_out g_out) ∧
    (∀ h : ℝ, 35 / 10 ≤ h → h ≤ 7 →
      (⟨-h, -h⟩ : ℂ) ∈ unitFrameDesigFacet protoInLower a_in g_in ∩
                       unitFrameDesigFacet protoOutLower a_out g_out) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Upper vs Upper: opposite designated halfplanes
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [mem_interior_unitFrameCap_iff _ hin] at hy1
    rw [mem_interior_unitFrameCap_iff _ hout] at hy2
    unfold unitFrameCapUnscaled at hy1 hy2
    rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)] at hy1
    rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)] at hy2
    have h1 := hy1 ⟨6, by omega⟩
    have h2 := hy2 ⟨2, by omega⟩
    simp only [unitFrameNormal, tunedRhs, protoInUpper, protoInUpperSupports,
               protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h1 h2
    norm_num at h1 h2
    linarith
  · -- Lower vs Lower: opposite designated halfplanes
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [mem_interior_unitFrameCap_iff _ hin] at hy1
    rw [mem_interior_unitFrameCap_iff _ hout] at hy2
    unfold unitFrameCapUnscaled at hy1 hy2
    rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)] at hy1
    rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)] at hy2
    have h1 := hy1 ⟨0, by omega⟩
    have h2 := hy2 ⟨4, by omega⟩
    simp only [unitFrameNormal, tunedRhs, protoInLower, protoOutLower, Prototype7.reflectX,
               IntSupport.reflectX, protoInUpper, protoInUpperSupports,
               protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h1 h2
    norm_num at h1 h2
    linarith
  · -- Upper input (`y.im ≥ 3`) vs Lower output (`y.im ≤ -2`)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := unitFrameCapUnscaled_subset_nominal_inUpper hin
      ((mem_unitFrameCap_iff _ _ _ _).mp (interior_subset hy1)) ⟨0, by omega⟩
    have h2 := unitFrameCapUnscaled_subset_nominal_outLower hout
      ((mem_unitFrameCap_iff _ _ _ _).mp (interior_subset hy2)) ⟨6, by omega⟩
    simp only [protoInUpper, protoInUpperSupports, protoOutLower, Prototype7.reflectX,
               IntSupport.reflectX, protoOutUpper, protoOutUpperSupports,
               intPairToComplex, dot] at h1 h2
    norm_num at h1 h2
    linarith
  · -- Lower input (`y.im ≤ -3`) vs Upper output (`y.im ≥ 2`)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := unitFrameCapUnscaled_subset_nominal_inLower hin
      ((mem_unitFrameCap_iff _ _ _ _).mp (interior_subset hy1)) ⟨6, by omega⟩
    have h2 := unitFrameCapUnscaled_subset_nominal_outUpper hout
      ((mem_unitFrameCap_iff _ _ _ _).mp (interior_subset hy2)) ⟨0, by omega⟩
    simp only [protoInLower, Prototype7.reflectX, IntSupport.reflectX, protoInUpper,
               protoInUpperSupports, protoOutUpper, protoOutUpperSupports,
               intPairToComplex, dot] at h1 h2
    norm_num at h1 h2
    linarith
  · intro h hlo hhi
    exact ⟨inUpper_desigFacet_scaled hin hlo (by linarith),
           outUpper_desigFacet_scaled hout (by linarith) hhi⟩
  · intro h hlo hhi
    exact ⟨inLower_desigFacet_scaled hin hlo (by linarith),
           outLower_desigFacet_scaled hout (by linarith) hhi⟩

/-- Step 3 of Lemma 5.2 (unscaled): for independently chosen admissible `(a_in, g_in)` and
    `(a_out, g_out)` in the common designated unit frame, if the input port translated by `δ`
    has disjoint cap interiors from the output port and makes either upper or lower
    corresponding-facet contact, then `δ.re ≥ |δ.im|`. -/
theorem vport_sliding_cone_unscaled
    {a_in g_in a_out g_out : GaussianRat}
    (hin : AdmissibleParams a_in g_in) (hout : AdmissibleParams a_out g_out)
    (δ : ℂ)
    (hdisj_up : Disjoint (translateSet δ (interior (unitFrameCapUnscaled protoInUpper a_in g_in)))
                         (interior (unitFrameCapUnscaled protoOutUpper a_out g_out)))
    (hdisj_low : Disjoint (translateSet δ (interior (unitFrameCapUnscaled protoInLower a_in g_in)))
                          (interior (unitFrameCapUnscaled protoOutLower a_out g_out)))
    (hcontact :
      (∃ p : ℂ, p ∈ translateSet δ (unitFrameDesigFacetUnscaled protoInUpper a_in g_in) ∧
                p ∈ unitFrameDesigFacetUnscaled protoOutUpper a_out g_out) ∨
      (∃ p : ℂ, p ∈ translateSet δ (unitFrameDesigFacetUnscaled protoInLower a_in g_in) ∧
                p ∈ unitFrameDesigFacetUnscaled protoOutLower a_out g_out)) :
    |δ.im| ≤ δ.re := by
  rcases hcontact with ⟨p, hp_in, hp_out⟩ | ⟨p, hp_in, hp_out⟩
  · -- Upper-facet contact: `δ = (-t, t)`
    have hp_out_eq : p.re + p.im = 0 := by
      have h := hp_out.2
      simp only [unitFrameNormal, protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h
      norm_num at h; linarith
    have hp_in_eq : (p.re - δ.re) + (p.im - δ.im) = 0 := by
      have h := hp_in.2
      simp only [unitFrameNormal, protoInUpper, protoInUpperSupports, intPairToComplex, dot,
                 sub_re, sub_im] at h
      norm_num at h; linarith
    set t := δ.im
    have hδre : δ.re = -t := by linarith
    by_cases ht : t ≤ 0
    · rw [abs_of_nonpos ht]; linarith
    · exfalso
      push Not at ht
      -- Bound `t ≤ 50` from nominal caps
      have hp_im_ub : p.im ≤ 80 := by
        have h := unitFrameCapUnscaled_subset_nominal_outUpper hout hp_out.1 ⟨3, by omega⟩
        simp only [protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h
        norm_num at h; linarith
      have hp_im_lb : 30 ≤ p.im - t := by
        have h := unitFrameCapUnscaled_subset_nominal_inUpper hin hp_in.1 ⟨0, by omega⟩
        simp only [protoInUpper, protoInUpperSupports, intPairToComplex, dot, sub_re, sub_im] at h
        norm_num at h; linarith
      have ht_ub : t ≤ 50 := by linarith
      -- Choose interior height `y ∈ (-69, -31) ∩ (t - 84, t - 36)`
      set y := (max (-69 : ℝ) (t - 84) + min (-31 : ℝ) (t - 36)) / 2
      have hylo : max (-69 : ℝ) (t - 84) < min (-31 : ℝ) (t - 36) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        constructor <;> constructor <;> linarith
      have hy_gt_69 : -69 < y := by
        have : -69 ≤ max (-69 : ℝ) (t - 84) := le_max_left _ _
        dsimp [y]; linarith
      have hy_lt_31 : y < -31 := by
        have : min (-31 : ℝ) (t - 36) ≤ -31 := min_le_left _ _
        dsimp [y]; linarith
      have hy_gt_t84 : t - 84 < y := by
        have : t - 84 ≤ max (-69 : ℝ) (t - 84) := le_max_right _ _
        dsimp [y]; linarith
      have hy_lt_t36 : y < t - 36 := by
        have : min (-31 : ℝ) (t - 36) ≤ t - 36 := min_le_right _ _
        dsimp [y]; linarith
      -- Witness `q = (y - t, y)` lies in BOTH `interior C_out^low` and `δ + interior C_in^low`
      set q : ℂ := ⟨y - t, y⟩
      have hq_out : q ∈ interior (unitFrameCapUnscaled protoOutLower a_out g_out) := by
        unfold unitFrameCapUnscaled
        rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)]
        have hrect : (⟨-90, y⟩ : ℂ) ∈ strictPolySet (unitFrameNormal protoOutLower a_out g_out)
            (fun j => (tunedRhs protoOutLower j : ℝ)) := by
          have := tuned_rect_subset_interior_unscaled protoOutLower hout (y := ⟨-90, y⟩)
            (by simp [protoOutLower, Prototype7.reflectX, protoOutUpper]; norm_num)
            (by simp [protoOutLower, Prototype7.reflectX, protoOutUpper])
            (by simp [protoOutLower, Prototype7.reflectX, protoOutUpper]; linarith)
            (by simp [protoOutLower, Prototype7.reflectX, protoOutUpper]; linarith)
          unfold unitFrameCapUnscaled at this
          rwa [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)] at this
        have hfac : (⟨y, y⟩ : ℂ) ∈ unitFrameCapUnscaled protoOutLower a_out g_out := by
          have h := (outLower_desigFacet_contains hout (h := -y) (by linarith) (by linarith)).1
          simpa using h
        set lam := (y - t - (-90)) / (y - (-90))
        have hden : 0 < y - (-90) := by linarith
        have hlam0 : 0 ≤ lam := by dsimp [lam]; exact div_nonneg (by linarith) (le_of_lt hden)
        have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one hden]; linarith
        have hq_eq : q = (1 - lam) • (⟨-90, y⟩ : ℂ) + lam • (⟨y, y⟩ : ℂ) := by
          apply Complex.ext
          · simp only [q, add_re, smul_re, smul_eq_mul, lam]
            field_simp [ne_of_gt hden]; ring
          · simp only [q, add_im, smul_im, smul_eq_mul]; ring
        rw [hq_eq]
        exact strictPolySet_combo _ _ hrect hfac hlam0 hlam1
      have hq_in : q ∈ translateSet δ (interior (unitFrameCapUnscaled protoInLower a_in g_in)) := by
        change q - δ ∈ interior (unitFrameCapUnscaled protoInLower a_in g_in)
        unfold unitFrameCapUnscaled
        rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)]
        have hrect : (⟨0, y - t⟩ : ℂ) ∈ strictPolySet (unitFrameNormal protoInLower a_in g_in)
            (fun j => (tunedRhs protoInLower j : ℝ)) := by
          have := tuned_rect_subset_interior_unscaled protoInLower hin (y := ⟨0, y - t⟩)
            (by simp [protoInLower, Prototype7.reflectX, protoInUpper])
            (by simp [protoInLower, Prototype7.reflectX, protoInUpper])
            (by simp [protoInLower, Prototype7.reflectX, protoInUpper]; linarith)
            (by simp [protoInLower, Prototype7.reflectX, protoInUpper]; linarith)
          unfold unitFrameCapUnscaled at this
          rwa [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)] at this
        have hfac : (⟨y - t, y - t⟩ : ℂ) ∈ unitFrameCapUnscaled protoInLower a_in g_in := by
          have h := (inLower_desigFacet_contains hin (h := t - y) (by linarith) (by linarith)).1
          have heq : (⟨-(t - y), -(t - y)⟩ : ℂ) = ⟨y - t, y - t⟩ := by
            apply Complex.ext <;> simp
          rwa [heq] at h
        set lam := y / (y - t)
        have hden : y - t < 0 := by linarith
        have hlam0 : 0 ≤ lam := by
          dsimp [lam]; exact div_nonneg_of_nonpos (by linarith) (le_of_lt hden)
        have hlam1 : lam < 1 := by
          dsimp [lam]; rw [div_lt_one_of_neg hden]; linarith
        have hqd_eq : q - δ = (1 - lam) • (⟨0, y - t⟩ : ℂ) + lam • (⟨y - t, y - t⟩ : ℂ) := by
          apply Complex.ext
          · simp only [q, sub_re, add_re, smul_re, smul_eq_mul, hδre, lam]
            field_simp [ne_of_lt hden]; ring
          · simp only [q, sub_im, add_im, smul_im, smul_eq_mul, t]; ring
        rw [hqd_eq]
        exact strictPolySet_combo _ _ hrect hfac hlam0 hlam1
      exact Set.disjoint_left.mp hdisj_low hq_in hq_out
  · -- Lower-facet contact: `δ = (-t, -t)`
    have hp_out_eq : p.re - p.im = 0 := by
      have h := hp_out.2
      simp only [unitFrameNormal, protoOutLower, Prototype7.reflectX, IntSupport.reflectX,
                 protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h
      norm_num at h; linarith
    have hp_in_eq : (p.re - δ.re) - (p.im - δ.im) = 0 := by
      have h := hp_in.2
      simp only [unitFrameNormal, protoInLower, Prototype7.reflectX, IntSupport.reflectX,
                 protoInUpper, protoInUpperSupports, intPairToComplex, dot,
                 sub_re, sub_im] at h
      norm_num at h; linarith
    set t := -δ.im
    have hδre : δ.re = -t := by linarith
    have hδim : δ.im = -t := by linarith
    by_cases ht : t ≤ 0
    · rw [hδim, abs_of_nonneg (by linarith)]; linarith
    · exfalso
      push Not at ht
      -- Bound `t ≤ 50` from nominal caps
      have hp_im_lb : -80 ≤ p.im := by
        have h := unitFrameCapUnscaled_subset_nominal_outLower hout hp_out.1 ⟨3, by omega⟩
        simp only [protoOutLower, Prototype7.reflectX, IntSupport.reflectX,
                   protoOutUpper, protoOutUpperSupports, intPairToComplex, dot] at h
        norm_num at h; linarith
      have hp_im_ub : p.im + t ≤ -30 := by
        have h := unitFrameCapUnscaled_subset_nominal_inLower hin hp_in.1 ⟨6, by omega⟩
        simp only [protoInLower, Prototype7.reflectX, IntSupport.reflectX,
                   protoInUpper, protoInUpperSupports, intPairToComplex, dot, sub_re, sub_im] at h
        norm_num at h; linarith
      have ht_ub : t ≤ 50 := by linarith
      -- Choose interior height `y ∈ (31, 69) ∩ (36 - t, 84 - t)`
      set y := (max (31 : ℝ) (36 - t) + min (69 : ℝ) (84 - t)) / 2
      have hylo : max (31 : ℝ) (36 - t) < min (69 : ℝ) (84 - t) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        constructor <;> constructor <;> linarith
      have hy_gt_31 : 31 < y := by
        have : 31 ≤ max (31 : ℝ) (36 - t) := le_max_left _ _
        dsimp [y]; linarith
      have hy_lt_69 : y < 69 := by
        have : min (69 : ℝ) (84 - t) ≤ 69 := min_le_left _ _
        dsimp [y]; linarith
      have hy_gt_36t : 36 - t < y := by
        have : 36 - t ≤ max (31 : ℝ) (36 - t) := le_max_right _ _
        dsimp [y]; linarith
      have hy_lt_84t : y < 84 - t := by
        have : min (69 : ℝ) (84 - t) ≤ 84 - t := min_le_right _ _
        dsimp [y]; linarith
      -- Witness `q = (-y - t, y)` lies in BOTH `interior C_out^up` and `δ + interior C_in^up`
      set q : ℂ := ⟨-y - t, y⟩
      have hq_out : q ∈ interior (unitFrameCapUnscaled protoOutUpper a_out g_out) := by
        unfold unitFrameCapUnscaled
        rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)]
        have hrect : (⟨-90, y⟩ : ℂ) ∈ strictPolySet (unitFrameNormal protoOutUpper a_out g_out)
            (fun j => (tunedRhs protoOutUpper j : ℝ)) := by
          have := tuned_rect_subset_interior_unscaled protoOutUpper hout (y := ⟨-90, y⟩)
            (by simp [protoOutUpper]; norm_num) (by simp [protoOutUpper])
            (by simp [protoOutUpper]; linarith) (by simp [protoOutUpper]; linarith)
          unfold unitFrameCapUnscaled at this
          rwa [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hout)] at this
        have hfac : (⟨-y, y⟩ : ℂ) ∈ unitFrameCapUnscaled protoOutUpper a_out g_out :=
          (outUpper_desigFacet_contains hout (h := y) (by linarith) (by linarith)).1
        set lam := (-y - t - (-90)) / (-y - (-90))
        have hden : 0 < -y - (-90) := by linarith
        have hlam0 : 0 ≤ lam := by dsimp [lam]; exact div_nonneg (by linarith) (le_of_lt hden)
        have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one hden]; linarith
        have hq_eq : q = (1 - lam) • (⟨-90, y⟩ : ℂ) + lam • (⟨-y, y⟩ : ℂ) := by
          apply Complex.ext
          · simp only [q, add_re, smul_re, smul_eq_mul, lam]
            field_simp [ne_of_gt hden]; ring
          · simp only [q, add_im, smul_im, smul_eq_mul]; ring
        rw [hq_eq]
        exact strictPolySet_combo _ _ hrect hfac hlam0 hlam1
      have hq_in : q ∈ translateSet δ (interior (unitFrameCapUnscaled protoInUpper a_in g_in)) := by
        change q - δ ∈ interior (unitFrameCapUnscaled protoInUpper a_in g_in)
        unfold unitFrameCapUnscaled
        rw [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)]
        have hrect : (⟨0, y + t⟩ : ℂ) ∈ strictPolySet (unitFrameNormal protoInUpper a_in g_in)
            (fun j => (tunedRhs protoInUpper j : ℝ)) := by
          have := tuned_rect_subset_interior_unscaled protoInUpper hin (y := ⟨0, y + t⟩)
            (by simp [protoInUpper]) (by simp [protoInUpper])
            (by simp [protoInUpper]; linarith) (by simp [protoInUpper]; linarith)
          unfold unitFrameCapUnscaled at this
          rwa [interior_polySet_eq_strictPolySet _ _ (unitFrameNormal_ne_zero _ hin)] at this
        have hfac : (⟨-(y + t), y + t⟩ : ℂ) ∈ unitFrameCapUnscaled protoInUpper a_in g_in :=
          (inUpper_desigFacet_contains hin (h := y + t) (by linarith) (by linarith)).1
        set lam := y / (y + t)
        have hden : 0 < y + t := by linarith
        have hlam0 : 0 ≤ lam := by dsimp [lam]; exact div_nonneg (by linarith) (le_of_lt hden)
        have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one hden]; linarith
        have hqd_eq : q - δ = (1 - lam) • (⟨0, y + t⟩ : ℂ) + lam • (⟨-(y + t), y + t⟩ : ℂ) := by
          apply Complex.ext
          · simp only [q, sub_re, add_re, smul_re, smul_eq_mul, hδre, lam]
            field_simp [ne_of_gt hden]; ring
          · simp only [q, sub_im, add_im, smul_im, smul_eq_mul, hδim]; ring
        rw [hqd_eq]
        exact strictPolySet_combo _ _ hrect hfac hlam0 hlam1
      exact Set.disjoint_left.mp hdisj_up hq_in hq_out

/-- Step 3 of Lemma 5.2 (at scale `1/10`): any corresponding-facet contact between interior-disjoint
    V-ports implies `δ.re ≥ |δ.im|`. -/
theorem vport_sliding_cone
    {a_in g_in a_out g_out : GaussianRat}
    (hin : AdmissibleParams a_in g_in) (hout : AdmissibleParams a_out g_out)
    (δ : ℂ)
    (hdisj_up : Disjoint (translateSet δ (interior (unitFrameCap protoInUpper a_in g_in)))
                         (interior (unitFrameCap protoOutUpper a_out g_out)))
    (hdisj_low : Disjoint (translateSet δ (interior (unitFrameCap protoInLower a_in g_in)))
                          (interior (unitFrameCap protoOutLower a_out g_out)))
    (hcontact :
      (∃ p : ℂ, p ∈ translateSet δ (unitFrameDesigFacet protoInUpper a_in g_in) ∧
                p ∈ unitFrameDesigFacet protoOutUpper a_out g_out) ∨
      (∃ p : ℂ, p ∈ translateSet δ (unitFrameDesigFacet protoInLower a_in g_in) ∧
                p ∈ unitFrameDesigFacet protoOutLower a_out g_out)) :
    |δ.im| ≤ δ.re := by
  have hscale_disj : ∀ P₁ P₂,
      Disjoint (translateSet δ (interior (unitFrameCap P₁ a_in g_in)))
               (interior (unitFrameCap P₂ a_out g_out)) →
      Disjoint (translateSet ((10 : ℝ) • δ) (interior (unitFrameCapUnscaled P₁ a_in g_in)))
               (interior (unitFrameCapUnscaled P₂ a_out g_out)) := by
    intro P₁ P₂ hd
    rw [Set.disjoint_left] at hd ⊢
    intro y hy1 hy2
    set y' : ℂ := (1 / 10 : ℝ) • y
    have hy_eq : (10 : ℝ) • y' = y := by simp [y']
    have hy1' : y' ∈ translateSet δ (interior (unitFrameCap P₁ a_in g_in)) := by
      change y' - δ ∈ interior (unitFrameCap P₁ a_in g_in)
      rw [mem_interior_unitFrameCap_iff _ hin]
      have : (10 : ℝ) • (y' - δ) = y - (10 : ℝ) • δ := by
        rw [smul_sub, hy_eq]
      rw [this]; exact hy1
    have hy2' : y' ∈ interior (unitFrameCap P₂ a_out g_out) := by
      rw [mem_interior_unitFrameCap_iff _ hout, hy_eq]; exact hy2
    exact hd hy1' hy2'
  have hcontact' :
      (∃ p : ℂ, p ∈ translateSet ((10 : ℝ) • δ) (unitFrameDesigFacetUnscaled protoInUpper a_in g_in) ∧
                p ∈ unitFrameDesigFacetUnscaled protoOutUpper a_out g_out) ∨
      (∃ p : ℂ, p ∈ translateSet ((10 : ℝ) • δ) (unitFrameDesigFacetUnscaled protoInLower a_in g_in) ∧
                p ∈ unitFrameDesigFacetUnscaled protoOutLower a_out g_out) := by
    rcases hcontact with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · left
      refine ⟨(10 : ℝ) • p, ?_, (mem_unitFrameDesigFacet_iff _ _ _ _).mp h2⟩
      change (10 : ℝ) • p - (10 : ℝ) • δ ∈ unitFrameDesigFacetUnscaled protoInUpper a_in g_in
      rw [← smul_sub]
      exact (mem_unitFrameDesigFacet_iff _ _ _ _).mp h1
    · right
      refine ⟨(10 : ℝ) • p, ?_, (mem_unitFrameDesigFacet_iff _ _ _ _).mp h2⟩
      change (10 : ℝ) • p - (10 : ℝ) • δ ∈ unitFrameDesigFacetUnscaled protoInLower a_in g_in
      rw [← smul_sub]
      exact (mem_unitFrameDesigFacet_iff _ _ _ _).mp h1
  have h := vport_sliding_cone_unscaled hin hout ((10 : ℝ) • δ)
    (hscale_disj _ _ hdisj_up) (hscale_disj _ _ hdisj_low) hcontact'
  simp only [smul_im, smul_re, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
  linarith

/-! ## Section 5: Lemma 5.3 Part 1 — Inward-Disk Property (10) for Convex Polygons -/

/-- Next index modulo `m` (for `m > 0`). -/
def nextFin {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- Previous index modulo `m` (for `m > 0`). -/
def prevFin {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩

lemma nextFin_prevFin {m : ℕ} (hm : 0 < m) (j : Fin m) : nextFin hm (prevFin hm j) = j := by
  apply Fin.ext
  dsimp [nextFin, prevFin]
  have h1 : ((j.1 + (m - 1)) % m + 1) % m = (j.1 + m) % m := by
    rw [Nat.mod_add_mod]
    congr 1; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

lemma prevFin_nextFin {m : ℕ} (hm : 0 < m) (j : Fin m) : prevFin hm (nextFin hm j) = j := by
  apply Fin.ext
  dsimp [nextFin, prevFin]
  have h1 : ((j.1 + 1) % m + (m - 1)) % m = (j.1 + m) % m := by
    rw [Nat.mod_add_mod]
    congr 1; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- A convex `m`-gon (`m ≥ 3`) defined by outward supports `(n_j, b_j)` and vertices `v_k`
    satisfying the hypotheses of Lemma 5.3 Part 1 for radius `ρ > 0`. -/
structure ConvexPolyInwardHyp (m : ℕ) (ρ : ℝ) where
  hm : 3 ≤ m
  hρ : 0 < ρ
  normals : Fin m → ℂ
  rhs : Fin m → ℝ
  verts : Fin m → ℂ
  normal_ne_zero : ∀ j : Fin m, normals j ≠ 0
  /-- Vertex `v_k` lies on supports `k - 1` and `k`. -/
  vert_on_prev : ∀ k : Fin m, dot (normals (prevFin (by omega) k)) (verts k) =
    rhs (prevFin (by omega) k)
  vert_on_curr : ∀ k : Fin m, dot (normals k) (verts k) = rhs k
  /-- Consecutive outward unit normals are positively oriented (`cross > 0`). -/
  cross_pos : ∀ j : Fin m,
    let u₁ := (‖normals j‖⁻¹) • normals j
    let u₂ := (‖normals (nextFin (by omega) j)‖⁻¹) • normals (nextFin (by omega) j)
    0 < cross u₁ u₂
  /-- Half-angle cotangents satisfy `cot(α/2) ≤ 4/5`. -/
  cot_le : ∀ j : Fin m,
    let u₁ := (‖normals j‖⁻¹) • normals j
    let u₂ := (‖normals (nextFin (by omega) j)‖⁻¹) • normals (nextFin (by omega) j)
    cross u₁ u₂ / (1 + dot u₁ u₂) ≤ 4 / 5
  /-- Nonincident vertex-to-supporting-line distances are `≥ 3 ρ`. -/
  nonincident_dist_ge : ∀ (k j : Fin m),
    k ≠ j → k ≠ nextFin (by omega) j →
    3 * ρ ≤ (rhs j - dot (normals j) (verts k)) / ‖normals j‖

/-- Outward unit normal of edge `j`. -/
noncomputable def ConvexPolyInwardHyp.unitNormal {m : ℕ} {ρ : ℝ}
    (C : ConvexPolyInwardHyp m ρ) (j : Fin m) : ℂ :=
  (‖C.normals j‖⁻¹) • C.normals j

lemma ConvexPolyInwardHyp.norm_unitNormal {m : ℕ} {ρ : ℝ}
    (C : ConvexPolyInwardHyp m ρ) (j : Fin m) :
    ‖C.unitNormal j‖ = 1 := by
  unfold unitNormal
  have hp : 0 < ‖C.normals j‖ := norm_pos_iff.mpr (C.normal_ne_zero j)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hp)]

/-- The vertex disk center `c_k = v_k - (ρ / (1 + u₁ · u₂)) • (u₁ + u₂)` tangent to both
    edges incident to vertex `v_k`. -/
noncomputable def ConvexPolyInwardHyp.vertexDiskCenter {m : ℕ} {ρ : ℝ}
    (C : ConvexPolyInwardHyp m ρ) (k : Fin m) : ℂ :=
  let u₁ := C.unitNormal (prevFin (by have := C.hm; omega) k)
  let u₂ := C.unitNormal k
  C.verts k - (ρ / (1 + dot u₁ u₂)) • (u₁ + u₂)

/-- `1 + u_j · u_{j+1} > 0` for consecutive outward unit normals. -/
lemma ConvexPolyInwardHyp.one_add_dot_pos {m : ℕ} {ρ : ℝ}
    (C : ConvexPolyInwardHyp m ρ) (j : Fin m) :
    0 < 1 + dot (C.unitNormal j) (C.unitNormal (nextFin (by have := C.hm; omega) j)) := by
  set u₁ := C.unitNormal j
  set u₂ := C.unitNormal (nextFin (by have := C.hm; omega) j)
  have hcr : 0 < cross u₁ u₂ := C.cross_pos j
  have hsq := dot_sq_add_cross_sq u₁ u₂
  rw [C.norm_unitNormal j, C.norm_unitNormal (nextFin (by have := C.hm; omega) j)] at hsq
  nlinarith

/-- At each vertex `v_k`, the radius-`ρ` closed disk centered at `c_k` is contained in `C`. -/
lemma ConvexPolyInwardHyp.vertexDisk_subset {m : ℕ} {ρ : ℝ}
    (C : ConvexPolyInwardHyp m ρ) (k : Fin m) :
    Metric.closedBall (C.vertexDiskCenter k) ρ ⊆ polySet C.normals C.rhs := by
  have hm0 : 0 < m := by have := C.hm; omega
  set jp := prevFin hm0 k
  set u₁ := C.unitNormal jp
  set u₂ := C.unitNormal k
  have hnext : nextFin hm0 jp = k := nextFin_prevFin hm0 k
  have hden_pos : 0 < 1 + dot u₁ u₂ := by
    have h := C.one_add_dot_pos jp
    rwa [hnext] at h
  have hcot : cross u₁ u₂ / (1 + dot u₁ u₂) ≤ 4 / 5 := by
    have h := C.cot_le jp
    rwa [hnext] at h
  have hcenter_dist : ‖C.vertexDiskCenter k - C.verts k‖ ≤ 2 * ρ := by
    have heq : C.vertexDiskCenter k - C.verts k = -(ρ / (1 + dot u₁ u₂)) • (u₁ + u₂) := by
      unfold vertexDiskCenter; simp [jp, u₁, u₂, neg_smul, sub_eq_add_neg]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos C.hρ hden_pos)]
    have hnorm_sum_sq : ‖u₁ + u₂‖ ^ 2 = 2 * (1 + dot u₁ u₂) := by
      rw [← dot_self, dot_add_left, dot_add_right, dot_add_right, dot_self, dot_self,
          C.norm_unitNormal jp, C.norm_unitNormal k, dot_comm u₂ u₁]
      ring
    have hsq_id := dot_sq_add_cross_sq u₁ u₂
    rw [C.norm_unitNormal jp, C.norm_unitNormal k] at hsq_id
    -- `(cross / (1 + dot))^2 = (1 - dot) / (1 + dot) ≤ 16/25`, so `2 / (1 + dot) ≤ 41/25 < 4`
    have hcr_le : cross u₁ u₂ ≤ (4 / 5) * (1 + dot u₁ u₂) := (div_le_iff₀ hden_pos).mp hcot
    have hcr_pos : 0 < cross u₁ u₂ := by
      have h := C.cross_pos jp; rwa [hnext] at h
    have hcr_sq : cross u₁ u₂ ^ 2 ≤ (16 / 25) * (1 + dot u₁ u₂) ^ 2 := by nlinarith
    have h1d : 1 - dot u₁ u₂ ≤ (16 / 25) * (1 + dot u₁ u₂) := by nlinarith
    have h2den : 2 ≤ 4 * (1 + dot u₁ u₂) := by linarith
    have hsq_goal : (ρ / (1 + dot u₁ u₂) * ‖u₁ + u₂‖) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have h1 : (ρ / (1 + dot u₁ u₂) * ‖u₁ + u₂‖) ^ 2 =
          ρ ^ 2 * (2 / (1 + dot u₁ u₂)) := by
        rw [mul_pow, div_pow, hnorm_sum_sq]
        field_simp [ne_of_gt hden_pos]
      rw [h1]
      have hdiv : 2 / (1 + dot u₁ u₂) ≤ 4 := (div_le_iff₀ hden_pos).mpr h2den
      nlinarith [sq_nonneg ρ]
    have hnn1 : 0 ≤ ρ / (1 + dot u₁ u₂) * ‖u₁ + u₂‖ :=
      mul_nonneg (div_nonneg (le_of_lt C.hρ) (le_of_lt hden_pos)) (norm_nonneg _)
    have hnn2 : 0 ≤ 2 * ρ := by linarith [C.hρ]
    nlinarith
  -- Check every halfplane `l : Fin m`
  intro z hz l
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hnl_pos : 0 < ‖C.normals l‖ := norm_pos_iff.mpr (C.normal_ne_zero l)
  suffices h : dot (C.unitNormal l) z ≤ C.rhs l / ‖C.normals l‖ by
    unfold unitNormal at h
    rw [dot_smul_left] at h
    have h' : ‖C.normals l‖⁻¹ * dot (C.normals l) z = dot (C.normals l) z / ‖C.normals l‖ := by
      ring
    rw [h'] at h
    exact (div_le_div_iff_of_pos_right hnl_pos).mp h
  by_cases hl1 : l = jp
  · rw [hl1]
    have hdot_v : dot u₁ (C.verts k) = C.rhs jp / ‖C.normals jp‖ := by
      unfold u₁ unitNormal
      rw [dot_smul_left, C.vert_on_prev k]; ring
    have hdot_cv : dot u₁ (C.vertexDiskCenter k - C.verts k) = -ρ := by
      have heq : C.vertexDiskCenter k - C.verts k = -(ρ / (1 + dot u₁ u₂)) • (u₁ + u₂) := by
        unfold vertexDiskCenter; simp [jp, u₁, u₂, neg_smul, sub_eq_add_neg]; ring
      rw [heq, dot_smul_right, dot_add_right, dot_self, C.norm_unitNormal jp]
      field_simp [ne_of_gt hden_pos]
    have hdot_zc : dot u₁ (z - C.vertexDiskCenter k) ≤ ρ := by
      calc dot u₁ (z - C.vertexDiskCenter k)
          ≤ |dot u₁ (z - C.vertexDiskCenter k)| := le_abs_self _
        _ ≤ ‖u₁‖ * ‖z - C.vertexDiskCenter k‖ := abs_dot_le _ _
        _ = ‖z - C.vertexDiskCenter k‖ := by rw [C.norm_unitNormal jp, one_mul]
        _ ≤ ρ := hz
    have hsplit : dot u₁ z = dot u₁ (z - C.vertexDiskCenter k) +
        dot u₁ (C.vertexDiskCenter k - C.verts k) + dot u₁ (C.verts k) := by
      rw [dot_sub_right, dot_sub_right]; ring
    rw [hsplit, hdot_cv, hdot_v]
    linarith
  · by_cases hl2 : l = k
    · rw [hl2]
      have hdot_v : dot u₂ (C.verts k) = C.rhs k / ‖C.normals k‖ := by
        unfold u₂ unitNormal
        rw [dot_smul_left, C.vert_on_curr k]; ring
      have hdot_cv : dot u₂ (C.vertexDiskCenter k - C.verts k) = -ρ := by
        have heq : C.vertexDiskCenter k - C.verts k = -(ρ / (1 + dot u₁ u₂)) • (u₁ + u₂) := by
          unfold vertexDiskCenter; simp [jp, u₁, u₂, neg_smul, sub_eq_add_neg]; ring
        rw [heq, dot_smul_right, dot_add_right, dot_comm u₂ u₁, dot_self, C.norm_unitNormal k]
        field_simp [ne_of_gt hden_pos]; ring
      have hdot_zc : dot u₂ (z - C.vertexDiskCenter k) ≤ ρ := by
        calc dot u₂ (z - C.vertexDiskCenter k)
            ≤ |dot u₂ (z - C.vertexDiskCenter k)| := le_abs_self _
          _ ≤ ‖u₂‖ * ‖z - C.vertexDiskCenter k‖ := abs_dot_le _ _
          _ = ‖z - C.vertexDiskCenter k‖ := by rw [C.norm_unitNormal k, one_mul]
          _ ≤ ρ := hz
      have hsplit : dot u₂ z = dot u₂ (z - C.vertexDiskCenter k) +
          dot u₂ (C.vertexDiskCenter k - C.verts k) + dot u₂ (C.verts k) := by
        rw [dot_sub_right, dot_sub_right]; ring
      rw [hsplit, hdot_cv, hdot_v]
      linarith
    · -- Nonincident support `l`
      have hk1 : k ≠ l := Ne.symm hl2
      have hk2 : k ≠ nextFin hm0 l := by
        intro h
        apply hl1
        have := congrArg (prevFin hm0) h
        rw [prevFin_nextFin hm0 l] at this
        exact this.symm
      have hsep := C.nonincident_dist_ge k l hk1 hk2
      have hdot_zv : dot (C.unitNormal l) (z - C.verts k) ≤ 3 * ρ := by
        have htri : ‖z - C.verts k‖ ≤ ‖z - C.vertexDiskCenter k‖ +
            ‖C.vertexDiskCenter k - C.verts k‖ := by
          simpa using norm_add_le (z - C.vertexDiskCenter k) (C.vertexDiskCenter k - C.verts k)
        calc dot (C.unitNormal l) (z - C.verts k)
            ≤ |dot (C.unitNormal l) (z - C.verts k)| := le_abs_self _
          _ ≤ ‖C.unitNormal l‖ * ‖z - C.verts k‖ := abs_dot_le _ _
          _ = ‖z - C.verts k‖ := by rw [C.norm_unitNormal l, one_mul]
          _ ≤ 3 * ρ := by linarith
      have hsplit : dot (C.unitNormal l) z =
          dot (C.unitNormal l) (z - C.verts k) + dot (C.unitNormal l) (C.verts k) := by
        rw [dot_sub_right]; ring
      rw [hsplit]
      have hsep' : 3 * ρ ≤ C.rhs l / ‖C.normals l‖ - dot (C.unitNormal l) (C.verts k) := by
        unfold unitNormal
        rw [dot_smul_left]
        have : (C.rhs l - dot (C.normals l) (C.verts k)) / ‖C.normals l‖ =
            C.rhs l / ‖C.normals l‖ - ‖C.normals l‖⁻¹ * dot (C.normals l) (C.verts k) := by ring
        linarith
      linarith

/-- Decomposition of `c_k - v_k` in the `(ν, t)` frame of an incident edge. -/
lemma decompose_orth_frame {u : ℂ} (hu : ‖u‖ = 1) (q : ℂ) :
    q = (dot (-u) q) • (-u) + (dot (Complex.I * u) q) • (Complex.I * u) := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    linarith
  apply Complex.ext
  · simp only [add_re, smul_re, neg_re, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub,
               zero_add, smul_eq_mul, dot, neg_im]
    linear_combination -q.re * hsq
  · simp only [add_im, smul_im, neg_im, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub,
               zero_add, smul_eq_mul, dot, neg_re]
    linear_combination -q.im * hsq

/-- **Lemma 5.3 Part 1 (Inward-disk property (10))**:
    For any `ρ > 0` and any convex `m`-gon `C` whose interior angles satisfy `cot(α/2) ≤ 4/5`
    and whose nonincident vertex-to-supporting-line distances are `≥ 3 ρ`, every boundary-edge
    point `x = (1 - λ) • v_j + λ • v_{j+1}` (`λ ∈ [0, 1]`) satisfies
    `Metric.closedBall (x + ρ • ν + τ • t) ρ ⊆ C` for some `|τ| ≤ 4 ρ / 5`,
    where `ν = -u_j` is the inward unit normal and `t = i u_j` is the unit tangent. -/
theorem inward_disk_property {m : ℕ} {ρ : ℝ} (C : ConvexPolyInwardHyp m ρ)
    (j : Fin m) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let hm0 : 0 < m := by have := C.hm; omega
    let x := (1 - lam) • C.verts j + lam • C.verts (nextFin hm0 j)
    let ν := -C.unitNormal j
    let t := Complex.I * C.unitNormal j
    ∃ τ : ℝ, |τ| ≤ 4 * ρ / 5 ∧
      Metric.closedBall (x + ρ • ν + τ • t) ρ ⊆ polySet C.normals C.rhs := by
  have hm0 : 0 < m := by have := C.hm; omega
  dsimp only
  set u := C.unitNormal j
  set ν := -u
  set t := Complex.I * u
  set c₀ := C.vertexDiskCenter j
  set c₁ := C.vertexDiskCenter (nextFin hm0 j)
  set x := (1 - lam) • C.verts j + lam • C.verts (nextFin hm0 j)
  -- Express `c₀ - v_j = ρ • ν + τ₀ • t` with `|τ₀| ≤ 4ρ/5`
  have hc₀ : ∃ τ₀ : ℝ, |τ₀| ≤ 4 * ρ / 5 ∧ c₀ - C.verts j = ρ • ν + τ₀ • t := by
    set jp := prevFin hm0 j
    set u₁ := C.unitNormal jp
    have hnext : nextFin hm0 jp = j := nextFin_prevFin hm0 j
    have hden_pos : 0 < 1 + dot u₁ u := by
      have h := C.one_add_dot_pos jp; rwa [hnext] at h
    have hcot : cross u₁ u / (1 + dot u₁ u) ≤ 4 / 5 := by
      have h := C.cot_le jp; rwa [hnext] at h
    have hcr_pos : 0 < cross u₁ u := by
      have h := C.cross_pos jp; rwa [hnext] at h
    set τ₀ := ρ * (cross u₁ u / (1 + dot u₁ u))
    refine ⟨τ₀, ?_, ?_⟩
    · have hτ0_pos : 0 ≤ τ₀ := by
        dsimp [τ₀]; exact mul_nonneg (le_of_lt C.hρ) (div_nonneg (le_of_lt hcr_pos) (le_of_lt hden_pos))
      rw [abs_of_nonneg hτ0_pos]
      dsimp [τ₀]
      nlinarith [C.hρ]
    · have hdecomp := decompose_orth_frame (C.norm_unitNormal j) (c₀ - C.verts j)
      have heq : c₀ - C.verts j = -(ρ / (1 + dot u₁ u)) • (u₁ + u) := by
        unfold c₀ ConvexPolyInwardHyp.vertexDiskCenter
        simp [jp, u₁, u, neg_smul, sub_eq_add_neg]; ring
      have hd1 : dot (-u) (c₀ - C.verts j) = ρ := by
        rw [heq, dot_neg_left, dot_smul_right, dot_add_right, dot_comm u u₁, dot_self,
            C.norm_unitNormal j]
        field_simp [ne_of_gt hden_pos]; ring
      have hd2 : dot (Complex.I * u) (c₀ - C.verts j) = τ₀ := by
        rw [heq, dot_smul_right, dot_add_right, dot_I_mul_left, dot_I_mul_left,
            cross_antisymm u u₁]
        have hself : cross u u = 0 := by unfold cross; ring
        rw [hself, add_zero]
        dsimp [τ₀]; field_simp [ne_of_gt hden_pos]
      rw [hd1, hd2] at hdecomp
      exact hdecomp
  -- Express `c₁ - v_{j+1} = ρ • ν + τ₁ • t` with `|τ₁| ≤ 4ρ/5`
  have hc₁ : ∃ τ₁ : ℝ, |τ₁| ≤ 4 * ρ / 5 ∧ c₁ - C.verts (nextFin hm0 j) = ρ • ν + τ₁ • t := by
    set jn := nextFin hm0 j
    set u₂ := C.unitNormal jn
    have hprev : prevFin hm0 jn = j := prevFin_nextFin hm0 j
    have hden_pos : 0 < 1 + dot u u₂ := C.one_add_dot_pos j
    have hcot : cross u u₂ / (1 + dot u u₂) ≤ 4 / 5 := C.cot_le j
    have hcr_pos : 0 < cross u u₂ := C.cross_pos j
    set τ₁ := -(ρ * (cross u u₂ / (1 + dot u u₂)))
    refine ⟨τ₁, ?_, ?_⟩
    · have hτ1_nonpos : τ₁ ≤ 0 := by
        dsimp [τ₁]
        have := mul_nonneg (le_of_lt C.hρ) (div_nonneg (le_of_lt hcr_pos) (le_of_lt hden_pos))
        linarith
      rw [abs_of_nonpos hτ1_nonpos]
      dsimp [τ₁]
      nlinarith [C.hρ]
    · have hdecomp := decompose_orth_frame (C.norm_unitNormal j) (c₁ - C.verts jn)
      have heq : c₁ - C.verts jn = -(ρ / (1 + dot u u₂)) • (u + u₂) := by
        unfold c₁ ConvexPolyInwardHyp.vertexDiskCenter
        simp [jn, hprev, u, u₂, neg_smul, sub_eq_add_neg]; ring
      have hd1 : dot (-u) (c₁ - C.verts jn) = ρ := by
        rw [heq, dot_neg_left, dot_smul_right, dot_add_right, dot_self, C.norm_unitNormal j]
        field_simp [ne_of_gt hden_pos]
      have hd2 : dot (Complex.I * u) (c₁ - C.verts jn) = τ₁ := by
        rw [heq, dot_smul_right, dot_add_right, dot_I_mul_left, dot_I_mul_left]
        have hself : cross u u = 0 := by unfold cross; ring
        rw [hself, zero_add]
        dsimp [τ₁]; field_simp [ne_of_gt hden_pos]
      rw [hd1, hd2] at hdecomp
      exact hdecomp
  rcases hc₀ with ⟨τ₀, hτ₀, hq₀⟩
  rcases hc₁ with ⟨τ₁, hτ₁, hq₁⟩
  set τ := (1 - lam) * τ₀ + lam * τ₁
  refine ⟨τ, ?_, ?_⟩
  · -- `|τ| ≤ 4 ρ / 5`
    have h0 := abs_le.mp hτ₀
    have h1 := abs_le.mp hτ₁
    rw [abs_le]
    constructor <;> nlinarith
  · -- `Metric.closedBall (x + ρ • ν + τ • t) ρ ⊆ C` by convexity
    have hcenter : x + ρ • ν + τ • t = (1 - lam) • c₀ + lam • c₁ := by
      have hc0_eq : c₀ = C.verts j + (ρ • ν + τ₀ • t) := eq_add_of_sub_eq' hq₀
      have hc1_eq : c₁ = C.verts (nextFin hm0 j) + (ρ • ν + τ₁ • t) := eq_add_of_sub_eq' hq₁
      rw [hc0_eq, hc1_eq]
      dsimp only [x, τ]
      module
    rw [hcenter]
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    set d := z - ((1 - lam) • c₀ + lam • c₁)
    have hd_norm : ‖d‖ ≤ ρ := hz
    have hz0 : c₀ + d ∈ polySet C.normals C.rhs := by
      apply C.vertexDisk_subset j
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [c₀] using hd_norm
    have hz1 : c₁ + d ∈ polySet C.normals C.rhs := by
      apply C.vertexDisk_subset (nextFin hm0 j)
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [c₁] using hd_norm
    have hz_eq : z = (1 - lam) • (c₀ + d) + lam • (c₁ + d) := by
      dsimp only [d]; module
    rw [hz_eq]
    exact polySet_convex C.normals C.rhs hz0 hz1 hlam0 hlam1

/-- Open-ball version of Lemma 5.3 Part 1 (`Metric.ball ⊆ C`). -/
theorem inward_open_disk_property {m : ℕ} {ρ : ℝ} (C : ConvexPolyInwardHyp m ρ)
    (j : Fin m) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let hm0 : 0 < m := by have := C.hm; omega
    let x := (1 - lam) • C.verts j + lam • C.verts (nextFin hm0 j)
    let ν := -C.unitNormal j
    let t := Complex.I * C.unitNormal j
    ∃ τ : ℝ, |τ| ≤ 4 * ρ / 5 ∧
      Metric.ball (x + ρ • ν + τ • t) ρ ⊆ polySet C.normals C.rhs := by
  rcases inward_disk_property C j hlam0 hlam1 with ⟨τ, hτ, hsub⟩
  exact ⟨τ, hτ, Set.Subset.trans Metric.ball_subset_closedBall hsub⟩

/-- Corollary combining Lemma 5.2 and Lemma 5.3 Part 1: every scaled tuned V-port cap
    satisfies `ConvexPolyInwardHyp 7 ρ` (and hence the inward-disk property (10))
    for any `0 < ρ` with `3 * ρ ≤ 0.08` (in particular for `ρ = 10⁻⁴`). -/
noncomputable def tunedCap_convexPolyInwardHyp (P : Prototype7) {a g : GaussianRat}
    (hp : AdmissibleParams a g) {ρ : ℝ} (hρ : 0 < ρ) (h3ρ : 3 * ρ ≤ 8 / 100) :
    ConvexPolyInwardHyp 7 ρ where
  hm := by omega
  hρ := hρ
  normals := unitFrameNormal P a g
  rhs := fun j => (tunedRhs P j : ℝ) / 10
  verts := unitFrameVert P a g
  normal_ne_zero := unitFrameNormal_ne_zero P hp
  vert_on_prev := by
    intro k
    have hprev : prevFin (by omega) k = prev7 k := rfl
    rw [hprev]
    have hv : unitFrameVert P a g k = (1 / 10 : ℝ) • unitFrameVertUnscaled P a g k := by
      unfold unitFrameVert unitFrameVertUnscaled tunedVert
      have h1 : (⟨(tunedVertUnscaled P a g k).re / 10, (tunedVertUnscaled P a g k).im / 10⟩ :
          GaussianRat).toComplex = (1 / 10 : ℝ) • (tunedVertUnscaled P a g k).toComplex := by
        apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
      rw [h1, mul_smul_comm]
    rw [hv, dot_smul_right, dot_unitFrameVertUnscaled_prev P hp k]
    ring
  vert_on_curr := by
    intro k
    have hv : unitFrameVert P a g k = (1 / 10 : ℝ) • unitFrameVertUnscaled P a g k := by
      unfold unitFrameVert unitFrameVertUnscaled tunedVert
      have h1 : (⟨(tunedVertUnscaled P a g k).re / 10, (tunedVertUnscaled P a g k).im / 10⟩ :
          GaussianRat).toComplex = (1 / 10 : ℝ) • (tunedVertUnscaled P a g k).toComplex := by
        apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
      rw [h1, mul_smul_comm]
    rw [hv, dot_smul_right, dot_unitFrameVertUnscaled_curr P hp k]
    ring
  cross_pos := by
    intro j
    have hnext : nextFin (by omega) j = next7 j := rfl
    rw [hnext]
    have hs := tuned_sine_gt P hp j
    unfold tunedUnitNormal at hs
    linarith
  cot_le := by
    intro j
    have hnext : nextFin (by omega) j = next7 j := rfl
    rw [hnext]
    have hcot := tuned_cot_lt P hp j
    unfold tunedUnitNormal at hcot
    exact le_of_lt hcot
  nonincident_dist_ge := by
    intro k j h1 h2
    have hnext : nextFin (by omega) j = next7 j := rfl
    rw [hnext] at h2
    have hd := tuned_nonincident_dist_gt P hp k j h1 h2
    linarith

end ConnLean.VPort

