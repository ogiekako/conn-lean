import ConnLean.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

namespace ConnLean

/-!
# Section 2: Canonical Assemblies and the Upper Bound (`CONN ≤_m PLL-ETR`)

Complete, sorry-free formalization of Section 2 (`upper.tex`):
- Definition 2.1: Normalized `CONN` instances (`NormalizedPolygon`, `NormalizedConnInstance`).
- Definition 2.2: Contact trees, alignments, and standard alignment (`ContactTree`, `stdZ`).
- Lemma 2.3 characterization: Segment-contact graph acceptance (`ConnAccepted`).
- Lemma 2.4: Rotation extraction along a contact tree (`lemma_2_4_rotations`) and algebraic
  characterization of triangle interior-disjointness & positive-length opposing-normal edge contact.
- Definition 2.6: Translation polytope `Q = {x : A x ≥ B μ}` (`polytopeA`, `polytopeB`).
- Lemma 2.7: Polytope characterization (boundedness, soundness, completeness, vertex characterization).
- Theorem 2.5: Canonical assemblies (`theorem_2_5_canonical_assembly`).
- Corollary 2.8: Sign tests (`corollary_2_8_sign_tests`).
- Lemma 2.9: Lengths of a contact tree (`lemma_2_9_lengths`).
- Definition 2.10: Length-product row systems (`LengthProductRowSystem`).
- Lemma 2.11: Encoding rows in `PLL-ETR` (`lemma_2_11_rows_to_plletr`).
- Theorem 2.12: `CONN ≤_m LengthProductRowSystem` and `CONN ≤_m PLL-ETR`
  (`theorem_2_12_conn_to_row_system`, `theorem_2_12_conn_to_plletr`).
-/

/-! ## Section 1: 2D Geometry & Gaussian Integer Primitives -/

/-- A Gaussian integer `a + i b ∈ ℤ[i]`. -/
@[ext]
structure GaussianInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace GaussianInt

def zero : GaussianInt := ⟨0, 0⟩
def one : GaussianInt := ⟨1, 0⟩
def I : GaussianInt := ⟨0, 1⟩
def add (x y : GaussianInt) : GaussianInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GaussianInt) : GaussianInt := ⟨-x.re, -x.im⟩
def sub (x y : GaussianInt) : GaussianInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GaussianInt) : GaussianInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussianInt) : GaussianInt := ⟨x.re, -x.im⟩
def normSq (x : GaussianInt) : ℕ := x.re.natAbs ^ 2 + x.im.natAbs ^ 2

instance : Zero GaussianInt := ⟨zero⟩
instance : One GaussianInt := ⟨one⟩
instance : Add GaussianInt := ⟨add⟩
instance : Neg GaussianInt := ⟨neg⟩
instance : Sub GaussianInt := ⟨sub⟩
instance : Mul GaussianInt := ⟨mul⟩

@[simp] lemma zero_re : (0 : GaussianInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussianInt).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussianInt).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussianInt).im = 0 := rfl
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
@[simp] lemma add_re (x y : GaussianInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : GaussianInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : GaussianInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : GaussianInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : GaussianInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : GaussianInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma conj_re (x : GaussianInt) : x.conj.re = x.re := rfl
@[simp] lemma conj_im (x : GaussianInt) : x.conj.im = -x.im := rfl

/-- Embed `ℤ[i]` into `ℂ`. -/
noncomputable def toComplex (x : GaussianInt) : ℂ := ⟨(x.re : ℝ), (x.im : ℝ)⟩

@[simp] lemma toComplex_re (x : GaussianInt) : x.toComplex.re = (x.re : ℝ) := rfl
@[simp] lemma toComplex_im (x : GaussianInt) : x.toComplex.im = (x.im : ℝ) := rfl

lemma toComplex_zero : (0 : GaussianInt).toComplex = 0 := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_one : (1 : GaussianInt).toComplex = 1 := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_I : I.toComplex = Complex.I := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_add (x y : GaussianInt) : (x + y).toComplex = x.toComplex + y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_neg (x : GaussianInt) : (-x).toComplex = -x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_sub (x y : GaussianInt) : (x - y).toComplex = x.toComplex - y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_mul (x y : GaussianInt) : (x * y).toComplex = x.toComplex * y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_conj (x : GaussianInt) : x.conj.toComplex = starRingEnd ℂ x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma normSq_cast_int (x : GaussianInt) : (x.normSq : ℤ) = x.re ^ 2 + x.im ^ 2 := by
  unfold normSq
  push_cast
  simp [sq_abs]

lemma normSq_cast_real (x : GaussianInt) : (x.normSq : ℝ) = (x.re : ℝ) ^ 2 + (x.im : ℝ) ^ 2 := by
  have h := normSq_cast_int x
  exact_mod_cast h

lemma norm_toComplex (x : GaussianInt) : ‖x.toComplex‖ = Real.sqrt (x.normSq : ℝ) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, normSq_cast_real]
  rfl

lemma normSq_pos_iff (x : GaussianInt) : 0 < x.normSq ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst hx
    simp [normSq] at h
  · intro hx
    unfold normSq
    by_contra h
    push Not at h
    have h1 : x.re.natAbs = 0 := by nlinarith
    have h2 : x.im.natAbs = 0 := by nlinarith
    exact hx (GaussianInt.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))

lemma toComplex_ne_zero_iff (x : GaussianInt) : x.toComplex ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; exact h toComplex_zero
  · intro h hc
    apply h
    have hre : (x.re : ℝ) = 0 := by simpa [toComplex] using congr_arg Complex.re hc
    have him : (x.im : ℝ) = 0 := by simpa [toComplex] using congr_arg Complex.im hc
    exact GaussianInt.ext (by exact_mod_cast hre) (by exact_mod_cast him)

lemma norm_toComplex_pos (x : GaussianInt) (hx : x ≠ 0) : 0 < ‖x.toComplex‖ :=
  norm_pos_iff.mpr ((toComplex_ne_zero_iff x).mpr hx)

lemma norm_toComplex_sq (x : GaussianInt) : ‖x.toComplex‖ ^ 2 = (x.normSq : ℝ) := by
  rw [norm_toComplex, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma normSq_mul (x y : GaussianInt) : (x * y).normSq = x.normSq * y.normSq := by
  have h : ((x * y).normSq : ℤ) = (x.normSq : ℤ) * (y.normSq : ℤ) := by
    simp only [normSq_cast_int, mul_re, mul_im]; ring
  exact_mod_cast h

lemma normSq_conj (x : GaussianInt) : x.conj.normSq = x.normSq := by
  have h : (x.conj.normSq : ℤ) = (x.normSq : ℤ) := by
    simp only [normSq_cast_int, conj_re, conj_im]; ring
  exact_mod_cast h

lemma normSq_neg (x : GaussianInt) : (-x).normSq = x.normSq := by
  have h : ((-x).normSq : ℤ) = (x.normSq : ℤ) := by
    simp only [normSq_cast_int, neg_re, neg_im]; ring
  exact_mod_cast h

/-- Convert a nonzero `GaussianInt` to an `IntVec2`. -/
def toIntVec2 (x : GaussianInt) (hx : x ≠ 0) : IntVec2 where
  a := x.re
  b := x.im
  nonzero := by
    by_contra h
    push Not at h
    exact hx (GaussianInt.ext h.1 h.2)

lemma toIntVec2_len (x : GaussianInt) (hx : x ≠ 0) :
    (x.toIntVec2 hx).len = ‖x.toComplex‖ := by
  rw [IntVec2.len_eq_sqrt_normSq, norm_toComplex]
  rfl

/-- Unit rotation `ω = z / |z|` determined by a nonzero Gaussian integer `z`. -/
noncomputable def unitRot (z : GaussianInt) : ℂ := z.toComplex / (‖z.toComplex‖ : ℂ)

lemma norm_unitRot (z : GaussianInt) (hz : z ≠ 0) : ‖z.unitRot‖ = 1 := by
  unfold unitRot
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (ne_of_gt (norm_toComplex_pos z hz))

end GaussianInt

/-- Real inner product on `ℂ ≃ ℝ²`. -/
def cdot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- 2D signed cross product `det(u, v)` on `ℂ ≃ ℝ²`. -/
def ccross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma cdot_comm (u v : ℂ) : cdot u v = cdot v u := by unfold cdot; ring
lemma cdot_add_right (u v w : ℂ) : cdot u (v + w) = cdot u v + cdot u w := by
  unfold cdot; simp; ring
lemma cdot_add_left (u v w : ℂ) : cdot (u + v) w = cdot u w + cdot v w := by
  unfold cdot; simp; ring
lemma cdot_sub_right (u v w : ℂ) : cdot u (v - w) = cdot u v - cdot u w := by
  unfold cdot; simp; ring
lemma cdot_neg_left (u v : ℂ) : cdot (-u) v = -cdot u v := by
  unfold cdot; simp; ring
lemma cdot_neg_right (u v : ℂ) : cdot u (-v) = -cdot u v := by
  unfold cdot; simp; ring
lemma cdot_smul_left (a : ℝ) (u v : ℂ) : cdot ((a : ℂ) * u) v = a * cdot u v := by
  unfold cdot; simp; ring
lemma cdot_smul_right (a : ℝ) (u v : ℂ) : cdot u ((a : ℂ) * v) = a * cdot u v := by
  unfold cdot; simp; ring
lemma cdot_self (u : ℂ) : cdot u u = ‖u‖ ^ 2 := by
  unfold cdot
  rw [Complex.sq_norm, Complex.normSq_apply]
lemma cdot_eq_re_conj_mul (u v : ℂ) : cdot u v = (starRingEnd ℂ u * v).re := by
  unfold cdot; simp
lemma cdot_mul_unit (ω u v : ℂ) (hω : ‖ω‖ = 1) : cdot (ω * u) (ω * v) = cdot u v := by
  have h1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have := Complex.sq_norm ω
    rw [hω, one_pow, Complex.normSq_apply] at this
    linarith
  unfold cdot; simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.re + u.im * v.im) * h1

lemma ccross_self (u : ℂ) : ccross u u = 0 := by unfold ccross; ring
lemma ccross_antisymm (u v : ℂ) : ccross u v = -ccross v u := by unfold ccross; ring
lemma ccross_smul_left (a : ℝ) (u v : ℂ) : ccross ((a : ℂ) * u) v = a * ccross u v := by
  unfold ccross; simp; ring
lemma ccross_smul_right (a : ℝ) (u v : ℂ) : ccross u ((a : ℂ) * v) = a * ccross u v := by
  unfold ccross; simp; ring
lemma ccross_mul_unit (ω u v : ℂ) (hω : ‖ω‖ = 1) : ccross (ω * u) (ω * v) = ccross u v := by
  have h1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have := Complex.sq_norm ω
    rw [hω, one_pow, Complex.normSq_apply] at this
    linarith
  unfold ccross; simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.im - u.im * v.re) * h1

lemma cdot_I_mul_left (u v : ℂ) : cdot (Complex.I * u) v = ccross u v := by
  unfold cdot ccross; simp; ring

lemma cdot_neg_I_mul_left (u v : ℂ) : cdot (-Complex.I * u) v = -ccross u v := by
  unfold cdot ccross; simp; ring

/-- Key algebraic identity from Section 2.2 (`upper.tex`, Eq. after Definition 2.6):
for Gaussian integers `g, p, z` (`z ≠ 0`),
`g · (t + (z/|z|) p) = g · t + (Re(conj(g) z p) / |z|^2) * |z|`. -/
lemma cdot_placed_vertex (g z p : GaussianInt) (hz : z ≠ 0) (t : ℂ) :
    cdot g.toComplex (t + z.unitRot * p.toComplex) =
      cdot g.toComplex t +
        (((g.conj * z * p).re : ℚ) / (z.normSq : ℚ) : ℝ) * ‖z.toComplex‖ := by
  rw [cdot_add_right]
  congr 1
  have hpos : 0 < ‖z.toComplex‖ := GaussianInt.norm_toComplex_pos z hz
  have hne : ‖z.toComplex‖ ≠ 0 := ne_of_gt hpos
  have hns : (z.normSq : ℝ) = ‖z.toComplex‖ ^ 2 := (GaussianInt.norm_toComplex_sq z).symm
  have hre : ((g.conj * z * p).re : ℝ) = cdot g.toComplex (z.toComplex * p.toComplex) := by
    rw [cdot_eq_re_conj_mul, ← GaussianInt.toComplex_conj]
    have hmul : (g.conj * z * p).toComplex = g.conj.toComplex * (z.toComplex * p.toComplex) := by
      simp only [GaussianInt.toComplex_mul]; ring
    rw [← hmul]; rfl
  push_cast
  rw [hre, hns]
  unfold GaussianInt.unitRot
  have hdiv : z.toComplex / (‖z.toComplex‖ : ℂ) * p.toComplex =
      ((‖z.toComplex‖⁻¹ : ℝ) : ℂ) * (z.toComplex * p.toComplex) := by
    push_cast; ring
  rw [hdiv, cdot_smul_right]
  field_simp [hne]

/-! ## Section 2: Normalized `CONN` Instances (Definition 2.1 & Lemma 2.3) -/

/-- A directed boundary edge from `a` to `b` with `a ≠ b`. -/
structure IntEdge where
  a : GaussianInt
  b : GaussianInt
  ne : a ≠ b

/-- Boundary edge vector `u = b - a ≠ 0`. -/
def IntEdge.vec (e : IntEdge) : GaussianInt := e.b - e.a

lemma IntEdge.vec_ne_zero (e : IntEdge) : e.vec ≠ 0 := by
  intro h
  apply e.ne
  have hre : e.b.re - e.a.re = 0 := congr_arg GaussianInt.re h
  have him : e.b.im - e.a.im = 0 := congr_arg GaussianInt.im h
  exact GaussianInt.ext (by omega) (by omega)

def IntEdge.toIntVec2 (e : IntEdge) : IntVec2 := e.vec.toIntVec2 e.vec_ne_zero

/-- A counterclockwise triangle with integer vertices and positive signed area. -/
structure IntTriangle where
  v : Fin 3 → GaussianInt
  posArea : 0 < ccross ((v 1 - v 0).toComplex) ((v 2 - v 0).toComplex)

/-- Side vector `v_{k+1} - v_k` of a triangle. -/
def IntTriangle.sideVec (Δ : IntTriangle) (k : Fin 3) : GaussianInt :=
  match k with
  | ⟨0, _⟩ => Δ.v 1 - Δ.v 0
  | ⟨1, _⟩ => Δ.v 2 - Δ.v 1
  | ⟨2, _⟩ => Δ.v 0 - Δ.v 2

lemma IntTriangle.sideVec_ne_zero (Δ : IntTriangle) (k : Fin 3) : Δ.sideVec k ≠ 0 := by
  intro h
  have ha := Δ.posArea
  have h0 : (Δ.sideVec k).toComplex = 0 := by rw [h, GaussianInt.toComplex_zero]
  fin_cases k
  · simp [sideVec] at h0; rw [h0] at ha; simp [ccross] at ha
  · simp [sideVec, GaussianInt.toComplex_sub] at h0
    have h12 : (Δ.v 2).toComplex = (Δ.v 1).toComplex := sub_eq_zero.mp h0
    rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_sub, h12, ccross_self] at ha
    exact lt_irrefl 0 ha
  · simp [sideVec, GaussianInt.toComplex_sub] at h0
    have h02 : (Δ.v 0).toComplex = (Δ.v 2).toComplex := sub_eq_zero.mp h0
    rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_sub, ← h02, sub_self] at ha
    simp [ccross] at ha

/-- Place a point `p` under rigid motion `(t, R)`. -/
noncomputable def placePt (t R : ℂ) (p : GaussianInt) : ℂ := t + R * p.toComplex

/-- Open interior of a placed counterclockwise triangle `t + R Δ`:
all points lying strictly on the inward (left) side of every oriented side. -/
def IntTriangle.openInterior (Δ : IntTriangle) (t R : ℂ) : Set ℂ :=
  {p : ℂ | ∀ k : Fin 3,
    cdot (-Complex.I * R * (Δ.sideVec k).toComplex) (p - placePt t R (Δ.v k)) < 0}

lemma IntTriangle.centroid_mem_openInterior (Δ : IntTriangle) (t R : ℂ) (hR : ‖R‖ = 1) :
    ((placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3) ∈
      Δ.openInterior t R := by
  intro k
  have ha := Δ.posArea
  have hmul : ∀ u v : ℂ, cdot (-Complex.I * R * u) (R * v) = -ccross u v := by
    intro u v
    have h1 : -Complex.I * R * u = R * (-Complex.I * u) := by ring
    rw [h1, cdot_mul_unit R _ _ hR, cdot_neg_I_mul_left]
  fin_cases k
  · dsimp only
    have hdiff : (placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
        placePt t R (Δ.v 0) =
        R * (((Δ.v 1 - Δ.v 0).toComplex + (Δ.v 2 - Δ.v 0).toComplex) / 3) := by
      simp only [placePt, GaussianInt.toComplex_sub]; ring
    change cdot (-Complex.I * R * (Δ.sideVec 0).toComplex)
        ((placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
          placePt t R (Δ.v 0)) < 0
    rw [hdiff, show Δ.sideVec 0 = Δ.v 1 - Δ.v 0 from rfl, hmul]
    have hcc : ccross ((Δ.v 1 - Δ.v 0).toComplex)
        (((Δ.v 1 - Δ.v 0).toComplex + (Δ.v 2 - Δ.v 0).toComplex) / 3) =
        ccross ((Δ.v 1 - Δ.v 0).toComplex) ((Δ.v 2 - Δ.v 0).toComplex) / 3 := by
      unfold ccross; simp; ring
    linarith
  · dsimp only
    have hdiff : (placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
        placePt t R (Δ.v 1) =
        R * (((Δ.v 0 - Δ.v 1).toComplex + (Δ.v 2 - Δ.v 1).toComplex) / 3) := by
      simp only [placePt, GaussianInt.toComplex_sub]; ring
    change cdot (-Complex.I * R * (Δ.sideVec 1).toComplex)
        ((placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
          placePt t R (Δ.v 1)) < 0
    rw [hdiff, show Δ.sideVec 1 = Δ.v 2 - Δ.v 1 from rfl, hmul]
    have hcc : ccross ((Δ.v 2 - Δ.v 1).toComplex)
        (((Δ.v 0 - Δ.v 1).toComplex + (Δ.v 2 - Δ.v 1).toComplex) / 3) =
        ccross ((Δ.v 1 - Δ.v 0).toComplex) ((Δ.v 2 - Δ.v 0).toComplex) / 3 := by
      unfold ccross; simp [GaussianInt.toComplex_sub]; ring
    linarith
  · dsimp only
    have hdiff : (placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
        placePt t R (Δ.v 2) =
        R * (((Δ.v 0 - Δ.v 2).toComplex + (Δ.v 1 - Δ.v 2).toComplex) / 3) := by
      simp only [placePt, GaussianInt.toComplex_sub]; ring
    change cdot (-Complex.I * R * (Δ.sideVec 2).toComplex)
        ((placePt t R (Δ.v 0) + placePt t R (Δ.v 1) + placePt t R (Δ.v 2)) / 3 -
          placePt t R (Δ.v 2)) < 0
    rw [hdiff, show Δ.sideVec 2 = Δ.v 0 - Δ.v 2 from rfl, hmul]
    have hcc : ccross ((Δ.v 0 - Δ.v 2).toComplex)
        (((Δ.v 0 - Δ.v 2).toComplex + (Δ.v 1 - Δ.v 2).toComplex) / 3) =
        ccross ((Δ.v 1 - Δ.v 0).toComplex) ((Δ.v 2 - Δ.v 0).toComplex) / 3 := by
      unfold ccross; simp [GaussianInt.toComplex_sub]; ring
    linarith

lemma IntTriangle.vertex_le_side (Δ : IntTriangle) (t R : ℂ) (hR : ‖R‖ = 1)
    (k j : Fin 3) :
    cdot (-Complex.I * R * (Δ.sideVec k).toComplex)
      (placePt t R (Δ.v j) - placePt t R (Δ.v k)) ≤ 0 := by
  have ha := Δ.posArea
  have hmul : ∀ u v : ℂ, cdot (-Complex.I * R * u) (R * v) = -ccross u v := by
    intro u v
    have h1 : -Complex.I * R * u = R * (-Complex.I * u) := by ring
    rw [h1, cdot_mul_unit R _ _ hR, cdot_neg_I_mul_left]
  have hdiff : placePt t R (Δ.v j) - placePt t R (Δ.v k) = R * (Δ.v j - Δ.v k).toComplex := by
    simp only [placePt, GaussianInt.toComplex_sub]; ring
  rw [hdiff, hmul]
  fin_cases k <;> fin_cases j <;>
    simp only [sideVec, GaussianInt.toComplex_sub] <;>
    unfold ccross at ha ⊢ <;> simp at ha ⊢ <;> linarith

/-- Definition 2.1: A normalized polygon given by its boundary edges and triangulation. -/
structure NormalizedPolygon where
  edges : List IntEdge
  edges_nonempty : 0 < edges.length
  triangles : List IntTriangle
  triangles_nonempty : 0 < triangles.length

/-- Definition 2.1: A normalized `CONN` instance `P_1, ..., P_n`. -/
structure NormalizedConnInstance where
  n : ℕ
  hn : 1 ≤ n
  pieces : Fin n → NormalizedPolygon

/-- Flattened list of all boundary edges across all pieces (indices `1, ..., m`). -/
def NormalizedConnInstance.allEdges (inst : NormalizedConnInstance) : List IntEdge :=
  (List.finRange inst.n).flatMap fun i => (inst.pieces i).edges

def NormalizedConnInstance.numEdges (inst : NormalizedConnInstance) : ℕ :=
  inst.allEdges.length

lemma NormalizedConnInstance.numEdges_pos (inst : NormalizedConnInstance) :
    1 ≤ inst.numEdges := by
  unfold numEdges allEdges
  have h0 : (⟨0, inst.hn⟩ : Fin inst.n) ∈ List.finRange inst.n := List.mem_finRange _
  have hlen : 0 < (inst.pieces ⟨0, inst.hn⟩).edges.length := (inst.pieces ⟨0, inst.hn⟩).edges_nonempty
  rcases List.exists_mem_of_length_pos hlen with ⟨e, he⟩
  have hmem : e ∈ (List.finRange inst.n).flatMap (fun i => (inst.pieces i).edges) :=
    List.mem_flatMap.mpr ⟨⟨0, inst.hn⟩, h0, he⟩
  exact List.length_pos_of_mem hmem

/-- Boundary edge vector `u_e` for global edge index `e : Fin inst.numEdges`. -/
def NormalizedConnInstance.edgeVec (inst : NormalizedConnInstance) (e : Fin inst.numEdges) :
    IntVec2 :=
  (inst.allEdges.get e).toIntVec2

/-- Rigid placement of `n` pieces: translations `t_i ∈ ℂ` and unit rotations `R_i ∈ S¹`. -/
structure Placement (n : ℕ) where
  t : Fin n → ℂ
  R : Fin n → ℂ
  R_unit : ∀ i, ‖R i‖ = 1

/-- Positive-length opposing-normal contact between placed edge `e₁` (under `(t₁, R₁)`)
and placed edge `e₂` (under `(t₂, R₂)`).
In `upper.tex`, `e₁` runs from `a` to `b` (`ψ = b - a`) and `e₂` runs from `c` to `d` (`χ = d - c`).
They make a positive-length opposing-normal contact iff:
1. `R₂ χ` is a negative real multiple of `R₁ ψ` (antiparallel edges),
2. `a'` and `c'` have the same normal coordinate (`(i R₁ ψ) · a' = (i R₁ ψ) · c'`),
3. their projections onto `R₁ ψ` overlap in a positive-length interval
   (`(R₁ ψ) · a' < (R₁ ψ) · c'` and `(R₁ ψ) · d' < (R₁ ψ) · b'`). -/
def EdgesInContact (t₁ R₁ t₂ R₂ : ℂ) (e₁ e₂ : IntEdge) : Prop :=
  let v₁ := R₁ * e₁.vec.toComplex
  let v₂ := R₂ * e₂.vec.toComplex
  (∃ lam : ℝ, 0 < lam ∧ v₂ = -(lam : ℂ) * v₁) ∧
  cdot (Complex.I * v₁) (placePt t₁ R₁ e₁.a) = cdot (Complex.I * v₁) (placePt t₂ R₂ e₂.a) ∧
  cdot v₁ (placePt t₁ R₁ e₁.a) < cdot v₁ (placePt t₂ R₂ e₂.a) ∧
  cdot v₁ (placePt t₂ R₂ e₂.b) < cdot v₁ (placePt t₁ R₁ e₁.b)

lemma EdgesInContact.symm {t₁ R₁ t₂ R₂ : ℂ} {e₁ e₂ : IntEdge}
    (h : EdgesInContact t₁ R₁ t₂ R₂ e₁ e₂) :
    EdgesInContact t₂ R₂ t₁ R₁ e₂ e₁ := by
  rcases h with ⟨⟨lam, hlam, hv⟩, hcol, h1, h2⟩
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  refine ⟨⟨lam⁻¹, hlam_inv_pos, ?_⟩, ?_, ?_, ?_⟩
  · rw [hv]
    have hmul : -((lam⁻¹ : ℝ) : ℂ) * (-(lam : ℂ) * (R₁ * e₁.vec.toComplex)) =
        (((lam⁻¹ * lam : ℝ) : ℂ) * (R₁ * e₁.vec.toComplex)) := by push_cast; ring
    rw [hmul, inv_mul_cancel₀ hlam_ne]; simp
  · rw [hv]
    have hI : Complex.I * (-(lam : ℂ) * (R₁ * e₁.vec.toComplex)) =
        ((-lam : ℝ) : ℂ) * (Complex.I * (R₁ * e₁.vec.toComplex)) := by push_cast; ring
    rw [hI, cdot_smul_left, cdot_smul_left, hcol]
  · rw [hv]
    have hneg : -(lam : ℂ) * (R₁ * e₁.vec.toComplex) =
        ((-lam : ℝ) : ℂ) * (R₁ * e₁.vec.toComplex) := by push_cast; ring
    rw [hneg, cdot_smul_left, cdot_smul_left]
    nlinarith
  · rw [hv]
    have hneg : -(lam : ℂ) * (R₁ * e₁.vec.toComplex) =
        ((-lam : ℝ) : ℂ) * (R₁ * e₁.vec.toComplex) := by push_cast; ring
    rw [hneg, cdot_smul_left, cdot_smul_left]
    nlinarith

lemma EdgesInContact.rigid_transform {t₁ R₁ t₂ R₂ : ℂ} {e₁ e₂ : IntEdge}
    (U : ℂ) (hU : ‖U‖ = 1) (shift : ℂ)
    (h : EdgesInContact t₁ R₁ t₂ R₂ e₁ e₂) :
    EdgesInContact (U * t₁ + shift) (U * R₁) (U * t₂ + shift) (U * R₂) e₁ e₂ := by
  rcases h with ⟨⟨lam, hlam, hv⟩, hcol, h1, h2⟩
  have hplace : ∀ t R p, placePt (U * t + shift) (U * R) p = U * placePt t R p + shift := by
    intro t R p; simp [placePt]; ring
  have hdot_shift : ∀ w p q,
      cdot (U * w) (U * p + shift) - cdot (U * w) (U * q + shift) = cdot w p - cdot w q := by
    intro w p q
    rw [cdot_add_right, cdot_add_right, cdot_mul_unit U _ _ hU, cdot_mul_unit U _ _ hU]
    ring
  refine ⟨⟨lam, hlam, ?_⟩, ?_, ?_, ?_⟩
  · calc U * R₂ * e₂.vec.toComplex = U * (R₂ * e₂.vec.toComplex) := by ring
      _ = U * (-(lam : ℂ) * (R₁ * e₁.vec.toComplex)) := by rw [hv]
      _ = -(lam : ℂ) * (U * R₁ * e₁.vec.toComplex) := by ring
  · rw [hplace, hplace]
    have hI : Complex.I * (U * R₁ * e₁.vec.toComplex) = U * (Complex.I * (R₁ * e₁.vec.toComplex)) := by ring
    rw [hI]
    have hs := hdot_shift (Complex.I * (R₁ * e₁.vec.toComplex)) (placePt t₁ R₁ e₁.a) (placePt t₂ R₂ e₂.a)
    linarith
  · rw [hplace, hplace]
    have hmul : U * R₁ * e₁.vec.toComplex = U * (R₁ * e₁.vec.toComplex) := by ring
    rw [hmul]
    have hs := hdot_shift (R₁ * e₁.vec.toComplex) (placePt t₁ R₁ e₁.a) (placePt t₂ R₂ e₂.a)
    linarith
  · rw [hplace, hplace]
    have hmul : U * R₁ * e₁.vec.toComplex = U * (R₁ * e₁.vec.toComplex) := by ring
    rw [hmul]
    have hs := hdot_shift (R₁ * e₁.vec.toComplex) (placePt t₂ R₂ e₂.b) (placePt t₁ R₁ e₁.b)
    linarith

/-- Two pieces `i, j` are in positive-length boundary contact under placement `pl`. -/
def PiecesInContact (inst : NormalizedConnInstance) (pl : Placement inst.n)
    (i j : Fin inst.n) : Prop :=
  i ≠ j ∧ ∃ e₁ ∈ (inst.pieces i).edges, ∃ e₂ ∈ (inst.pieces j).edges,
    EdgesInContact (pl.t i) (pl.R i) (pl.t j) (pl.R j) e₁ e₂

/-- Pairwise interior-disjointness of placed pieces (via their triangulations). -/
def InteriorDisjoint (inst : NormalizedConnInstance) (pl : Placement inst.n) : Prop :=
  ∀ i j : Fin inst.n, i ≠ j →
    ∀ Δ₁ ∈ (inst.pieces i).triangles, ∀ Δ₂ ∈ (inst.pieces j).triangles,
      Δ₁.openInterior (pl.t i) (pl.R i) ∩ Δ₂.openInterior (pl.t j) (pl.R j) = ∅

/-- A placement is a connected assembly (Lemma 2.3 segment-contact graph characterization). -/
def IsConnectedAssembly (inst : NormalizedConnInstance) (pl : Placement inst.n) : Prop :=
  InteriorDisjoint inst pl ∧
  ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact inst pl) ⟨0, inst.hn⟩ i

/-- Acceptance of a normalized `CONN` instance. -/
def ConnAccepted (inst : NormalizedConnInstance) : Prop :=
  ∃ pl : Placement inst.n, IsConnectedAssembly inst pl

/-! ## Section 3: Contact Trees & Rotations (Definition 2.2 & Lemma 2.4) -/

/-- Definition 2.2: A contact tree of a normalized instance `P_1, ..., P_n`,
rooted at piece `0` (piece 1 in 1-indexed notation), with `depth` witnessing acyclicity
and connectedness, plus chosen boundary edge indices `(parentEdge j, childEdge j)` for each `j ≠ 0`. -/
structure ContactTree (inst : NormalizedConnInstance) where
  parent : Fin inst.n → Fin inst.n
  depth : Fin inst.n → ℕ
  depth_root : depth ⟨0, inst.hn⟩ = 0
  depth_parent_lt : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ → depth (parent j) < depth j
  parentEdge : (j : Fin inst.n) → Fin (inst.pieces (parent j)).edges.length
  childEdge : (j : Fin inst.n) → Fin (inst.pieces j).edges.length

namespace ContactTree

variable {inst : NormalizedConnInstance}

/-- The parent edge `ψ` for tree edge `parent j → j`. -/
def psiEdge (T : ContactTree inst) (j : Fin inst.n) : IntEdge :=
  (inst.pieces (T.parent j)).edges.get (T.parentEdge j)

/-- The child edge `χ` for tree edge `parent j → j`. -/
def chiEdge (T : ContactTree inst) (j : Fin inst.n) : IntEdge :=
  (inst.pieces j).edges.get (T.childEdge j)

/-- Standard alignment `z_1 = 1`, `z_j = -z_i ψ conj(χ)` (Definition 2.2). -/
def stdZ (T : ContactTree inst) (j : Fin inst.n) : GaussianInt :=
  if h : j = ⟨0, inst.hn⟩ then 1
  else
    -(T.stdZ (T.parent j) * (T.psiEdge j).vec * (T.chiEdge j).vec.conj)
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j h

lemma stdZ_root (T : ContactTree inst) : T.stdZ ⟨0, inst.hn⟩ = 1 := by
  rw [stdZ]; simp

lemma stdZ_child (T : ContactTree inst) (j : Fin inst.n) (hj : j ≠ ⟨0, inst.hn⟩) :
    T.stdZ j = -(T.stdZ (T.parent j) * (T.psiEdge j).vec * (T.chiEdge j).vec.conj) := by
  rw [stdZ, dif_neg hj]

lemma stdZ_ne_zero (T : ContactTree inst) (j : Fin inst.n) : T.stdZ j ≠ 0 := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj; rw [stdZ_root]; intro h; have := congr_arg GaussianInt.re h; simp at this
  · have hlt := T.depth_parent_lt j hj
    have ih := T.stdZ_ne_zero (T.parent j)
    rw [stdZ_child T j hj]
    rw [← GaussianInt.normSq_pos_iff]
    rw [GaussianInt.normSq_neg, GaussianInt.normSq_mul, GaussianInt.normSq_mul,
      GaussianInt.normSq_conj]
    have h1 := (GaussianInt.normSq_pos_iff _).mpr ih
    have h2 := (GaussianInt.normSq_pos_iff _).mpr (T.psiEdge j).vec_ne_zero
    have h3 := (GaussianInt.normSq_pos_iff _).mpr (T.chiEdge j).vec_ne_zero
    positivity
termination_by T.depth j

/-- Nonzero Gaussian integers `z_1, ..., z_n` align the contact tree `T` (Definition 2.2). -/
def Aligns (T : ContactTree inst) (z : Fin inst.n → GaussianInt) : Prop :=
  (∀ i, z i ≠ 0) ∧
  z ⟨0, inst.hn⟩ = 1 ∧
  ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
    ∃ lam : ℝ, 0 < lam ∧
      (z j).toComplex * (T.chiEdge j).vec.toComplex =
        -(lam : ℂ) * ((z (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex)

lemma stdZ_aligns (T : ContactTree inst) : T.Aligns T.stdZ := by
  refine ⟨T.stdZ_ne_zero, T.stdZ_root, fun j hj => ?_⟩
  refine ⟨((T.chiEdge j).vec.normSq : ℝ), ?_, ?_⟩
  · exact_mod_cast (GaussianInt.normSq_pos_iff _).mpr (T.chiEdge j).vec_ne_zero
  · rw [stdZ_child T j hj]
    simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_mul, GaussianInt.toComplex_conj]
    have hconj : starRingEnd ℂ (T.chiEdge j).vec.toComplex * (T.chiEdge j).vec.toComplex =
        (((T.chiEdge j).vec.normSq : ℝ) : ℂ) := by
      rw [GaussianInt.normSq_cast_real]
      apply Complex.ext
      · simp [sq, Complex.ofReal_add, Complex.ofReal_mul]
      · simp [sq, Complex.ofReal_add, Complex.ofReal_mul]; ring
    calc -((T.stdZ (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex *
            starRingEnd ℂ (T.chiEdge j).vec.toComplex) * (T.chiEdge j).vec.toComplex
        = -(T.stdZ (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex *
            (starRingEnd ℂ (T.chiEdge j).vec.toComplex * (T.chiEdge j).vec.toComplex) := by ring
      _ = -(T.stdZ (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex *
            (((T.chiEdge j).vec.normSq : ℝ) : ℂ) := by rw [hconj]
      _ = -(((T.chiEdge j).vec.normSq : ℝ) : ℂ) *
            ((T.stdZ (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex) := by ring

/-- Length vector `μ = (|z_1|, ..., |z_n|)`. -/
noncomputable def muVec (z : Fin inst.n → GaussianInt) (i : Fin inst.n) : ℝ :=
  ‖(z i).toComplex‖

/-- Every alignment determines the same unit rotations `ω_i = z_i / |z_i|`. -/
lemma aligns_rot_unique (T : ContactTree inst) {z : Fin inst.n → GaussianInt}
    (hz : T.Aligns z) (R : Fin inst.n → ℂ) (hR_unit : ∀ i, ‖R i‖ = 1)
    (hR0 : R ⟨0, inst.hn⟩ = 1)
    (hR_tree : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      ∃ lam : ℝ, 0 < lam ∧
        R j * (T.chiEdge j).vec.toComplex =
          -(lam : ℂ) * (R (T.parent j) * (T.psiEdge j).vec.toComplex))
    (j : Fin inst.n) :
    R j = (z j).unitRot := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj
    rw [hR0, hz.2.1]
    unfold GaussianInt.unitRot
    rw [GaussianInt.toComplex_one, norm_one]
    simp
  · have hlt := T.depth_parent_lt j hj
    have ih := T.aligns_rot_unique hz R hR_unit hR0 hR_tree (T.parent j)
    rcases hR_tree j hj with ⟨lam1, hlam1, heq1⟩
    rcases hz.2.2 j hj with ⟨lam2, hlam2, heq2⟩
    have hchi_ne : (T.chiEdge j).vec.toComplex ≠ 0 :=
      (GaussianInt.toComplex_ne_zero_iff _).mpr (T.chiEdge j).vec_ne_zero
    have hpsi_ne : (T.psiEdge j).vec.toComplex ≠ 0 :=
      (GaussianInt.toComplex_ne_zero_iff _).mpr (T.psiEdge j).vec_ne_zero
    have hzj_pos : 0 < ‖(z j).toComplex‖ := GaussianInt.norm_toComplex_pos _ (hz.1 j)
    have hzp_pos : 0 < ‖(z (T.parent j)).toComplex‖ := GaussianInt.norm_toComplex_pos _ (hz.1 (T.parent j))
    -- Both R j * χ and (z j).unitRot * χ are negative real multiples of (z (parent j)).unitRot * ψ.
    have heq2' : (z j).unitRot * (T.chiEdge j).vec.toComplex =
        -((lam2 * ‖(z (T.parent j)).toComplex‖ / ‖(z j).toComplex‖ : ℝ) : ℂ) *
          ((z (T.parent j)).unitRot * (T.psiEdge j).vec.toComplex) := by
      unfold GaussianInt.unitRot
      have hzj_ne : (‖(z j).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzj_pos)
      have hzp_ne : (‖(z (T.parent j)).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzp_pos)
      push_cast
      calc (z j).toComplex / (‖(z j).toComplex‖ : ℂ) * (T.chiEdge j).vec.toComplex
          = ((z j).toComplex * (T.chiEdge j).vec.toComplex) / (‖(z j).toComplex‖ : ℂ) := by ring
        _ = (-(lam2 : ℂ) * ((z (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex)) /
              (‖(z j).toComplex‖ : ℂ) := by rw [heq2]
        _ = -((lam2 : ℂ) * (‖(z (T.parent j)).toComplex‖ : ℂ) / (‖(z j).toComplex‖ : ℂ)) *
              ((z (T.parent j)).toComplex / (‖(z (T.parent j)).toComplex‖ : ℂ) *
                (T.psiEdge j).vec.toComplex) := by field_simp [hzj_ne, hzp_ne]
    rw [ih] at heq1
    -- Take norms of heq1 and heq2' to show the positive scalars are equal.
    have hsc_pos : 0 < lam2 * ‖(z (T.parent j)).toComplex‖ / ‖(z j).toComplex‖ := by positivity
    have hnorm1 : ‖(T.chiEdge j).vec.toComplex‖ = lam1 * ‖(T.psiEdge j).vec.toComplex‖ := by
      have h := congr_arg norm heq1
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam1),
        hR_unit j, one_mul, GaussianInt.norm_unitRot _ (hz.1 (T.parent j))] at h
      exact h
    have hnorm2 : ‖(T.chiEdge j).vec.toComplex‖ =
        (lam2 * ‖(z (T.parent j)).toComplex‖ / ‖(z j).toComplex‖) * ‖(T.psiEdge j).vec.toComplex‖ := by
      have h := congr_arg norm heq2'
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsc_pos),
        GaussianInt.norm_unitRot _ (hz.1 j), GaussianInt.norm_unitRot _ (hz.1 (T.parent j)),
        one_mul] at h
      exact h
    have hpsi_norm_pos : 0 < ‖(T.psiEdge j).vec.toComplex‖ := norm_pos_iff.mpr hpsi_ne
    have hlam_eq : lam1 = lam2 * ‖(z (T.parent j)).toComplex‖ / ‖(z j).toComplex‖ := by
      nlinarith
    rw [← hlam_eq] at heq2'
    have hmul_eq : R j * (T.chiEdge j).vec.toComplex = (z j).unitRot * (T.chiEdge j).vec.toComplex :=
      heq1.trans heq2'.symm
    exact mul_right_cancel₀ hchi_ne hmul_eq
termination_by T.depth j

end ContactTree

/-- Lemma 2.4 (`lem:rotations`): If a normalized instance has a connected assembly,
then it has a connected assembly `P_i ↦ t_i + ω_i P_i` (with `t_0 = 0`) where `ω_i`
are the rotations of a contact tree `T` such that for each tree edge, the placed copies
of `ψ` and `χ` are in positive-length opposing-normal contact. -/
theorem lemma_2_4_rotations (inst : NormalizedConnInstance) (hacc : ConnAccepted inst) :
    ∃ (T : ContactTree inst) (t : Fin inst.n → ℂ),
      t ⟨0, inst.hn⟩ = 0 ∧
      let pl : Placement inst.n :=
        ⟨t, fun i => (T.stdZ i).unitRot, fun i => GaussianInt.norm_unitRot _ (T.stdZ_ne_zero i)⟩
      IsConnectedAssembly inst pl ∧
      ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
        EdgesInContact (pl.t (T.parent j)) (pl.R (T.parent j)) (pl.t j) (pl.R j)
          (T.psiEdge j) (T.chiEdge j) := by
  classical
  rcases hacc with ⟨pl0, hdisj0, hconn0⟩
  -- Apply global rigid motion so that piece 0 has rotation 1 and translation 0.
  let U : ℂ := starRingEnd ℂ (pl0.R ⟨0, inst.hn⟩)
  have hU : ‖U‖ = 1 := by simp [U, pl0.R_unit]
  have hU_mul : U * pl0.R ⟨0, inst.hn⟩ = 1 := by
    have h1 : (pl0.R ⟨0, inst.hn⟩).re ^ 2 + (pl0.R ⟨0, inst.hn⟩).im ^ 2 = 1 := by
      have := Complex.sq_norm (pl0.R ⟨0, inst.hn⟩)
      rw [pl0.R_unit, one_pow, Complex.normSq_apply] at this; linarith
    apply Complex.ext <;> simp [U] <;> linarith
  let shift : ℂ := -(U * pl0.t ⟨0, inst.hn⟩)
  let pl1 : Placement inst.n := {
    t := fun i => U * pl0.t i + shift
    R := fun i => U * pl0.R i
    R_unit := fun i => by rw [norm_mul, hU, pl0.R_unit i, mul_one]
  }
  have hpl1_t0 : pl1.t ⟨0, inst.hn⟩ = 0 := by simp [pl1, shift]
  have hpl1_R0 : pl1.R ⟨0, inst.hn⟩ = 1 := hU_mul
  have hpl1_disj : InteriorDisjoint inst pl1 := by
    intro i j hij Δ₁ hΔ₁ Δ₂ hΔ₂
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp2
    -- Map p back via U⁻¹ * (p - shift)
    let Uinv : ℂ := pl0.R ⟨0, inst.hn⟩
    have hUinv_U : Uinv * U = 1 := by rw [mul_comm]; exact hU_mul
    let p0 : ℂ := Uinv * (p - shift)
    have hmem : ∀ (k : Fin inst.n) (Δ : IntTriangle),
        p ∈ Δ.openInterior (pl1.t k) (pl1.R k) → p0 ∈ Δ.openInterior (pl0.t k) (pl0.R k) := by
      intro k Δ hp s
      have hps := hp s
      have hsub : p - placePt (pl1.t k) (pl1.R k) (Δ.v s) =
          U * (p0 - placePt (pl0.t k) (pl0.R k) (Δ.v s)) := by
        simp only [p0, pl1, placePt]
        have h1 : U * (Uinv * (p - shift)) = p - shift := by
          calc U * (Uinv * (p - shift)) = (U * Uinv) * (p - shift) := by ring
            _ = (Uinv * U) * (p - shift) := by ring
            _ = p - shift := by rw [hUinv_U, one_mul]
        calc p - (U * pl0.t k + shift + U * pl0.R k * (Δ.v s).toComplex)
            = (p - shift) - U * (pl0.t k + pl0.R k * (Δ.v s).toComplex) := by ring
          _ = U * (Uinv * (p - shift)) - U * (pl0.t k + pl0.R k * (Δ.v s).toComplex) := by rw [h1]
          _ = U * (Uinv * (p - shift) - (pl0.t k + pl0.R k * (Δ.v s).toComplex)) := by ring
      have hrot : -Complex.I * pl1.R k * (Δ.sideVec s).toComplex =
          U * (-Complex.I * pl0.R k * (Δ.sideVec s).toComplex) := by
        simp only [pl1]; ring
      rw [hrot, hsub, cdot_mul_unit U _ _ hU] at hps
      exact hps
    have hbot := hdisj0 i j hij Δ₁ hΔ₁ Δ₂ hΔ₂
    have : p0 ∈ Δ₁.openInterior (pl0.t i) (pl0.R i) ∩ Δ₂.openInterior (pl0.t j) (pl0.R j) :=
      ⟨hmem i Δ₁ hp1, hmem j Δ₂ hp2⟩
    rw [hbot] at this
    exact this
  have hpl1_contact : ∀ i j, PiecesInContact inst pl0 i j → PiecesInContact inst pl1 i j := by
    intro i j ⟨hij, e₁, he₁, e₂, he₂, hc⟩
    exact ⟨hij, e₁, he₁, e₂, he₂, hc.rigid_transform U hU shift⟩
  have hpl1_conn : ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact inst pl1) ⟨0, inst.hn⟩ i := by
    intro i
    induction hconn0 i with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hpl1_contact _ _ h)
  -- Extract shortest-path depth from root 0 in the contact graph of pl1.
  let ReachStep : ℕ → Fin inst.n → Prop :=
    Nat.rec (fun i => i = ⟨0, inst.hn⟩)
      (fun _ prev j => ∃ i, prev i ∧ PiecesInContact inst pl1 i j)
  have hreach_ex : ∀ j : Fin inst.n, ∃ d : ℕ, ReachStep d j := by
    intro j
    induction hpl1_conn j with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨d + 1, _, hd, hstep⟩
  let depthFn (j : Fin inst.n) : ℕ := @Nat.find _ (Classical.decPred _) (hreach_ex j)
  have hdepth0 : depthFn ⟨0, inst.hn⟩ = 0 := by
    dsimp only [depthFn]
    exact (@Nat.find_eq_zero _ (Classical.decPred _) (hreach_ex ⟨0, inst.hn⟩)).mpr rfl
  have hdepth_pos : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ → 0 < depthFn j := by
    intro j hj
    by_contra h
    have h0 : depthFn j = 0 := by omega
    have hs : ReachStep 0 j := h0 ▸ @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    exact hj hs
  have hparent_ex : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      ∃ i : Fin inst.n, depthFn i < depthFn j ∧ PiecesInContact inst pl1 i j := by
    intro j hj
    have hpos := hdepth_pos j hj
    have hs : ReachStep (depthFn j) j := @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    have hpred : depthFn j = (depthFn j - 1) + 1 := by omega
    rw [hpred] at hs
    rcases hs with ⟨i, hi, hcontact⟩
    refine ⟨i, ?_, hcontact⟩
    have hle : depthFn i ≤ depthFn j - 1 := @Nat.find_min' _ (Classical.decPred _) (hreach_ex i) _ hi
    omega
  -- Choose parent and witness edges for each j ≠ 0.
  let parentFn (j : Fin inst.n) : Fin inst.n :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, inst.hn⟩ else Classical.choose (hparent_ex j hj)
  have hparent_spec : ∀ j : Fin inst.n, (hj : j ≠ ⟨0, inst.hn⟩) →
      depthFn (parentFn j) < depthFn j ∧ PiecesInContact inst pl1 (parentFn j) j := by
    intro j hj
    simp only [parentFn, dif_neg hj]
    exact Classical.choose_spec (hparent_ex j hj)
  have hedges_ex : ∀ j : Fin inst.n, (hj : j ≠ ⟨0, inst.hn⟩) →
      ∃ (ep : Fin (inst.pieces (parentFn j)).edges.length)
        (ec : Fin (inst.pieces j).edges.length),
        EdgesInContact (pl1.t (parentFn j)) (pl1.R (parentFn j)) (pl1.t j) (pl1.R j)
          ((inst.pieces (parentFn j)).edges.get ep) ((inst.pieces j).edges.get ec) := by
    intro j hj
    rcases (hparent_spec j hj).2 with ⟨_, e₁, he₁, e₂, he₂, hc⟩
    rcases List.mem_iff_get.mp he₁ with ⟨ep, rfl⟩
    rcases List.mem_iff_get.mp he₂ with ⟨ec, rfl⟩
    exact ⟨ep, ec, hc⟩
  let pEdge (j : Fin inst.n) : Fin (inst.pieces (parentFn j)).edges.length :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, (inst.pieces (parentFn j)).edges_nonempty⟩
    else Classical.choose (hedges_ex j hj)
  let cEdge (j : Fin inst.n) : Fin (inst.pieces j).edges.length :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, (inst.pieces j).edges_nonempty⟩
    else Classical.choose (Classical.choose_spec (hedges_ex j hj))
  let T : ContactTree inst := {
    parent := parentFn
    depth := depthFn
    depth_root := hdepth0
    depth_parent_lt := fun j hj => (hparent_spec j hj).1
    parentEdge := pEdge
    childEdge := cEdge
  }
  have hT_contact : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      EdgesInContact (pl1.t (T.parent j)) (pl1.R (T.parent j)) (pl1.t j) (pl1.R j)
        (T.psiEdge j) (T.chiEdge j) := by
    intro j hj
    simp only [ContactTree.psiEdge, ContactTree.chiEdge, T, pEdge, cEdge, dif_neg hj]
    exact Classical.choose_spec (Classical.choose_spec (hedges_ex j hj))
  -- Show pl1.R i = (T.stdZ i).unitRot for all i!
  have hR_eq : ∀ i : Fin inst.n, pl1.R i = (T.stdZ i).unitRot := fun i =>
    T.aligns_rot_unique T.stdZ_aligns pl1.R pl1.R_unit hpl1_R0
      (fun j hj => (hT_contact j hj).1) i
  refine ⟨T, pl1.t, hpl1_t0, ?_, ?_⟩
  · have hpl_eq : (⟨pl1.t, fun i => (T.stdZ i).unitRot,
        fun i => GaussianInt.norm_unitRot _ (T.stdZ_ne_zero i)⟩ : Placement inst.n) = pl1 := by
      simp only [pl1, Placement.mk.injEq, true_and]
      funext i; exact (hR_eq i).symm
    rw [hpl_eq]
    exact ⟨hpl1_disj, hpl1_conn⟩
  · intro j hj
    dsimp only
    rw [← hR_eq (T.parent j), ← hR_eq j]
    exact hT_contact j hj

/-! ## Section 4A: 2D Gordan's Lemma, Triangle Separation, and Polytope Vertex Theorem -/

/-- Grassmann-Plücker / Cramer identity in `ℝ²`:
`(u₂ × u₃) u₁ + (u₃ × u₁) u₂ + (u₁ × u₂) u₃ = 0`. -/
lemma cramer_2d (u₁ u₂ u₃ : ℂ) :
    (ccross u₂ u₃ : ℂ) * u₁ + (ccross u₃ u₁ : ℂ) * u₂ + (ccross u₁ u₂ : ℂ) * u₃ = 0 := by
  apply Complex.ext <;> simp [ccross] <;> ring

/-- 2D Gordan's Lemma: If a finite nonempty set `S` of nonzero vectors in `ℂ` admits no
vector `v` with `∀ u ∈ S, cdot u v < 0`, then `0` is a positive linear combination of
either 2 or 3 vectors in `S`. -/
lemma gordan_2d {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (u : ι → ℂ)
    (hnonzero : ∀ i ∈ S, u i ≠ 0)
    (hno : ¬ ∃ v : ℂ, ∀ i ∈ S, cdot (u i) v < 0) :
    (∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (a : ℂ) * u i₁ + (b : ℂ) * u i₂ = 0) ∨
    (∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (a : ℂ) * u i₁ + (b : ℂ) * u i₂ + (c : ℂ) * u i₃ = 0) := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  have hu₀_ne : u i₀ ≠ 0 := hnonzero i₀ hi₀
  have hu₀_sq : 0 < cdot (u i₀) (u i₀) := by
    rw [cdot_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  -- Case 1: Some vector in S is antiparallel to u i₀.
  by_cases hanti : ∃ i ∈ S, ccross (u i₀) (u i) = 0 ∧ cdot (u i₀) (u i) < 0
  · rcases hanti with ⟨i₁, hi₁, hcr, hdt⟩
    left
    refine ⟨i₀, hi₀, i₁, hi₁, -cdot (u i₀) (u i₁), cdot (u i₀) (u i₀), by linarith, hu₀_sq, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      unfold cdot; unfold ccross at hcr
      linear_combination -(u i₀).im * hcr
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      unfold cdot; unfold ccross at hcr
      linear_combination (u i₀).re * hcr
  -- Otherwise every collinear vector in S is a positive multiple of u i₀.
  have hcol_pos : ∀ i ∈ S, ccross (u i₀) (u i) = 0 → 0 < cdot (u i₀) (u i) := by
    intro i hi hcr
    have hge : 0 ≤ cdot (u i₀) (u i) := by
      by_contra hlt; push Not at hlt; exact hanti ⟨i, hi, hcr, hlt⟩
    rcases lt_or_eq_of_le hge with hpos | heq
    · exact hpos
    · exfalso
      have hsq : cdot (u i₀) (u i) ^ 2 + ccross (u i₀) (u i) ^ 2 =
          cdot (u i₀) (u i₀) * cdot (u i) (u i) := by
        unfold cdot ccross; ring
      rw [← heq, hcr] at hsq
      have hui_sq : 0 < cdot (u i) (u i) := by
        rw [cdot_self]; exact sq_pos_of_pos (norm_pos_iff.mpr (hnonzero i hi))
      nlinarith
  let Spos := S.filter (fun i => 0 < ccross (u i₀) (u i))
  let Sneg := S.filter (fun i => ccross (u i₀) (u i) < 0)
  -- Helper: if Spos is empty (resp. Sneg is empty), we can construct v contradicting hno.
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ i ∈ S, ccross (u i₀) (u i) ≤ 0 := by
      intro i hi; by_contra hgt; push Not at hgt
      have : i ∈ Spos := Finset.mem_filter.mpr ⟨hi, hgt⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    -- Pick small ε > 0 so v = -ε * u i₀ - I * u i₀ has dot < 0 with all u i.
    let M : ℝ := (S.sup' ⟨i₀, hi₀⟩ (fun i => |cdot (u i₀) (u i)|)) + 1
    let eps : ℝ := if h : Sneg.Nonempty then
        (Sneg.inf' h (fun i => -ccross (u i₀) (u i))) / (2 * M)
      else 1
    have hM_pos : 0 < M := by
      have : 0 ≤ |cdot (u i₀) (u i₀)| := abs_nonneg _
      have : |cdot (u i₀) (u i₀)| ≤ S.sup' ⟨i₀, hi₀⟩ (fun i => |cdot (u i₀) (u i)|) :=
        Finset.le_sup' (fun i => |cdot (u i₀) (u i)|) hi₀
      linarith
    have heps_pos : 0 < eps := by
      dsimp only [eps]
      split_ifs with h
      · have hinf : 0 < Sneg.inf' h (fun i => -ccross (u i₀) (u i)) := by
          rw [Finset.lt_inf'_iff]
          intro i hi; linarith [(Finset.mem_filter.mp hi).2]
        positivity
      · norm_num
    apply hno
    refine ⟨-((eps : ℂ) * u i₀) + Complex.I * u i₀, fun i hi => ?_⟩
    have hdot : cdot (u i) (-((eps : ℂ) * u i₀) + Complex.I * u i₀) =
        -eps * cdot (u i₀) (u i) + ccross (u i₀) (u i) := by
      unfold cdot ccross; simp; ring
    rw [hdot]
    rcases lt_or_eq_of_le (hle i hi) with hlt | heq
    · have hi_neg : i ∈ Sneg := Finset.mem_filter.mpr ⟨hi, hlt⟩
      have hne_neg : Sneg.Nonempty := ⟨i, hi_neg⟩
      have heps_le : eps ≤ (-ccross (u i₀) (u i)) / (2 * M) := by
        dsimp only [eps]; rw [dif_pos hne_neg]
        have hinf : Sneg.inf' hne_neg (fun j => -ccross (u i₀) (u j)) ≤ -ccross (u i₀) (u i) :=
          Finset.inf'_le (fun j => -ccross (u i₀) (u j)) hi_neg
        exact div_le_div_of_nonneg_right hinf (by positivity)
      have habs : |cdot (u i₀) (u i)| < M := by
        have := Finset.le_sup' (fun j => |cdot (u i₀) (u j)|) hi
        linarith
      have hbd : -eps * cdot (u i₀) (u i) ≤ eps * |cdot (u i₀) (u i)| := by
        have := neg_le_abs (cdot (u i₀) (u i))
        nlinarith
      have hbd2 : eps * |cdot (u i₀) (u i)| ≤ (-ccross (u i₀) (u i)) / 2 := by
        have h1 : eps * |cdot (u i₀) (u i)| ≤ ((-ccross (u i₀) (u i)) / (2 * M)) * M := by
          apply mul_le_mul heps_le (le_of_lt habs) (abs_nonneg _)
            (div_nonneg (by linarith) (by positivity))
        have h2 : ((-ccross (u i₀) (u i)) / (2 * M)) * M = (-ccross (u i₀) (u i)) / 2 := by
          field_simp [ne_of_gt hM_pos]
        linarith
      linarith
    · rw [heq, add_zero]
      have hpos := hcol_pos i hi heq
      nlinarith
  have hSneg_ne : Sneg.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ i ∈ S, 0 ≤ ccross (u i₀) (u i) := by
      intro i hi; by_contra hlt; push Not at hlt
      have : i ∈ Sneg := Finset.mem_filter.mpr ⟨hi, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    let M : ℝ := (S.sup' ⟨i₀, hi₀⟩ (fun i => |cdot (u i₀) (u i)|)) + 1
    let eps : ℝ := (Spos.inf' hSpos_ne (fun i => ccross (u i₀) (u i))) / (2 * M)
    have hM_pos : 0 < M := by
      have : 0 ≤ |cdot (u i₀) (u i₀)| := abs_nonneg _
      have : |cdot (u i₀) (u i₀)| ≤ S.sup' ⟨i₀, hi₀⟩ (fun i => |cdot (u i₀) (u i)|) :=
        Finset.le_sup' (fun i => |cdot (u i₀) (u i)|) hi₀
      linarith
    have heps_pos : 0 < eps := by
      have hinf : 0 < Spos.inf' hSpos_ne (fun i => ccross (u i₀) (u i)) := by
        rw [Finset.lt_inf'_iff]
        intro i hi; exact (Finset.mem_filter.mp hi).2
      positivity
    apply hno
    refine ⟨-((eps : ℂ) * u i₀) - Complex.I * u i₀, fun i hi => ?_⟩
    have hdot : cdot (u i) (-((eps : ℂ) * u i₀) - Complex.I * u i₀) =
        -eps * cdot (u i₀) (u i) - ccross (u i₀) (u i) := by
      unfold cdot ccross; simp; ring
    rw [hdot]
    rcases lt_or_eq_of_le (hge i hi) with hlt | heq
    · have hi_pos : i ∈ Spos := Finset.mem_filter.mpr ⟨hi, hlt⟩
      have heps_le : eps ≤ ccross (u i₀) (u i) / (2 * M) := by
        have hinf : Spos.inf' hSpos_ne (fun j => ccross (u i₀) (u j)) ≤ ccross (u i₀) (u i) :=
          Finset.inf'_le (fun j => ccross (u i₀) (u j)) hi_pos
        exact div_le_div_of_nonneg_right hinf (by positivity)
      have habs : |cdot (u i₀) (u i)| < M := by
        have := Finset.le_sup' (fun j => |cdot (u i₀) (u j)|) hi
        linarith
      have hbd : -eps * cdot (u i₀) (u i) ≤ eps * |cdot (u i₀) (u i)| := by
        have := neg_le_abs (cdot (u i₀) (u i))
        nlinarith
      have hbd2 : eps * |cdot (u i₀) (u i)| ≤ ccross (u i₀) (u i) / 2 := by
        have h1 : eps * |cdot (u i₀) (u i)| ≤ (ccross (u i₀) (u i) / (2 * M)) * M := by
          apply mul_le_mul heps_le (le_of_lt habs) (abs_nonneg _) (by positivity)
        have h2 : (ccross (u i₀) (u i) / (2 * M)) * M = ccross (u i₀) (u i) / 2 := by
          field_simp [ne_of_gt hM_pos]
        linarith
      linarith
    · rw [← heq, sub_zero]
      have hpos := hcol_pos i hi heq.symm
      nlinarith
  -- Pick extreme vectors i₊ ∈ Spos minimizing dot/cross and i₋ ∈ Sneg minimizing dot/(-cross).
  rcases Finset.exists_min_image Spos (fun i => cdot (u i₀) (u i) / ccross (u i₀) (u i)) hSpos_ne with
    ⟨iP, hiP_mem, hiP_min⟩
  rcases Finset.exists_min_image Sneg (fun i => cdot (u i₀) (u i) / (-ccross (u i₀) (u i))) hSneg_ne with
    ⟨iN, hiN_mem, hiN_min⟩
  have hiP_S : iP ∈ S := (Finset.mem_filter.mp hiP_mem).1
  have hcrP : 0 < ccross (u i₀) (u iP) := (Finset.mem_filter.mp hiP_mem).2
  have hiN_S : iN ∈ S := (Finset.mem_filter.mp hiN_mem).1
  have hcrN : ccross (u i₀) (u iN) < 0 := (Finset.mem_filter.mp hiN_mem).2
  -- Check the sign of ccross (u iP) (u iN).
  rcases lt_trichotomy (ccross (u iP) (u iN)) 0 with hlt | heq | hgt
  · -- Contradiction: u iP, u iN, u i₀ all lie in an open half-plane!
    exfalso
    let pP : ℂ := ((‖u iP‖⁻¹ : ℝ) : ℂ) * u iP
    let pN : ℂ := ((‖u iN‖⁻¹ : ℝ) : ℂ) * u iN
    have hP_pos : 0 < ‖u iP‖ := norm_pos_iff.mpr (hnonzero iP hiP_S)
    have hN_pos : 0 < ‖u iN‖ := norm_pos_iff.mpr (hnonzero iN hiN_S)
    have hpP_sq : cdot pP pP = 1 := by
      rw [cdot_smul_left, cdot_smul_right, cdot_self]
      field_simp [ne_of_gt hP_pos]
    have hpN_sq : cdot pN pN = 1 := by
      rw [cdot_smul_left, cdot_smul_right, cdot_self]
      field_simp [ne_of_gt hN_pos]
    have hp_cr : ccross pP pN < 0 := by
      rw [ccross_smul_left, ccross_smul_right]
      have : 0 < ‖u iP‖⁻¹ * ‖u iN‖⁻¹ := by positivity
      nlinarith
    have hp_dot_gt : -1 < cdot pP pN := by
      have hcs : cdot pP pN ^ 2 + ccross pP pN ^ 2 = cdot pP pP * cdot pN pN := by
        unfold cdot ccross; ring
      rw [hpP_sq, hpN_sq, mul_one] at hcs
      have hcr_sq : 0 < ccross pP pN ^ 2 := sq_pos_of_neg hp_cr
      nlinarith
    let w : ℂ := pP + pN
    have hdotP : 0 < cdot (u iP) w := by
      have h1 : cdot pP w = 1 + cdot pP pN := by rw [cdot_add_right, hpP_sq]
      have h2 : cdot (u iP) w = ‖u iP‖ * cdot pP w := by
        have hEq : u iP = ((‖u iP‖ : ℝ) : ℂ) * pP := by
          dsimp only [pP]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hP_pos)]
          simp
        conv_lhs => rw [hEq]
        rw [cdot_smul_left]
      rw [h2, h1]; nlinarith
    have hdotN : 0 < cdot (u iN) w := by
      have h1 : cdot pN w = cdot pP pN + 1 := by rw [cdot_add_right, hpN_sq, cdot_comm]
      have h2 : cdot (u iN) w = ‖u iN‖ * cdot pN w := by
        have hEq : u iN = ((‖u iN‖ : ℝ) : ℂ) * pN := by
          dsimp only [pN]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hN_pos)]
          simp
        conv_lhs => rw [hEq]
        rw [cdot_smul_left]
      rw [h2, h1]; nlinarith
    have hdot0 : 0 < cdot (u i₀) w := by
      have hc := cramer_2d (u i₀) (u iP) (u iN)
      -- (-ccross uP uN) * u₀ = (ccross uN u₀) * uP + (ccross u₀ uP) * uN
      have hcomb : ((-ccross (u iP) (u iN) : ℝ) : ℂ) * u i₀ =
          ((ccross (u iN) (u i₀) : ℝ) : ℂ) * u iP + ((ccross (u i₀) (u iP) : ℝ) : ℂ) * u iN := by
        push_cast at hc ⊢; linear_combination -hc
      have hd := congr_arg (fun z => cdot z w) hcomb
      rw [cdot_smul_left, cdot_add_left, cdot_smul_left, cdot_smul_left] at hd
      have hcrN' : 0 < ccross (u iN) (u i₀) := by rw [ccross_antisymm]; linarith
      nlinarith
    apply hno
    refine ⟨-w, fun i hi => ?_⟩
    rw [cdot_neg_right, neg_lt_zero]
    rcases lt_trichotomy (ccross (u i₀) (u i)) 0 with hci_neg | hci_zero | hci_pos
    · -- i ∈ Sneg: u i is a positive linear combination of u i₀ and u iN
      have hmin := hiN_min i (Finset.mem_filter.mpr ⟨hi, hci_neg⟩)
      have hcr_nonneg : 0 ≤ ccross (u iN) (u i) := by
        have hmul : cdot (u i₀) (u iN) * (-ccross (u i₀) (u i)) ≤
            cdot (u i₀) (u i) * (-ccross (u i₀) (u iN)) := by
          rwa [div_le_div_iff₀ (by linarith) (by linarith)] at hmin
        have hid : cdot (u i₀) (u iN) * ccross (u i₀) (u i) -
            cdot (u i₀) (u i) * ccross (u i₀) (u iN) =
            cdot (u i₀) (u i₀) * ccross (u iN) (u i) := by
          unfold cdot ccross; ring
        nlinarith
      have hc := cramer_2d (u i) (u i₀) (u iN)
      have hcomb : ((-ccross (u i₀) (u iN) : ℝ) : ℂ) * u i =
          ((ccross (u iN) (u i) : ℝ) : ℂ) * u i₀ + ((-ccross (u i₀) (u i) : ℝ) : ℂ) * u iN := by
        have hca : ccross (u i) (u i₀) = -ccross (u i₀) (u i) := ccross_antisymm _ _
        rw [hca] at hc; push_cast at hc ⊢; linear_combination -hc
      have hd := congr_arg (fun z => cdot z w) hcomb
      rw [cdot_smul_left, cdot_add_left, cdot_smul_left, cdot_smul_left] at hd
      nlinarith
    · -- Collinear with u i₀, same direction
      have hpos := hcol_pos i hi hci_zero
      have hcomb : ((cdot (u i₀) (u i₀) : ℝ) : ℂ) * u i =
          ((cdot (u i₀) (u i) : ℝ) : ℂ) * u i₀ := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          unfold cdot; unfold ccross at hci_zero
          linear_combination -(u i₀).im * hci_zero
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          unfold cdot; unfold ccross at hci_zero
          linear_combination (u i₀).re * hci_zero
      have hd := congr_arg (fun z => cdot z w) hcomb
      rw [cdot_smul_left, cdot_smul_left] at hd
      nlinarith
    · -- i ∈ Spos: u i is a positive linear combination of u i₀ and u iP
      have hmin := hiP_min i (Finset.mem_filter.mpr ⟨hi, hci_pos⟩)
      have hcr_nonneg : 0 ≤ ccross (u i) (u iP) := by
        have hmul : cdot (u i₀) (u iP) * ccross (u i₀) (u i) ≤
            cdot (u i₀) (u i) * ccross (u i₀) (u iP) := by
          rwa [div_le_div_iff₀ hcrP hci_pos] at hmin
        have hid : cdot (u i₀) (u i) * ccross (u i₀) (u iP) -
            cdot (u i₀) (u iP) * ccross (u i₀) (u i) =
            cdot (u i₀) (u i₀) * ccross (u i) (u iP) := by
          unfold cdot ccross; ring
        nlinarith
      have hc := cramer_2d (u i) (u i₀) (u iP)
      have hcomb : ((ccross (u i₀) (u iP) : ℝ) : ℂ) * u i =
          ((ccross (u i) (u iP) : ℝ) : ℂ) * u i₀ + ((ccross (u i₀) (u i) : ℝ) : ℂ) * u iP := by
        have h1 : ccross (u iP) (u i) = -ccross (u i) (u iP) := ccross_antisymm _ _
        have h2 : ccross (u i) (u i₀) = -ccross (u i₀) (u i) := ccross_antisymm _ _
        rw [h1, h2] at hc; push_cast at hc ⊢; linear_combination hc
      have hd := congr_arg (fun z => cdot z w) hcomb
      rw [cdot_smul_left, cdot_add_left, cdot_smul_left, cdot_smul_left] at hd
      nlinarith
  · -- ccross (u iP) (u iN) = 0: u iP and u iN are antiparallel!
    left
    have hc := cramer_2d (u i₀) (u iP) (u iN)
    rw [heq] at hc
    have hcrN' : 0 < ccross (u iN) (u i₀) := by rw [ccross_antisymm]; linarith
    refine ⟨iP, hiP_S, iN, hiN_S, ccross (u iN) (u i₀), ccross (u i₀) (u iP), hcrN', hcrP, ?_⟩
    simpa using hc
  · -- ccross (u iP) (u iN) > 0: 0 is in the strict positive hull of {u i₀, u iP, u iN}!
    right
    have hcrN' : 0 < ccross (u iN) (u i₀) := by rw [ccross_antisymm]; linarith
    exact ⟨i₀, hi₀, iP, hiP_S, iN, hiN_S,
      ccross (u iP) (u iN), ccross (u iN) (u i₀), ccross (u i₀) (u iP),
      hgt, hcrN', hcrP, cramer_2d (u i₀) (u iP) (u iN)⟩

/-- Side `k` of placed triangle `(Δ₁, t₁, R₁)` weakly separates `Δ₁` from `(Δ₂, t₂, R₂)`. -/
def SideSeparates (Δ₁ : IntTriangle) (t₁ R₁ : ℂ) (k : Fin 3)
    (Δ₂ : IntTriangle) (t₂ R₂ : ℂ) : Prop :=
  ∀ q : Fin 3,
    cdot (-Complex.I * R₁ * (Δ₁.sideVec k).toComplex) (placePt t₁ R₁ (Δ₁.v k)) ≤
    cdot (-Complex.I * R₁ * (Δ₁.sideVec k).toComplex) (placePt t₂ R₂ (Δ₂.v q))

/-- Barycentric representation of any point in the open interior of a placed triangle. -/
lemma IntTriangle.mem_openInterior_barycentric (Δ : IntTriangle) (t R : ℂ) (hR : ‖R‖ = 1)
    {p : ℂ} (hp : p ∈ Δ.openInterior t R) :
    ∃ l : Fin 3 → ℝ, (∀ k, 0 < l k) ∧ l 0 + l 1 + l 2 = 1 ∧
      (l 0 : ℂ) * placePt t R (Δ.v 0) + (l 1 : ℂ) * placePt t R (Δ.v 1) +
        (l 2 : ℂ) * placePt t R (Δ.v 2) = p := by
  let v0 := placePt t R (Δ.v 0)
  let v1 := placePt t R (Δ.v 1)
  let v2 := placePt t R (Δ.v 2)
  have hv01 : v1 - v0 = R * (Δ.sideVec 0).toComplex := by
    simp [v0, v1, placePt, IntTriangle.sideVec, GaussianInt.toComplex_sub]; ring
  have hv12 : v2 - v1 = R * (Δ.sideVec 1).toComplex := by
    simp [v1, v2, placePt, IntTriangle.sideVec, GaussianInt.toComplex_sub]; ring
  have hv20 : v0 - v2 = R * (Δ.sideVec 2).toComplex := by
    simp [v0, v2, placePt, IntTriangle.sideVec, GaussianInt.toComplex_sub]; ring
  have harea_pos : 0 < ccross (v1 - v0) (v2 - v0) := by
    have hv02 : v2 - v0 = R * (Δ.v 2 - Δ.v 0).toComplex := by
      simp [v0, v2, placePt, GaussianInt.toComplex_sub]; ring
    rw [hv01, hv02, ccross_mul_unit R _ _ hR]
    exact Δ.posArea
  have harea_ne : ccross (v1 - v0) (v2 - v0) ≠ 0 := ne_of_gt harea_pos
  have hcr0 : 0 < ccross (v2 - v1) (p - v1) := by
    have h := hp 1
    rw [show -Complex.I * R * (Δ.sideVec 1).toComplex = -Complex.I * (v2 - v1) by rw [hv12]; ring,
      cdot_neg_I_mul_left] at h
    linarith
  have hcr1 : 0 < ccross (v0 - v2) (p - v2) := by
    have h := hp 2
    rw [show -Complex.I * R * (Δ.sideVec 2).toComplex = -Complex.I * (v0 - v2) by rw [hv20]; ring,
      cdot_neg_I_mul_left] at h
    linarith
  have hcr2 : 0 < ccross (v1 - v0) (p - v0) := by
    have h := hp 0
    rw [show -Complex.I * R * (Δ.sideVec 0).toComplex = -Complex.I * (v1 - v0) by rw [hv01]; ring,
      cdot_neg_I_mul_left] at h
    linarith
  let l : Fin 3 → ℝ
    | ⟨0, _⟩ => ccross (v2 - v1) (p - v1) / ccross (v1 - v0) (v2 - v0)
    | ⟨1, _⟩ => ccross (v0 - v2) (p - v2) / ccross (v1 - v0) (v2 - v0)
    | ⟨2, _⟩ => ccross (v1 - v0) (p - v0) / ccross (v1 - v0) (v2 - v0)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp only [l] <;> positivity
  · dsimp only [l]
    field_simp [harea_ne]
    unfold ccross; simp; ring
  · dsimp only [l]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [harea_ne]
      unfold ccross; simp; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      field_simp [harea_ne]
      unfold ccross; simp; ring

/-- Separating Axis Theorem for two placed triangles (algebraic encoding of triangle
interior-disjointness used in Lemmas 2.4 & 2.7):
two placed positive-area CCW triangles have disjoint open interiors if and only if
some side of one triangle weakly separates it from the other. -/
theorem triangles_disjoint_iff_separated
    (Δ₁ Δ₂ : IntTriangle) (t₁ R₁ t₂ R₂ : ℂ) (hR₁ : ‖R₁‖ = 1) (hR₂ : ‖R₂‖ = 1) :
    Δ₁.openInterior t₁ R₁ ∩ Δ₂.openInterior t₂ R₂ = ∅ ↔
      (∃ k : Fin 3, SideSeparates Δ₁ t₁ R₁ k Δ₂ t₂ R₂) ∨
      (∃ k : Fin 3, SideSeparates Δ₂ t₂ R₂ k Δ₁ t₁ R₁) := by
  constructor
  · -- Disjoint interiors → separating side (via global minimum + 2D Gordan's Lemma).
    intro hdisj
    let n : Fin 6 → ℂ := fun r =>
      if h : r.1 < 3 then -Complex.I * R₁ * (Δ₁.sideVec ⟨r.1, h⟩).toComplex
      else -Complex.I * R₂ * (Δ₂.sideVec ⟨r.1 - 3, by omega⟩).toComplex
    let b : Fin 6 → ℝ := fun r =>
      if h : r.1 < 3 then cdot (n r) (placePt t₁ R₁ (Δ₁.v ⟨r.1, h⟩))
      else cdot (n r) (placePt t₂ R₂ (Δ₂.v ⟨r.1 - 3, by omega⟩))
    have hn_ne : ∀ r : Fin 6, n r ≠ 0 := by
      intro r
      dsimp only [n]
      split_ifs with h
      · apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (norm_pos_iff.mp (by linarith)))
        exact (GaussianInt.toComplex_ne_zero_iff _).mpr (Δ₁.sideVec_ne_zero _)
      · apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (norm_pos_iff.mp (by linarith)))
        exact (GaussianInt.toComplex_ne_zero_iff _).mpr (Δ₂.sideVec_ne_zero _)
    let f : ℂ → ℝ := fun p => Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 6 => cdot (n r) p - b r)
    -- Coercivity of f: since n 0 + n 1 + n 2 = 0 and n 0, n 1 are linearly independent,
    -- max_{k < 3} cdot (n k) p ≥ c * ‖p‖ for some c > 0.
    have hsum012 : n 0 + n 1 + n 2 = 0 := by
      simp only [n, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceDIte,
        IntTriangle.sideVec, GaussianInt.toComplex_sub]
      ring
    have hcr01_ne : ccross (n 0) (n 1) ≠ 0 := by
      have hcr : ccross (n 0) (n 1) = ccross ((Δ₁.v 1 - Δ₁.v 0).toComplex) ((Δ₁.v 2 - Δ₁.v 0).toComplex) := by
        simp only [n, Fin.val_zero, Fin.val_one, Nat.reduceLT, ↓reduceDIte, IntTriangle.sideVec]
        have h1 : -Complex.I * R₁ * (Δ₁.v 1 - Δ₁.v 0).toComplex =
            (-Complex.I * R₁) * (Δ₁.v 1 - Δ₁.v 0).toComplex := by ring
        have h2 : -Complex.I * R₁ * (Δ₁.v 2 - Δ₁.v 1).toComplex =
            (-Complex.I * R₁) * (Δ₁.v 2 - Δ₁.v 1).toComplex := by ring
        rw [h1, h2, ccross_mul_unit (-Complex.I * R₁) _ _ (by rw [norm_mul, norm_neg, Complex.norm_I, hR₁]; norm_num)]
        unfold ccross; simp [GaussianInt.toComplex_sub]; ring
      rw [hcr]; exact ne_of_gt Δ₁.posArea
    have hcoerc : ∃ R_rad : ℝ, 0 < R_rad ∧ ∀ p : ℂ, R_rad ≤ ‖p‖ → f 0 ≤ f p := by
      -- Express p in terms of cdot (n 0) p and cdot (n 1) p via 2D Cramer's rule.
      let C := |ccross (n 0) (n 1)|
      have hC_pos : 0 < C := abs_pos.mpr hcr01_ne
      let K_norm := ‖n 0‖ + ‖n 1‖ + 1
      have hK_pos : 0 < K_norm := by positivity
      let B_max := |b 0| + |b 1| + |b 2| + |f 0| + 1
      let R_rad := 4 * K_norm * B_max / C + 1
      refine ⟨R_rad, by positivity, fun p hp => ?_⟩
      -- Bound ‖p‖ in terms of max(|cdot (n 0) p|, |cdot (n 1) p|).
      have hp_re : ccross (n 0) (n 1) * p.re = (n 1).im * cdot (n 0) p - (n 0).im * cdot (n 1) p := by
        unfold ccross cdot; ring
      have hp_im : ccross (n 0) (n 1) * p.im = -(n 1).re * cdot (n 0) p + (n 0).re * cdot (n 1) p := by
        unfold ccross cdot; ring
      let M := max (cdot (n 0) p) (max (cdot (n 1) p) (cdot (n 2) p))
      have hsum_dot : cdot (n 0) p + cdot (n 1) p + cdot (n 2) p = 0 := by
        have := congr_arg (fun z => cdot z p) hsum012
        rw [cdot_add_left, cdot_add_left] at this
        simpa [cdot] using this
      have habs0 : |cdot (n 0) p| ≤ 2 * M := by
        rw [abs_le]; constructor <;> linarith [le_max_left (cdot (n 0) p) (max (cdot (n 1) p) (cdot (n 2) p)),
          le_max_left (cdot (n 1) p) (cdot (n 2) p), le_max_right (cdot (n 1) p) (cdot (n 2) p),
          le_max_right (cdot (n 0) p) (max (cdot (n 1) p) (cdot (n 2) p))]
      have habs1 : |cdot (n 1) p| ≤ 2 * M := by
        rw [abs_le]; constructor <;> linarith [le_max_left (cdot (n 0) p) (max (cdot (n 1) p) (cdot (n 2) p)),
          le_max_left (cdot (n 1) p) (cdot (n 2) p), le_max_right (cdot (n 1) p) (cdot (n 2) p),
          le_max_right (cdot (n 0) p) (max (cdot (n 1) p) (cdot (n 2) p))]
      have hre_bd : C * |p.re| ≤ 2 * K_norm * M := by
        have h1 : C * |p.re| = |ccross (n 0) (n 1) * p.re| := (abs_mul _ _).symm
        rw [h1, hp_re]
        have h2 : |(n 1).im * cdot (n 0) p - (n 0).im * cdot (n 1) p| ≤
            |(n 1).im| * |cdot (n 0) p| + |(n 0).im| * |cdot (n 1) p| := by
          calc |(n 1).im * cdot (n 0) p - (n 0).im * cdot (n 1) p|
              ≤ |(n 1).im * cdot (n 0) p| + |(n 0).im * cdot (n 1) p| := abs_sub _ _
            _ = |(n 1).im| * |cdot (n 0) p| + |(n 0).im| * |cdot (n 1) p| := by rw [abs_mul, abs_mul]
        have hn0i : |(n 0).im| ≤ ‖n 0‖ := Complex.abs_im_le_norm (n 0)
        have hn1i : |(n 1).im| ≤ ‖n 1‖ := Complex.abs_im_le_norm (n 1)
        have hM_nn : 0 ≤ M := by linarith [abs_nonneg (cdot (n 0) p)]
        have hm1 : |(n 1).im| * |cdot (n 0) p| ≤ ‖n 1‖ * (2 * M) :=
          mul_le_mul hn1i habs0 (abs_nonneg _) (norm_nonneg _)
        have hm2 : |(n 0).im| * |cdot (n 1) p| ≤ ‖n 0‖ * (2 * M) :=
          mul_le_mul hn0i habs1 (abs_nonneg _) (norm_nonneg _)
        dsimp only [K_norm]
        linarith
      have him_bd : C * |p.im| ≤ 2 * K_norm * M := by
        have h1 : C * |p.im| = |ccross (n 0) (n 1) * p.im| := (abs_mul _ _).symm
        rw [h1, hp_im]
        have h2 : |-(n 1).re * cdot (n 0) p + (n 0).re * cdot (n 1) p| ≤
            |(n 1).re| * |cdot (n 0) p| + |(n 0).re| * |cdot (n 1) p| := by
          calc |-(n 1).re * cdot (n 0) p + (n 0).re * cdot (n 1) p|
              ≤ |-(n 1).re * cdot (n 0) p| + |(n 0).re * cdot (n 1) p| := abs_add_le _ _
            _ = |(n 1).re| * |cdot (n 0) p| + |(n 0).re| * |cdot (n 1) p| := by
                rw [abs_mul, abs_neg, abs_mul]
        have hn0r : |(n 0).re| ≤ ‖n 0‖ := Complex.abs_re_le_norm (n 0)
        have hn1r : |(n 1).re| ≤ ‖n 1‖ := Complex.abs_re_le_norm (n 1)
        have hM_nn : 0 ≤ M := by linarith [abs_nonneg (cdot (n 0) p)]
        have hm1 : |(n 1).re| * |cdot (n 0) p| ≤ ‖n 1‖ * (2 * M) :=
          mul_le_mul hn1r habs0 (abs_nonneg _) (norm_nonneg _)
        have hm2 : |(n 0).re| * |cdot (n 1) p| ≤ ‖n 0‖ * (2 * M) :=
          mul_le_mul hn0r habs1 (abs_nonneg _) (norm_nonneg _)
        dsimp only [K_norm]
        linarith
      have hnorm_le : ‖p‖ ≤ |p.re| + |p.im| := Complex.norm_le_abs_re_add_abs_im p
      have hCM : C * ‖p‖ ≤ 4 * K_norm * M := by nlinarith
      have hM_ge : B_max ≤ M := by
        have hCR : 4 * K_norm * B_max < C * R_rad := by
          dsimp only [R_rad]; field_simp [ne_of_gt hC_pos]; nlinarith
        nlinarith
      have hf0_le : cdot (n 0) p - b 0 ≤ f p := Finset.le_sup' (fun r : Fin 6 => cdot (n r) p - b r) (Finset.mem_univ 0)
      have hf1_le : cdot (n 1) p - b 1 ≤ f p := Finset.le_sup' (fun r : Fin 6 => cdot (n r) p - b r) (Finset.mem_univ 1)
      have hf2_le : cdot (n 2) p - b 2 ≤ f p := Finset.le_sup' (fun r : Fin 6 => cdot (n r) p - b r) (Finset.mem_univ 2)
      have hM_le_f : M ≤ f p + |b 0| + |b 1| + |b 2| := by
        have hb0 : b 0 ≤ |b 0| := le_abs_self _
        have hb1 : b 1 ≤ |b 1| := le_abs_self _
        have hb2 : b 2 ≤ |b 2| := le_abs_self _
        have habs_nn0 : 0 ≤ |b 0| := abs_nonneg _
        have habs_nn1 : 0 ≤ |b 1| := abs_nonneg _
        have habs_nn2 : 0 ≤ |b 2| := abs_nonneg _
        simp only [M, max_le_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      have hf0_abs : f 0 ≤ |f 0| := le_abs_self _
      linarith
    rcases hcoerc with ⟨R_rad, hR_pos, hcoerc_le⟩
    have hf_cont : Continuous f := by
      refine Continuous.finset_sup'_apply Finset.univ_nonempty (fun r _ => ?_)
      have h1 : Continuous (fun p : ℂ => cdot (n r) p) := by
        unfold cdot
        exact (continuous_const.mul Complex.continuous_re).add
          (continuous_const.mul Complex.continuous_im)
      exact h1.sub continuous_const
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R_rad) := isCompact_closedBall 0 R_rad
    have hne_ball : (Metric.closedBall (0 : ℂ) R_rad).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
    rcases hcomp.exists_isMinOn hne_ball hf_cont.continuousOn with ⟨pStar, hpStar_ball, hpStar_min⟩
    have hglobal_min : ∀ p : ℂ, f pStar ≤ f p := by
      intro p
      by_cases hball : p ∈ Metric.closedBall (0 : ℂ) R_rad
      · exact hpStar_min hball
      · have hgt : R_rad < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
        exact le_trans (hpStar_min (Metric.mem_closedBall_self (le_of_lt hR_pos)))
          (hcoerc_le p (le_of_lt hgt))
    -- Minimum value m = f pStar must be ≥ 0 (otherwise pStar ∈ Δ₁.openInterior ∩ Δ₂.openInterior).
    have hm_nn : 0 ≤ f pStar := by
      by_contra hlt; push Not at hlt
      have hp1 : pStar ∈ Δ₁.openInterior t₁ R₁ := by
        intro k
        have hle : cdot (n ⟨k.1, by omega⟩) pStar - b ⟨k.1, by omega⟩ ≤ f pStar :=
          Finset.le_sup' (fun r : Fin 6 => cdot (n r) pStar - b r) (Finset.mem_univ _)
        have hlt' : cdot (n ⟨k.1, by omega⟩) pStar - b ⟨k.1, by omega⟩ < 0 := lt_of_le_of_lt hle hlt
        have hsub : cdot (n ⟨k.1, by omega⟩) (pStar - placePt t₁ R₁ (Δ₁.v k)) =
            cdot (n ⟨k.1, by omega⟩) pStar - b ⟨k.1, by omega⟩ := by
          simp only [b, k.2, ↓reduceDIte, cdot_sub_right]
        rw [← hsub] at hlt'
        simpa [n, k.2] using hlt'
      have hp2 : pStar ∈ Δ₂.openInterior t₂ R₂ := by
        intro k
        have hk3 : ¬ (k.1 + 3 < 3) := by omega
        have hle : cdot (n ⟨k.1 + 3, by omega⟩) pStar - b ⟨k.1 + 3, by omega⟩ ≤ f pStar :=
          Finset.le_sup' (fun r : Fin 6 => cdot (n r) pStar - b r) (Finset.mem_univ _)
        have hlt' : cdot (n ⟨k.1 + 3, by omega⟩) pStar - b ⟨k.1 + 3, by omega⟩ < 0 := lt_of_le_of_lt hle hlt
        have hsub : cdot (n ⟨k.1 + 3, by omega⟩) (pStar - placePt t₂ R₂ (Δ₂.v k)) =
            cdot (n ⟨k.1 + 3, by omega⟩) pStar - b ⟨k.1 + 3, by omega⟩ := by
          simp only [b, hk3, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, cdot_sub_right]
        rw [← hsub] at hlt'
        simpa [n, hk3, Nat.add_sub_cancel, Fin.eta] using hlt'
      have : pStar ∈ Δ₁.openInterior t₁ R₁ ∩ Δ₂.openInterior t₂ R₂ := ⟨hp1, hp2⟩
      rw [hdisj] at this; exact this
    -- Active set A = {r : Fin 6 | cdot (n r) pStar - b r = f pStar}.
    let A := Finset.univ.filter (fun r : Fin 6 => cdot (n r) pStar - b r = f pStar)
    have hA_ne : A.Nonempty := by
      rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun r : Fin 6 => cdot (n r) pStar - b r) with ⟨r0, _, hr0⟩
      exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hr0.symm⟩⟩
    -- No descent direction v for A.
    have hno_desc : ¬ ∃ v : ℂ, ∀ r ∈ A, cdot (n r) v < 0 := by
      rintro ⟨v, hv⟩
      let B := Finset.univ.filter (fun r : Fin 6 => r ∉ A)
      have hB_lt : ∀ r ∈ B, cdot (n r) pStar - b r < f pStar := by
        intro r hr
        have hle : cdot (n r) pStar - b r ≤ f pStar :=
          Finset.le_sup' (fun s : Fin 6 => cdot (n s) pStar - b s) (Finset.mem_univ r)
        have hne : cdot (n r) pStar - b r ≠ f pStar := by
          intro heq
          exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
        exact lt_of_le_of_ne hle hne
      let eps : ℝ := if hB : B.Nonempty then
          (B.inf' hB (fun r => (f pStar - (cdot (n r) pStar - b r)) / (|cdot (n r) v| + 1))) / 2
        else 1
      have heps_pos : 0 < eps := by
        dsimp only [eps]
        split_ifs with hB
        · have hinf : 0 < B.inf' hB
              (fun r => (f pStar - (cdot (n r) pStar - b r)) / (|cdot (n r) v| + 1)) := by
            rw [Finset.lt_inf'_iff]
            intro r hr
            have h1 := hB_lt r hr
            have h2 : 0 < |cdot (n r) v| + 1 := by positivity
            exact div_pos (by linarith) h2
          positivity
        · norm_num
      have hlt_all : f (pStar + (eps : ℂ) * v) < f pStar := by
        dsimp only [f]
        rw [Finset.sup'_lt_iff]
        intro r _
        rw [cdot_add_right, cdot_smul_right]
        by_cases hrA : r ∈ A
        · have heq := (Finset.mem_filter.mp hrA).2
          have hvr := hv r hrA
          nlinarith
        · have hrB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩
          have hB_ne : B.Nonempty := ⟨r, hrB⟩
          have heps_le : eps ≤
              ((f pStar - (cdot (n r) pStar - b r)) / (|cdot (n r) v| + 1)) / 2 := by
            dsimp only [eps]; rw [dif_pos hB_ne]
            have hinf := Finset.inf'_le
              (fun s => (f pStar - (cdot (n s) pStar - b s)) / (|cdot (n s) v| + 1)) hrB
            linarith
          have hgap : 0 < f pStar - (cdot (n r) pStar - b r) := by linarith [hB_lt r hrB]
          have hden : 0 < |cdot (n r) v| + 1 := by positivity
          have h1 : eps * cdot (n r) v ≤ eps * (|cdot (n r) v| + 1) := by
            have := le_abs_self (cdot (n r) v); nlinarith
          have h2 : eps * (|cdot (n r) v| + 1) ≤ (f pStar - (cdot (n r) pStar - b r)) / 2 := by
            have hmul := mul_le_mul_of_nonneg_right heps_le (le_of_lt hden)
            have hsimp : ((f pStar - (cdot (n r) pStar - b r)) / (|cdot (n r) v| + 1)) / 2 *
                (|cdot (n r) v| + 1) = (f pStar - (cdot (n r) pStar - b r)) / 2 := by
              field_simp [ne_of_gt hden]
            linarith
          linarith
      linarith [hglobal_min (pStar + (eps : ℂ) * v)]
    -- Helper: if 1 index from Δ₁ (resp. Δ₂) balances 1 or 2 from Δ₂ (resp. Δ₁), we get separation!
    have hsep_from_1_2 : ∀ (r₁ : Fin 6) (hr₁ : r₁.1 < 3) (w₁ : ℝ) (hw₁ : 0 < w₁)
        (r₂ r₃ : Fin 6) (hr₂ : ¬ r₂.1 < 3) (hr₃ : ¬ r₃.1 < 3)
        (w₂ w₃ : ℝ) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃),
        (w₁ : ℂ) * n r₁ + (w₂ : ℂ) * n r₂ + (w₃ : ℂ) * n r₃ = 0 →
        w₁ * b r₁ + w₂ * b r₂ + w₃ * b r₃ ≤ 0 →
        SideSeparates Δ₁ t₁ R₁ ⟨r₁.1, hr₁⟩ Δ₂ t₂ R₂ := by
      intro r₁ hr₁ w₁ hw₁ r₂ r₃ hr₂ hr₃ w₂ w₃ hw₂ hw₃ hsum_n hsum_b q
      have hq2 : cdot (n r₂) (placePt t₂ R₂ (Δ₂.v q)) ≤ b r₂ := by
        have h := Δ₂.vertex_le_side t₂ R₂ hR₂ ⟨r₂.1 - 3, by omega⟩ q
        simp only [n, b, hr₂, ↓reduceDIte, cdot_sub_right] at h ⊢; linarith
      have hq3 : cdot (n r₃) (placePt t₂ R₂ (Δ₂.v q)) ≤ b r₃ := by
        have h := Δ₂.vertex_le_side t₂ R₂ hR₂ ⟨r₃.1 - 3, by omega⟩ q
        simp only [n, b, hr₃, ↓reduceDIte, cdot_sub_right] at h ⊢; linarith
      have hdot0 : w₁ * cdot (n r₁) (placePt t₂ R₂ (Δ₂.v q)) +
          w₂ * cdot (n r₂) (placePt t₂ R₂ (Δ₂.v q)) +
          w₃ * cdot (n r₃) (placePt t₂ R₂ (Δ₂.v q)) = 0 := by
        have := congr_arg (fun z => cdot z (placePt t₂ R₂ (Δ₂.v q))) hsum_n
        rw [cdot_add_left, cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_smul_left] at this
        simpa [cdot] using this
      have hle : b r₁ ≤ cdot (n r₁) (placePt t₂ R₂ (Δ₂.v q)) := by nlinarith
      simpa [n, b, hr₁] using hle
    have hsep_from_2_1 : ∀ (r₁ : Fin 6) (hr₁ : ¬ r₁.1 < 3) (w₁ : ℝ) (hw₁ : 0 < w₁)
        (r₂ r₃ : Fin 6) (hr₂ : r₂.1 < 3) (hr₃ : r₃.1 < 3)
        (w₂ w₃ : ℝ) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃),
        (w₁ : ℂ) * n r₁ + (w₂ : ℂ) * n r₂ + (w₃ : ℂ) * n r₃ = 0 →
        w₁ * b r₁ + w₂ * b r₂ + w₃ * b r₃ ≤ 0 →
        SideSeparates Δ₂ t₂ R₂ ⟨r₁.1 - 3, by omega⟩ Δ₁ t₁ R₁ := by
      intro r₁ hr₁ w₁ hw₁ r₂ r₃ hr₂ hr₃ w₂ w₃ hw₂ hw₃ hsum_n hsum_b q
      have hq2 : cdot (n r₂) (placePt t₁ R₁ (Δ₁.v q)) ≤ b r₂ := by
        have h := Δ₁.vertex_le_side t₁ R₁ hR₁ ⟨r₂.1, hr₂⟩ q
        simp only [n, b, hr₂, ↓reduceDIte, cdot_sub_right] at h ⊢; linarith
      have hq3 : cdot (n r₃) (placePt t₁ R₁ (Δ₁.v q)) ≤ b r₃ := by
        have h := Δ₁.vertex_le_side t₁ R₁ hR₁ ⟨r₃.1, hr₃⟩ q
        simp only [n, b, hr₃, ↓reduceDIte, cdot_sub_right] at h ⊢; linarith
      have hdot0 : w₁ * cdot (n r₁) (placePt t₁ R₁ (Δ₁.v q)) +
          w₂ * cdot (n r₂) (placePt t₁ R₁ (Δ₁.v q)) +
          w₃ * cdot (n r₃) (placePt t₁ R₁ (Δ₁.v q)) = 0 := by
        have := congr_arg (fun z => cdot z (placePt t₁ R₁ (Δ₁.v q))) hsum_n
        rw [cdot_add_left, cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_smul_left] at this
        simpa [cdot] using this
      have hle : b r₁ ≤ cdot (n r₁) (placePt t₁ R₁ (Δ₁.v q)) := by nlinarith
      simpa [n, b, hr₁] using hle
    -- Neither Δ₁ nor Δ₂ alone can have a positive-weight combination with ∑ w_i n_i = 0, ∑ w_i b_i ≤ 0.
    have hnot_all_1 : ∀ (r₁ r₂ r₃ : Fin 6), r₁.1 < 3 → r₂.1 < 3 → r₃.1 < 3 →
        ∀ (w₁ w₂ w₃ : ℝ), 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → 0 < w₁ + w₂ + w₃ →
        (w₁ : ℂ) * n r₁ + (w₂ : ℂ) * n r₂ + (w₃ : ℂ) * n r₃ = 0 →
        w₁ * b r₁ + w₂ * b r₂ + w₃ * b r₃ ≤ 0 → False := by
      intro r₁ r₂ r₃ hr₁ hr₂ hr₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ hwpos hsn hsb
      let c₁ := (placePt t₁ R₁ (Δ₁.v 0) + placePt t₁ R₁ (Δ₁.v 1) + placePt t₁ R₁ (Δ₁.v 2)) / 3
      have hc₁ := Δ₁.centroid_mem_openInterior t₁ R₁ hR₁
      have hlt : ∀ r : Fin 6, r.1 < 3 → cdot (n r) c₁ < b r := by
        intro r hr; have := hc₁ ⟨r.1, hr⟩
        simp only [n, b, hr, ↓reduceDIte, cdot_sub_right] at this ⊢; linarith
      have hd0 : w₁ * cdot (n r₁) c₁ + w₂ * cdot (n r₂) c₁ + w₃ * cdot (n r₃) c₁ = 0 := by
        have := congr_arg (fun z => cdot z c₁) hsn
        rw [cdot_add_left, cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_smul_left] at this
        simpa [cdot] using this
      have h1 := hlt r₁ hr₁; have h2 := hlt r₂ hr₂; have h3 := hlt r₃ hr₃
      rcases lt_or_eq_of_le hw₁ with h | h
      · nlinarith
      · rcases lt_or_eq_of_le hw₂ with h' | h'
        · nlinarith
        · nlinarith
    have hnot_all_2 : ∀ (r₁ r₂ r₃ : Fin 6), ¬ r₁.1 < 3 → ¬ r₂.1 < 3 → ¬ r₃.1 < 3 →
        ∀ (w₁ w₂ w₃ : ℝ), 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → 0 < w₁ + w₂ + w₃ →
        (w₁ : ℂ) * n r₁ + (w₂ : ℂ) * n r₂ + (w₃ : ℂ) * n r₃ = 0 →
        w₁ * b r₁ + w₂ * b r₂ + w₃ * b r₃ ≤ 0 → False := by
      intro r₁ r₂ r₃ hr₁ hr₂ hr₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ hwpos hsn hsb
      let c₂ := (placePt t₂ R₂ (Δ₂.v 0) + placePt t₂ R₂ (Δ₂.v 1) + placePt t₂ R₂ (Δ₂.v 2)) / 3
      have hc₂ := Δ₂.centroid_mem_openInterior t₂ R₂ hR₂
      have hlt : ∀ r : Fin 6, ¬ r.1 < 3 → cdot (n r) c₂ < b r := by
        intro r hr; have := hc₂ ⟨r.1 - 3, by omega⟩
        simp only [n, b, hr, ↓reduceDIte, cdot_sub_right] at this ⊢; linarith
      have hd0 : w₁ * cdot (n r₁) c₂ + w₂ * cdot (n r₂) c₂ + w₃ * cdot (n r₃) c₂ = 0 := by
        have := congr_arg (fun z => cdot z c₂) hsn
        rw [cdot_add_left, cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_smul_left] at this
        simpa [cdot] using this
      have h1 := hlt r₁ hr₁; have h2 := hlt r₂ hr₂; have h3 := hlt r₃ hr₃
      rcases lt_or_eq_of_le hw₁ with h | h
      · nlinarith
      · rcases lt_or_eq_of_le hw₂ with h' | h'
        · nlinarith
        · nlinarith
    -- Apply 2D Gordan's Lemma to A!
    rcases gordan_2d A hA_ne n (fun r _ => hn_ne r) hno_desc with
      ⟨r₁, hr₁, r₂, hr₂, w₁, w₂, hw₁, hw₂, hsn⟩ |
      ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, w₁, w₂, w₃, hw₁, hw₂, hw₃, hsn⟩
    · have hb_le : w₁ * b r₁ + w₂ * b r₂ ≤ 0 := by
        have heq1 := (Finset.mem_filter.mp hr₁).2
        have heq2 := (Finset.mem_filter.mp hr₂).2
        have hd0 : w₁ * cdot (n r₁) pStar + w₂ * cdot (n r₂) pStar = 0 := by
          have := congr_arg (fun z => cdot z pStar) hsn
          rw [cdot_add_left, cdot_smul_left, cdot_smul_left] at this
          simpa [cdot] using this
        nlinarith
      by_cases h1 : r₁.1 < 3 <;> by_cases h2 : r₂.1 < 3
      · exfalso; exact hnot_all_1 r₁ r₂ r₂ h1 h2 h2 w₁ w₂ 0 (le_of_lt hw₁) (le_of_lt hw₂) le_rfl
          (by linarith) (by simpa using hsn) (by linarith)
      · left; exact ⟨⟨r₁.1, h1⟩, hsep_from_1_2 r₁ h1 w₁ hw₁ r₂ r₂ h2 h2 w₂ 0 (le_of_lt hw₂) le_rfl
          (by simpa using hsn) (by linarith)⟩
      · left; exact ⟨⟨r₂.1, h2⟩, hsep_from_1_2 r₂ h2 w₂ hw₂ r₁ r₁ h1 h1 w₁ 0 (le_of_lt hw₁) le_rfl
          (by push_cast; linear_combination hsn) (by linarith)⟩
      · exfalso; exact hnot_all_2 r₁ r₂ r₂ h1 h2 h2 w₁ w₂ 0 (le_of_lt hw₁) (le_of_lt hw₂) le_rfl
          (by linarith) (by simpa using hsn) (by linarith)
    · have hb_le : w₁ * b r₁ + w₂ * b r₂ + w₃ * b r₃ ≤ 0 := by
        have heq1 := (Finset.mem_filter.mp hr₁).2
        have heq2 := (Finset.mem_filter.mp hr₂).2
        have heq3 := (Finset.mem_filter.mp hr₃).2
        have hd0 : w₁ * cdot (n r₁) pStar + w₂ * cdot (n r₂) pStar + w₃ * cdot (n r₃) pStar = 0 := by
          have := congr_arg (fun z => cdot z pStar) hsn
          rw [cdot_add_left, cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_smul_left] at this
          simpa [cdot] using this
        nlinarith
      by_cases h1 : r₁.1 < 3 <;> by_cases h2 : r₂.1 < 3 <;> by_cases h3 : r₃.1 < 3
      · exfalso; exact hnot_all_1 r₁ r₂ r₃ h1 h2 h3 w₁ w₂ w₃ (le_of_lt hw₁) (le_of_lt hw₂)
          (le_of_lt hw₃) (by linarith) hsn hb_le
      · right; exact ⟨⟨r₃.1 - 3, by omega⟩, hsep_from_2_1 r₃ h3 w₃ hw₃ r₁ r₂ h1 h2 w₁ w₂
          (le_of_lt hw₁) (le_of_lt hw₂) (by linear_combination hsn) (by linarith)⟩
      · right; exact ⟨⟨r₂.1 - 3, by omega⟩, hsep_from_2_1 r₂ h2 w₂ hw₂ r₁ r₃ h1 h3 w₁ w₃
          (le_of_lt hw₁) (le_of_lt hw₃) (by linear_combination hsn) (by linarith)⟩
      · left; exact ⟨⟨r₁.1, h1⟩, hsep_from_1_2 r₁ h1 w₁ hw₁ r₂ r₃ h2 h3 w₂ w₃
          (le_of_lt hw₂) (le_of_lt hw₃) hsn hb_le⟩
      · right; exact ⟨⟨r₁.1 - 3, by omega⟩, hsep_from_2_1 r₁ h1 w₁ hw₁ r₂ r₃ h2 h3 w₂ w₃
          (le_of_lt hw₂) (le_of_lt hw₃) hsn hb_le⟩
      · left; exact ⟨⟨r₂.1, h2⟩, hsep_from_1_2 r₂ h2 w₂ hw₂ r₁ r₃ h1 h3 w₁ w₃
          (le_of_lt hw₁) (le_of_lt hw₃) (by linear_combination hsn) (by linarith)⟩
      · left; exact ⟨⟨r₃.1, h3⟩, hsep_from_1_2 r₃ h3 w₃ hw₃ r₁ r₂ h1 h2 w₁ w₂
          (le_of_lt hw₁) (le_of_lt hw₂) (by linear_combination hsn) (by linarith)⟩
      · exfalso; exact hnot_all_2 r₁ r₂ r₃ h1 h2 h3 w₁ w₂ w₃ (le_of_lt hw₁) (le_of_lt hw₂)
          (le_of_lt hw₃) (by linarith) hsn hb_le
  · -- Separating side → disjoint open interiors (via barycentric coordinates).
    rintro (⟨k, hsep⟩ | ⟨k, hsep⟩)
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      rcases Δ₂.mem_openInterior_barycentric t₂ R₂ hR₂ hp2 with ⟨l, hl_pos, hl_sum, hp_eq⟩
      let g := -Complex.I * R₁ * (Δ₁.sideVec k).toComplex
      have hlt : cdot g p < cdot g (placePt t₁ R₁ (Δ₁.v k)) := by
        have h := hp1 k; rw [cdot_sub_right] at h; linarith
      have hge : cdot g (placePt t₁ R₁ (Δ₁.v k)) ≤ cdot g p := by
        rw [← hp_eq, cdot_add_right, cdot_add_right, cdot_smul_right, cdot_smul_right, cdot_smul_right]
        have h0 : cdot g (placePt t₁ R₁ (Δ₁.v k)) ≤ cdot g (placePt t₂ R₂ (Δ₂.v 0)) := hsep 0
        have h1 : cdot g (placePt t₁ R₁ (Δ₁.v k)) ≤ cdot g (placePt t₂ R₂ (Δ₂.v 1)) := hsep 1
        have h2 : cdot g (placePt t₁ R₁ (Δ₁.v k)) ≤ cdot g (placePt t₂ R₂ (Δ₂.v 2)) := hsep 2
        have hl0 := hl_pos 0; have hl1 := hl_pos 1; have hl2 := hl_pos 2
        have hm0 := mul_le_mul_of_nonneg_left h0 (le_of_lt hl0)
        have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hl1)
        have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hl2)
        have hsum_eq : (l 0 + l 1 + l 2) * cdot g (placePt t₁ R₁ (Δ₁.v k)) =
            cdot g (placePt t₁ R₁ (Δ₁.v k)) := by rw [hl_sum, one_mul]
        linarith
      linarith
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      rcases Δ₁.mem_openInterior_barycentric t₁ R₁ hR₁ hp1 with ⟨l, hl_pos, hl_sum, hp_eq⟩
      let g := -Complex.I * R₂ * (Δ₂.sideVec k).toComplex
      have hlt : cdot g p < cdot g (placePt t₂ R₂ (Δ₂.v k)) := by
        have h := hp2 k; rw [cdot_sub_right] at h; linarith
      have hge : cdot g (placePt t₂ R₂ (Δ₂.v k)) ≤ cdot g p := by
        rw [← hp_eq, cdot_add_right, cdot_add_right, cdot_smul_right, cdot_smul_right, cdot_smul_right]
        have h0 : cdot g (placePt t₂ R₂ (Δ₂.v k)) ≤ cdot g (placePt t₁ R₁ (Δ₁.v 0)) := hsep 0
        have h1 : cdot g (placePt t₂ R₂ (Δ₂.v k)) ≤ cdot g (placePt t₁ R₁ (Δ₁.v 1)) := hsep 1
        have h2 : cdot g (placePt t₂ R₂ (Δ₂.v k)) ≤ cdot g (placePt t₁ R₁ (Δ₁.v 2)) := hsep 2
        have hl0 := hl_pos 0; have hl1 := hl_pos 1; have hl2 := hl_pos 2
        have hm0 := mul_le_mul_of_nonneg_left h0 (le_of_lt hl0)
        have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hl1)
        have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hl2)
        have hsum_eq : (l 0 + l 1 + l 2) * cdot g (placePt t₂ R₂ (Δ₂.v k)) =
            cdot g (placePt t₂ R₂ (Δ₂.v k)) := by rw [hl_sum, one_mul]
        linarith
      linarith

/-- Finite-dimensional Polytope Vertex Theorem (used in Lemma 2.7(4)):
If a bounded polyhedron `Q = {x ∈ ℝ^d | A x ≥ b}` contains a point `x₀` with `c · x₀ > 0`,
then there exist `d` rows `I : Fin d → Fin K` with `(A.submatrix I id).det ≠ 0` such that
`x* = (A.submatrix I id)⁻¹ *ᵥ (b ∘ I)` lies in `Q` and satisfies `c · x* ≥ c · x₀ > 0`. -/
theorem bounded_polytope_has_basic_feasible_max {K d : ℕ}
    (A : Matrix (Fin K) (Fin d) ℝ) (b : Fin K → ℝ) (c : Fin d → ℝ)
    (hbdd : ∃ M : ℝ, ∀ x : Fin d → ℝ, (∀ i, b i ≤ (A.mulVec x) i) → ∀ j, |x j| ≤ M)
    {x₀ : Fin d → ℝ} (hx₀ : ∀ i, b i ≤ (A.mulVec x₀) i) :
    ∃ (I : Fin d → Fin K),
      (A.submatrix I id).det ≠ 0 ∧
      let xStar := (A.submatrix I id)⁻¹.mulVec (b ∘ I)
      (∀ i, b i ≤ (A.mulVec xStar) i) ∧
      dotProduct c x₀ ≤ dotProduct c xStar := by
  classical
  -- Active subspace spanned by the active rows at x.
  let activeSpan (x : Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ {v : Fin d → ℝ | ∃ i : Fin K, (A.mulVec x) i = b i ∧ v = A i}
  -- Strong induction on `k = d - finrank (activeSpan x)`.
  suffices hrec : ∀ (k : ℕ) (x : Fin d → ℝ),
      (∀ i, b i ≤ (A.mulVec x) i) →
      d - Module.finrank ℝ (activeSpan x) ≤ k →
      ∃ x' : Fin d → ℝ, (∀ i, b i ≤ (A.mulVec x') i) ∧
        dotProduct c x ≤ dotProduct c x' ∧
        Module.finrank ℝ (activeSpan x') = d by
    rcases hrec d x₀ hx₀ (Nat.sub_le d _) with ⟨xStar, hxStar, hc_le, hrank⟩
    -- activeSpan xStar = ⊤, so the active rows contain a basis of size d.
    have htop : activeSpan xStar = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
    let S : Set (Fin d → ℝ) := {v : Fin d → ℝ | ∃ i : Fin K, (A.mulVec xStar) i = b i ∧ v = A i}
    rcases exists_linearIndependent ℝ S with ⟨B, hB_sub, hB_span, hB_ind⟩
    have hB_top : Submodule.span ℝ B = ⊤ := by rw [hB_span]; exact htop
    have hB_fin : B.Finite := by
      have hS_fin : S.Finite := by
        refine (Set.finite_range A).subset ?_
        rintro v ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      exact hS_fin.subset hB_sub
    letI : Fintype B := hB_fin.fintype
    have hcard : Fintype.card B = d := by
      have h1 := finrank_span_eq_card hB_ind
      rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_top, finrank_top,
        Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin d ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    let I : Fin d → Fin K := fun j =>
      Classical.choose (hB_sub (e j).2)
    have hI_spec : ∀ j : Fin d, (A.mulVec xStar) (I j) = b (I j) ∧ (e j).1 = A (I j) :=
      fun j => Classical.choose_spec (hB_sub (e j).2)
    have hrows_ind : LinearIndependent ℝ (A.submatrix I id).row := by
      have hfun : (A.submatrix I id).row = (fun j : Fin d => (e j).1) := by
        funext j; exact (hI_spec j).2.symm
      rw [hfun]
      exact hB_ind.comp e e.injective
    have hdet : (A.submatrix I id).det ≠ 0 := by
      intro hdet0
      have hnot : ¬ LinearIndependent ℝ (A.submatrix I id).row := by
        rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
        rw [hdet0]; exact not_isUnit_zero
      exact hnot hrows_ind
    have hx_eq : (A.submatrix I id)⁻¹.mulVec (b ∘ I) = xStar := by
      have hmul : (A.submatrix I id).mulVec xStar = b ∘ I := by
        funext j
        change (A.mulVec xStar) (I j) = b (I j)
        exact (hI_spec j).1
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    refine ⟨I, hdet, ?_, ?_⟩
    · rw [hx_eq]; exact hxStar
    · rw [hx_eq]; exact hc_le
  -- Prove hrec by induction on k.
  intro k
  induction k with
  | zero =>
    intro x hx hle
    have hle_d : Module.finrank ℝ (activeSpan x) ≤ d := by
      calc Module.finrank ℝ (activeSpan x) ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
        _ = d := Module.finrank_fin_fun ℝ
    exact ⟨x, hx, le_rfl, by omega⟩
  | succ k ih =>
    intro x hx hle
    have hle_d : Module.finrank ℝ (activeSpan x) ≤ d := by
      calc Module.finrank ℝ (activeSpan x) ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
        _ = d := Module.finrank_fin_fun ℝ
    by_cases hfull : Module.finrank ℝ (activeSpan x) = d
    · exact ⟨x, hx, le_rfl, hfull⟩
    -- Otherwise rank < d, so there exists a nonzero vector v orthogonal to all active rows.
    have hlt_d : Module.finrank ℝ (activeSpan x) < d := lt_of_le_of_ne hle_d hfull
    let activeIdx : Finset (Fin K) := Finset.univ.filter (fun i => (A.mulVec x) i = b i)
    -- Consider linear map L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) whose kernel is orthogonal to activeSpan x.
    -- Equivalently, use the orthogonal complement of activeSpan x via dotProduct!
    let L : (Fin d → ℝ) →ₗ[ℝ] (activeIdx → ℝ) := {
      toFun := fun v i => dotProduct (A i.1) v
      map_add' := fun v w => by funext i; simp [dotProduct_add]
      map_smul' := fun r v => by funext i; simp [dotProduct_smul]
    }
    -- The range of L has dimension ≤ finrank (activeSpan x) < d, so ker L is nontrivial!
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_pi] at hrn
      -- Show finrank (range L) ≤ finrank (activeSpan x) by dual / transpose:
      -- range L is the image of (Fin d → ℝ) under rows in activeIdx.
      -- Actually, simpler: factor L through (Fin d → ℝ) ⧸ (ker L) — no, bound finrank (range L)
      -- using the spanning set of transpose columns, or directly show `activeSpan x` has dual dim!
      -- Even simpler: let B be a basis of `activeSpan x` of size r < d.
      -- Define L' : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) by `v ↦ (fun j => dotProduct (B j) v)`.
      -- Then `ker L' ≤ ker L` and `finrank (range L') ≤ r < d`!
      let r := Module.finrank ℝ (activeSpan x)
      let B := Module.finBasis ℝ (activeSpan x)
      let L' : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) := {
        toFun := fun v j => dotProduct (B j).1 v
        map_add' := fun v w => by funext j; simp [dotProduct_add]
        map_smul' := fun s v => by funext j; simp [dotProduct_smul]
      }
      have hker_sub : LinearMap.ker L' ≤ LinearMap.ker L := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        funext i
        have hAi : A i.1 ∈ activeSpan x :=
          Submodule.subset_span ⟨i.1, (Finset.mem_filter.mp i.2).2, rfl⟩
        have hrepr := B.sum_repr ⟨A i.1, hAi⟩
        have hval : A i.1 = ∑ j : Fin r, (B.repr ⟨A i.1, hAi⟩ j) • (B j).1 := by
          have h1 : (⟨A i.1, hAi⟩ : activeSpan x) = ∑ j : Fin r, (B.repr ⟨A i.1, hAi⟩ j) • B j :=
            hrepr.symm
          exact (congr_arg Subtype.val h1).trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
        change dotProduct (A i.1) v = 0
        rw [hval, sum_dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        rw [smul_dotProduct]
        have hj : dotProduct (B j).1 v = 0 := congr_fun hv j
        rw [hj, smul_zero]
      have hrn' := LinearMap.finrank_range_add_finrank_ker L'
      rw [Module.finrank_fin_fun] at hrn'
      have hrg' : Module.finrank ℝ (LinearMap.range L') ≤ r := by
        calc Module.finrank ℝ (LinearMap.range L') ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
          _ = r := Module.finrank_fin_fun ℝ
      have hker'_pos : 0 < Module.finrank ℝ (LinearMap.ker L') := by omega
      exact lt_of_lt_of_le hker'_pos (Submodule.finrank_mono hker_sub)
    -- Pick a nonzero v₀ ∈ ker L.
    have hker_nt : ∃ v : Fin d → ℝ, v ∈ LinearMap.ker L ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : LinearMap.ker L = ⊥ := by
        ext v; simp only [Submodule.mem_bot]
        exact ⟨fun hv => h v hv, fun hv => hv ▸ Submodule.zero_mem _⟩
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    rcases hker_nt with ⟨v₀, hv₀_ker, hv₀_ne⟩
    -- Orient v so that c · v ≥ 0.
    let v : Fin d → ℝ := if 0 ≤ dotProduct c v₀ then v₀ else -v₀
    have hv_ne : v ≠ 0 := by dsimp only [v]; split_ifs <;> simp [hv₀_ne]
    have hv_c : 0 ≤ dotProduct c v := by
      dsimp only [v]; split_ifs with h
      · exact h
      · rw [dotProduct_neg]; linarith
    have hv_orth : ∀ i ∈ activeIdx, dotProduct (A i) v = 0 := by
      intro i hi
      have h0 : dotProduct (A i) v₀ = 0 := congr_fun (LinearMap.mem_ker.mp hv₀_ker) ⟨i, hi⟩
      dsimp only [v]; split_ifs
      · exact h0
      · rw [dotProduct_neg, h0, neg_zero]
    -- Since Q is bounded and v ≠ 0, some row i has (A i) · v < 0.
    let J : Finset (Fin K) := Finset.univ.filter (fun i => dotProduct (A i) v < 0)
    have hJ_ne : J.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hge : ∀ i : Fin K, 0 ≤ dotProduct (A i) v := by
        intro i; by_contra hlt; push Not at hlt
        have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      rcases hbdd with ⟨M, hM⟩
      have hv_ex : ∃ j : Fin d, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      rcases hv_ex with ⟨j0, hj0⟩
      let t : ℝ := (|M| + |x j0| + 1) / |v j0|
      have ht_pos : 0 < t := div_pos (by positivity) (abs_pos.mpr hj0)
      have hxt_mem : ∀ i, b i ≤ (A.mulVec (x + t • v)) i := by
        intro i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hAi : (A.mulVec v) i = dotProduct (A i) v := rfl
        rw [hAi]
        have := hge i
        have := hx i
        nlinarith
      have hbd := hM (x + t • v) hxt_mem j0
      have hgt : M < |(x + t • v) j0| := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : t * |v j0| = |M| + |x j0| + 1 := by
          dsimp only [t]; field_simp [ne_of_gt (abs_pos.mpr hj0)]
        have h2 : |t * v j0| = t * |v j0| := by rw [abs_mul, abs_of_pos ht_pos]
        have h3 : |t * v j0| - |x j0| ≤ |x j0 + t * v j0| := by
          have := abs_add_le (x j0 + t * v j0) (-x j0)
          simp only [add_neg_cancel_comm, abs_neg] at this
          linarith
        linarith [le_abs_self M]
      linarith
    -- Step along ray x + t • v until hitting the first constraint in J.
    rcases Finset.exists_min_image J (fun i => ((A.mulVec x) i - b i) / (-dotProduct (A i) v)) hJ_ne with
      ⟨i₀, hi₀_J, hi₀_min⟩
    have hi₀_neg : dotProduct (A i₀) v < 0 := (Finset.mem_filter.mp hi₀_J).2
    let tStar : ℝ := ((A.mulVec x) i₀ - b i₀) / (-dotProduct (A i₀) v)
    have htStar_nn : 0 ≤ tStar := div_nonneg (by linarith [hx i₀]) (by linarith)
    let x' : Fin d → ℝ := x + tStar • v
    have hx'_feas : ∀ i, b i ≤ (A.mulVec x') i := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change b i ≤ (A.mulVec x) i + tStar * dotProduct (A i) v
      by_cases hiJ : i ∈ J
      · have hneg : dotProduct (A i) v < 0 := (Finset.mem_filter.mp hiJ).2
        have hle_t := hi₀_min i hiJ
        have hmul := mul_le_mul_of_nonneg_right hle_t (show 0 ≤ -dotProduct (A i) v by linarith)
        have hsimp : ((A.mulVec x) i - b i) / (-dotProduct (A i) v) * (-dotProduct (A i) v) =
            (A.mulVec x) i - b i := div_mul_cancel₀ _ (by linarith)
        rw [hsimp] at hmul
        dsimp only [tStar]
        linarith
      · have hge : 0 ≤ dotProduct (A i) v := by
          by_contra hlt; push Not at hlt
          exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        nlinarith [hx i]
    have hx'_c : dotProduct c x ≤ dotProduct c x' := by
      simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
    have hx'_i0 : (A.mulVec x') i₀ = b i₀ := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (A.mulVec x) i₀ + tStar * dotProduct (A i₀) v = b i₀
      dsimp only [tStar]
      have hne : dotProduct (A i₀) v ≠ 0 := ne_of_lt hi₀_neg
      field_simp [hne]; ring
    have hsub_span : activeSpan x ≤ activeSpan x' := by
      apply Submodule.span_mono
      rintro w ⟨i, hi_eq, rfl⟩
      refine ⟨i, ?_, rfl⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (A.mulVec x) i + tStar * dotProduct (A i) v = b i
      rw [hi_eq, hv_orth i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩)]
      ring
    have hi0_not_mem : A i₀ ∉ activeSpan x := by
      intro hmem
      have horth_all : ∀ w ∈ activeSpan x, dotProduct w v = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, hi_eq, rfl⟩
          exact hv_orth i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩)
        · simp
        · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_dotProduct, hu₁, hu₂, add_zero]
        · intro s u _ hu; rw [smul_dotProduct, hu, smul_zero]
      linarith [horth_all (A i₀) hmem]
    have hstrict_span : activeSpan x < activeSpan x' :=
      lt_of_le_of_ne hsub_span fun heq =>
        hi0_not_mem (heq ▸ Submodule.subset_span ⟨i₀, hx'_i0, rfl⟩)
    have hrank_lt : Module.finrank ℝ (activeSpan x) < Module.finrank ℝ (activeSpan x') :=
      Submodule.finrank_lt_finrank_of_lt hstrict_span
    rcases ih x' hx'_feas (by omega) with ⟨xStar, hxStar, hc_le', hrank'⟩
    exact ⟨xStar, hxStar, le_trans hx'_c hc_le', hrank'⟩

/-! ## Section 4B: Translation Polytope, Lemma 2.7, Theorem 2.5, and Corollary 2.8 -/

/-- A pair of triangles belonging to two distinct pieces `i < j`. -/
structure TriPair (inst : NormalizedConnInstance) where
  i : Fin inst.n
  ti : Fin (inst.pieces i).triangles.length
  j : Fin inst.n
  tj : Fin (inst.pieces j).triangles.length
  hij : i < j

/-- Explicit list of all distinct-piece triangle pairs `(i < j)`. -/
def NormalizedConnInstance.triPairs (inst : NormalizedConnInstance) : List (TriPair inst) :=
  (List.finRange inst.n).flatMap fun i =>
    (List.finRange inst.n).flatMap fun j =>
      if h : i < j then
        (List.finRange (inst.pieces i).triangles.length).flatMap fun ti =>
          (List.finRange (inst.pieces j).triangles.length).map fun tj =>
            ⟨i, ti, j, tj, h⟩
      else []

lemma NormalizedConnInstance.mem_triPairs (inst : NormalizedConnInstance) (tp : TriPair inst) :
    tp ∈ inst.triPairs := by
  unfold triPairs
  rw [List.mem_flatMap]; refine ⟨tp.i, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨tp.j, List.mem_finRange _, ?_⟩
  rw [dif_pos tp.hij, List.mem_flatMap]; refine ⟨tp.ti, List.mem_finRange _, ?_⟩
  rw [List.mem_map]; exact ⟨tp.tj, List.mem_finRange _, rfl⟩

/-- Choice of separating sides (Definition 2.6): for each triangle pair in `inst.triPairs`,
selects `(owner : Bool, side : Fin 3)` (`false` = side of `Δ_i`, `true` = side of `Δ_j`). -/
abbrev ChoiceOfSides (inst : NormalizedConnInstance) :=
  Fin inst.triPairs.length → Bool × Fin 3

/-- Decode `x ∈ ℝ^{2n-1}` into piece translations `t : Fin n → ℂ` with `t_0 = 0`. -/
def vecToTrans (inst : NormalizedConnInstance) (x : Fin (2 * inst.n - 1) → ℝ) (i : Fin inst.n) : ℂ :=
  if h : i.1 = 0 then 0
  else ⟨x ⟨2 * (i.1 - 1), by omega⟩, x ⟨2 * (i.1 - 1) + 1, by omega⟩⟩

/-- Decode the margin coordinate `ζ = x_{2n-2}` from `x ∈ ℝ^{2n-1}`. -/
def vecToZeta (inst : NormalizedConnInstance) (x : Fin (2 * inst.n - 1) → ℝ) : ℝ :=
  x ⟨2 * inst.n - 2, by have := inst.hn; omega⟩

/-- Encode translations `t` (with `t_0 = 0`) and margin `ζ` into `ℝ^{2n-1}`. -/
def transZetaToVec (inst : NormalizedConnInstance) (t : Fin inst.n → ℂ) (ζ : ℝ) :
    Fin (2 * inst.n - 1) → ℝ :=
  fun k =>
    if h : k.1 = 2 * inst.n - 2 then ζ
    else
      let idx : Fin inst.n := ⟨k.1 / 2 + 1, by have := inst.hn; omega⟩
      if k.1 % 2 = 0 then (t idx).re else (t idx).im

lemma vecToTrans_root (inst : NormalizedConnInstance) (x : Fin (2 * inst.n - 1) → ℝ) :
    vecToTrans inst x ⟨0, inst.hn⟩ = 0 := by
  simp [vecToTrans]

lemma vecToZeta_transZetaToVec (inst : NormalizedConnInstance) (t : Fin inst.n → ℂ) (ζ : ℝ) :
    vecToZeta inst (transZetaToVec inst t ζ) = ζ := by
  simp [vecToZeta, transZetaToVec]

lemma vecToTrans_transZetaToVec (inst : NormalizedConnInstance) (t : Fin inst.n → ℂ)
    (ht0 : t ⟨0, inst.hn⟩ = 0) (ζ : ℝ) (i : Fin inst.n) :
    vecToTrans inst (transZetaToVec inst t ζ) i = t i := by
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, inst.hn⟩ := Fin.ext hi
    subst hi0; rw [vecToTrans_root, ht0]
  · simp only [vecToTrans, dif_neg hi, transZetaToVec]
    have h1 : 2 * (i.1 - 1) ≠ 2 * inst.n - 2 := by omega
    have h2 : 2 * (i.1 - 1) + 1 ≠ 2 * inst.n - 2 := by omega
    have hm1 : (2 * (i.1 - 1)) % 2 = 0 := by omega
    have hm2 : (2 * (i.1 - 1) + 1) % 2 ≠ 0 := by omega
    have hd1 : (⟨(2 * (i.1 - 1)) / 2 + 1, by have := inst.hn; omega⟩ : Fin inst.n) = i := by
      ext; dsimp only; omega
    have hd2 : (⟨(2 * (i.1 - 1) + 1) / 2 + 1, by have := inst.hn; omega⟩ : Fin inst.n) = i := by
      ext; dsimp only; omega
    simp only [h1, h2, ↓reduceDIte, hm1, hm2, ↓reduceIte, hd1, hd2]

/-- A single linear inequality row `a · x ≥ b · μ` with `a ∈ ℤ^{2n-1}` and `b ∈ ℚ^n`. -/
structure PolytopeRow (n : ℕ) where
  a : Fin (2 * n - 1) → ℤ
  b : Fin n → ℚ

/-- Helper: build the row for `g · p₁' - g · p₂' + cζ * ζ ≥ 0`, where `p₁` is a vertex of `P_i`
and `p₂` is a vertex of `P_j`, under alignment `z`. -/
def diffDotRow (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt)
    (j : Fin inst.n) (p₂ : GaussianInt) (cζ : ℤ) : PolytopeRow inst.n where
  a := fun k =>
    (if k.1 = 2 * inst.n - 2 then cζ else 0) +
    (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then g.re else 0) +
    (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then g.im else 0) -
    (if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) then g.re else 0) -
    (if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) + 1 then g.im else 0)
  b := fun m =>
    (if m = j then ((g.conj * z j * p₂).re : ℚ) / (z j).normSq else 0) -
    (if m = i then ((g.conj * z i * p₁).re : ℚ) / (z i).normSq else 0)

lemma diffDotRow_eval (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (hz : ∀ m, z m ≠ 0) (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt)
    (j : Fin inst.n) (p₂ : GaussianInt) (cζ : ℤ) (x : Fin (2 * inst.n - 1) → ℝ) :
    (∑ k : Fin (2 * inst.n - 1), ((diffDotRow inst z g i p₁ j p₂ cζ).a k : ℝ) * x k) -
    (∑ m : Fin inst.n, ((diffDotRow inst z g i p₁ j p₂ cζ).b m : ℝ) * ‖(z m).toComplex‖) =
      cdot g.toComplex (placePt (vecToTrans inst x i) (z i).unitRot p₁) -
      cdot g.toComplex (placePt (vecToTrans inst x j) (z j).unitRot p₂) +
      (cζ : ℝ) * vecToZeta inst x := by
  have hdot_t : ∀ m : Fin inst.n,
      (∑ k : Fin (2 * inst.n - 1),
        ((if m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) then (g.re : ℝ) else 0) +
         (if m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) + 1 then (g.im : ℝ) else 0)) * x k) =
      cdot g.toComplex (vecToTrans inst x m) := by
    intro m
    by_cases hm : m.1 = 0
    · simp [hm, vecToTrans, cdot]
    · simp only [hm, ne_eq, not_false_eq_true, true_and, add_mul, Finset.sum_add_distrib]
      have hk1 : (∑ k : Fin (2 * inst.n - 1), (if k.1 = 2 * (m.1 - 1) then (g.re : ℝ) else 0) * x k) =
          (g.re : ℝ) * x ⟨2 * (m.1 - 1), by omega⟩ := by
        rw [Finset.sum_eq_single ⟨2 * (m.1 - 1), by omega⟩]
        · simp
        · intro k _ hne; have : k.1 ≠ 2 * (m.1 - 1) := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hk2 : (∑ k : Fin (2 * inst.n - 1), (if k.1 = 2 * (m.1 - 1) + 1 then (g.im : ℝ) else 0) * x k) =
          (g.im : ℝ) * x ⟨2 * (m.1 - 1) + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨2 * (m.1 - 1) + 1, by omega⟩]
        · simp
        · intro k _ hne; have : k.1 ≠ 2 * (m.1 - 1) + 1 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hk1, hk2]
      simp [vecToTrans, hm, cdot]
  have hzeta : (∑ k : Fin (2 * inst.n - 1),
      (if k.1 = 2 * inst.n - 2 then (cζ : ℝ) else 0) * x k) = (cζ : ℝ) * vecToZeta inst x := by
    rw [Finset.sum_eq_single ⟨2 * inst.n - 2, by have := inst.hn; omega⟩]
    · simp [vecToZeta]
    · intro k _ hne; have : k.1 ≠ 2 * inst.n - 2 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA : (∑ k : Fin (2 * inst.n - 1), ((diffDotRow inst z g i p₁ j p₂ cζ).a k : ℝ) * x k) =
      (cζ : ℝ) * vecToZeta inst x +
      cdot g.toComplex (vecToTrans inst x i) -
      cdot g.toComplex (vecToTrans inst x j) := by
    have hsplit : ∀ k : Fin (2 * inst.n - 1),
        ((diffDotRow inst z g i p₁ j p₂ cζ).a k : ℝ) * x k =
        (if k.1 = 2 * inst.n - 2 then (cζ : ℝ) else 0) * x k +
        ((if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then (g.re : ℝ) else 0) +
         (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then (g.im : ℝ) else 0)) * x k -
        ((if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) then (g.re : ℝ) else 0) +
         (if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) + 1 then (g.im : ℝ) else 0)) * x k := by
      intro k
      simp only [diffDotRow]
      push_cast
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hzeta, hdot_t i, hdot_t j]
  have hB : (∑ m : Fin inst.n, ((diffDotRow inst z g i p₁ j p₂ cζ).b m : ℝ) * ‖(z m).toComplex‖) =
      (((g.conj * z j * p₂).re : ℚ) / ((z j).normSq : ℚ) : ℝ) * ‖(z j).toComplex‖ -
      (((g.conj * z i * p₁).re : ℚ) / ((z i).normSq : ℚ) : ℝ) * ‖(z i).toComplex‖ := by
    have hsplit : ∀ m : Fin inst.n,
        ((diffDotRow inst z g i p₁ j p₂ cζ).b m : ℝ) * ‖(z m).toComplex‖ =
        (if m = j then ((((g.conj * z j * p₂).re : ℚ) / ((z j).normSq : ℚ) : ℝ) * ‖(z j).toComplex‖) else 0) -
        (if m = i then ((((g.conj * z i * p₁).re : ℚ) / ((z i).normSq : ℚ) : ℝ) * ‖(z i).toComplex‖) else 0) := by
      intro m
      simp only [diffDotRow]
      split_ifs with h1 h2 <;> subst_vars <;> push_cast <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hA, hB]
  unfold placePt
  rw [cdot_placed_vertex g (z i) p₁ (hz i), cdot_placed_vertex g (z j) p₂ (hz j)]
  ring

/-- Margin row `ζ ≥ 0`. -/
def marginLowRow (inst : NormalizedConnInstance) : PolytopeRow inst.n where
  a := fun k => if k.1 = 2 * inst.n - 2 then 1 else 0
  b := fun _ => 0

/-- Margin row `-ζ ≥ -1 * μ 0` (i.e. `ζ ≤ 1`, using `|z_0| = 1`). -/
def marginHighRow (inst : NormalizedConnInstance) : PolytopeRow inst.n where
  a := fun k => if k.1 = 2 * inst.n - 2 then -1 else 0
  b := fun m => if m = ⟨0, inst.hn⟩ then -1 else 0

lemma marginLowRow_eval (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (x : Fin (2 * inst.n - 1) → ℝ) :
    (∑ k, ((marginLowRow inst).a k : ℝ) * x k) -
    (∑ m, ((marginLowRow inst).b m : ℝ) * ‖(z m).toComplex‖) = vecToZeta inst x := by
  simp only [marginLowRow, Rat.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single ⟨2 * inst.n - 2, by have := inst.hn; omega⟩]
  · simp [vecToZeta]
  · intro k _ hne; have : k.1 ≠ 2 * inst.n - 2 := fun h => hne (Fin.ext h); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma marginHighRow_eval (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (hz0 : z ⟨0, inst.hn⟩ = 1) (x : Fin (2 * inst.n - 1) → ℝ) :
    (∑ k, ((marginHighRow inst).a k : ℝ) * x k) -
    (∑ m, ((marginHighRow inst).b m : ℝ) * ‖(z m).toComplex‖) = 1 - vecToZeta inst x := by
  have hA : (∑ k : Fin (2 * inst.n - 1), ((marginHighRow inst).a k : ℝ) * x k) = -vecToZeta inst x := by
    simp only [marginHighRow]
    rw [Finset.sum_eq_single ⟨2 * inst.n - 2, by have := inst.hn; omega⟩]
    · simp [vecToZeta]
    · intro k _ hne; have : k.1 ≠ 2 * inst.n - 2 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : (∑ m : Fin inst.n, ((marginHighRow inst).b m : ℝ) * ‖(z m).toComplex‖) = -1 := by
    simp only [marginHighRow]
    rw [Finset.sum_eq_single ⟨0, inst.hn⟩]
    · simp [hz0, GaussianInt.toComplex_one]
    · intro m _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hA, hB]; ring

/-- All rows of the translation polytope `Q = {x : A x ≥ B μ}` (Definition 2.6). -/
def polytopeRows (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) : List (PolytopeRow inst.n) :=
  -- 1. Contacts: 4 rows per non-root piece j = 1, ..., n-1
  let contactRows : List (PolytopeRow inst.n) :=
    (List.finRange (inst.n - 1)).flatMap fun idx =>
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin inst.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ diffDotRow inst z gPerp i eP.a j eC.a 0,
        diffDotRow inst z gPerp j eC.a i eP.a 0,
        diffDotRow inst z gPar j eC.a i eP.a (-1),
        diffDotRow inst z gPar i eP.b j eC.b (-1) ]
  -- 2. Separation: 3 rows per triangle pair
  let sepRows : List (PolytopeRow inst.n) :=
    (List.finRange inst.triPairs.length).flatMap fun pIdx =>
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0
  -- 3. Margin: 2 rows
  contactRows ++ sepRows ++ [marginLowRow inst, marginHighRow inst]

/-- Exact row count `K = 4(n-1) + 3 |triPairs| + 2` (depends ONLY on `inst`). -/
def polytopeNumRows (inst : NormalizedConnInstance) : ℕ :=
  4 * (inst.n - 1) + 3 * inst.triPairs.length + 2

lemma polytopeNumRows_pos (inst : NormalizedConnInstance) : 1 ≤ polytopeNumRows inst := by
  unfold polytopeNumRows; omega

lemma polytopeRows_length (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) :
    (polytopeRows inst T z sides).length = polytopeNumRows inst := by
  unfold polytopeRows polytopeNumRows
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hc : ((List.finRange (inst.n - 1)).flatMap fun idx =>
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin inst.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ diffDotRow inst z gPerp i eP.a j eC.a 0,
        diffDotRow inst z gPerp j eC.a i eP.a 0,
        diffDotRow inst z gPar j eC.a i eP.a (-1),
        diffDotRow inst z gPar i eP.b j eC.b (-1) ]).length = 4 * (inst.n - 1) := by
    rw [List.length_flatMap]
    simp [List.map_const', mul_comm]
  have hs : ((List.finRange inst.triPairs.length).flatMap fun pIdx =>
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length =
      3 * inst.triPairs.length := by
    rw [List.length_flatMap]
    have hmap : ∀ pIdx : Fin inst.triPairs.length,
        (let tp := inst.triPairs.get pIdx
         let Δi := (inst.pieces tp.i).triangles.get tp.ti
         let Δj := (inst.pieces tp.j).triangles.get tp.tj
         let (owner, sideIdx) := sides pIdx
         if !owner then
           let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
           (List.finRange 3).map fun q =>
             diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
         else
           let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
           (List.finRange 3).map fun q =>
             diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length = 3 := by
      intro pIdx; dsimp only; split_ifs <;> simp
    simp only [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  rw [hc, hs]

/-- Integer matrix `A ∈ ℤ^{K × (2n-1)}` of the translation polytope (Definition 2.6). -/
def polytopeA (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) :
    Matrix (Fin (polytopeNumRows inst)) (Fin (2 * inst.n - 1)) ℤ :=
  fun r => ((polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩).a

/-- Rational matrix `B ∈ ℚ^{K × n}` of the translation polytope (Definition 2.6). -/
def polytopeB (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) :
    Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
  fun r => ((polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩).b

/-- Translation polytope `Q = {x ∈ ℝ^{2n-1} : A x ≥ B μ}` (Definition 2.6). -/
def TranslationPolytope (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) : Set (Fin (2 * inst.n - 1) → ℝ) :=
  {x | ∀ r : Fin (polytopeNumRows inst),
    ((polytopeB inst T z sides).map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z) r ≤
    ((polytopeA inst T z sides).map (Int.cast (R := ℝ))).mulVec x r}

lemma mem_translationPolytope_iff_rows (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst)
    (x : Fin (2 * inst.n - 1) → ℝ) :
    x ∈ TranslationPolytope inst T z sides ↔
      ∀ row ∈ polytopeRows inst T z sides,
        0 ≤ (∑ k : Fin (2 * inst.n - 1), (row.a k : ℝ) * x k) -
            (∑ m : Fin inst.n, (row.b m : ℝ) * ‖(z m).toComplex‖) := by
  constructor
  · intro hx row hrow
    rcases List.mem_iff_get.mp hrow with ⟨idx, rfl⟩
    have hr := hx ⟨idx.1, by rw [← polytopeRows_length inst T z sides]; exact idx.2⟩
    simp only [polytopeA, polytopeB, Matrix.mulVec, dotProduct, Matrix.map_apply,
      ContactTree.muVec] at hr
    linarith
  · intro hall r
    have hmem : (polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩ ∈
        polytopeRows inst T z sides := List.get_mem _ _
    have hr := hall _ hmem
    simp only [polytopeA, polytopeB, Matrix.mulVec, dotProduct, Matrix.map_apply,
      ContactTree.muVec]
    linarith

/-- Concrete constraint characterization of `x ∈ TranslationPolytope inst T z sides`. -/
lemma mem_translationPolytope_iff (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z) (sides : ChoiceOfSides inst)
    (x : Fin (2 * inst.n - 1) → ℝ) :
    x ∈ TranslationPolytope inst T z sides ↔
      (∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
        let i := T.parent j
        let eP := T.psiEdge j
        let eC := T.chiEdge j
        let gPar := (z i * eP.vec).toComplex
        let gPerp := (GaussianInt.I * z i * eP.vec).toComplex
        let a' := placePt (vecToTrans inst x i) (z i).unitRot eP.a
        let b' := placePt (vecToTrans inst x i) (z i).unitRot eP.b
        let c' := placePt (vecToTrans inst x j) (z j).unitRot eC.a
        let d' := placePt (vecToTrans inst x j) (z j).unitRot eC.b
        cdot gPerp a' = cdot gPerp c' ∧
        cdot gPar a' + vecToZeta inst x ≤ cdot gPar c' ∧
        cdot gPar d' + vecToZeta inst x ≤ cdot gPar b') ∧
      (∀ pIdx : Fin inst.triPairs.length,
        let tp := inst.triPairs.get pIdx
        let Δi := (inst.pieces tp.i).triangles.get tp.ti
        let Δj := (inst.pieces tp.j).triangles.get tp.tj
        let (owner, sideIdx) := sides pIdx
        if !owner then
          SideSeparates Δi (vecToTrans inst x tp.i) (z tp.i).unitRot sideIdx
            Δj (vecToTrans inst x tp.j) (z tp.j).unitRot
        else
          SideSeparates Δj (vecToTrans inst x tp.j) (z tp.j).unitRot sideIdx
            Δi (vecToTrans inst x tp.i) (z tp.i).unitRot) ∧
      0 ≤ vecToZeta inst x ∧ vecToZeta inst x ≤ 1 := by
  rw [mem_translationPolytope_iff_rows]
  -- Helper: relate Gaussian normal `-i * z * σ` to unit normal `-i * (z/|z|) * σ`.
  have hsep_scale : ∀ (i j : Fin inst.n) (Δi Δj : IntTriangle) (sideIdx : Fin 3),
      (∀ q : Fin 3,
        0 ≤ cdot (-GaussianInt.I * z i * Δi.sideVec sideIdx).toComplex
              (placePt (vecToTrans inst x j) (z j).unitRot (Δj.v q)) -
            cdot (-GaussianInt.I * z i * Δi.sideVec sideIdx).toComplex
              (placePt (vecToTrans inst x i) (z i).unitRot (Δi.v sideIdx))) ↔
      SideSeparates Δi (vecToTrans inst x i) (z i).unitRot sideIdx
        Δj (vecToTrans inst x j) (z j).unitRot := by
    intro i j Δi Δj sideIdx
    have hpos : 0 < ‖(z i).toComplex‖ := GaussianInt.norm_toComplex_pos _ (hz.1 i)
    have hnorm : (-GaussianInt.I * z i * Δi.sideVec sideIdx).toComplex =
        ((‖(z i).toComplex‖ : ℝ) : ℂ) *
          (-Complex.I * (z i).unitRot * (Δi.sideVec sideIdx).toComplex) := by
      simp only [GaussianInt.toComplex_mul, GaussianInt.toComplex_neg, GaussianInt.toComplex_I,
        GaussianInt.unitRot]
      have hne : (‖(z i).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      field_simp [hne]
    unfold SideSeparates
    constructor <;> intro h q <;> specialize h q <;>
      rw [hnorm, cdot_smul_left, cdot_smul_left] at * <;> nlinarith
  simp only [polytopeRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      let idx : Fin (inst.n - 1) := ⟨j.1 - 1, by omega⟩
      have hj_eq : (⟨idx.1 + 1, by omega⟩ : Fin inst.n) = j := by ext; simp [idx]; omega
      have hmem4 : ∀ row ∈
          [ diffDotRow inst z (GaussianInt.I * z (T.parent j) * (T.psiEdge j).vec) (T.parent j) (T.psiEdge j).a j (T.chiEdge j).a 0,
            diffDotRow inst z (GaussianInt.I * z (T.parent j) * (T.psiEdge j).vec) j (T.chiEdge j).a (T.parent j) (T.psiEdge j).a 0,
            diffDotRow inst z (z (T.parent j) * (T.psiEdge j).vec) j (T.chiEdge j).a (T.parent j) (T.psiEdge j).a (-1),
            diffDotRow inst z (z (T.parent j) * (T.psiEdge j).vec) (T.parent j) (T.psiEdge j).b j (T.chiEdge j).b (-1) ],
          0 ≤ (∑ k, (row.a k : ℝ) * x k) - (∑ m, (row.b m : ℝ) * ‖(z m).toComplex‖) := by
        intro row hrow
        apply hall row
        left; left
        rw [List.mem_flatMap]
        refine ⟨idx, List.mem_finRange _, ?_⟩
        simpa [hj_eq] using hrow
      have h1 := hmem4 _ (List.mem_cons_self ..)
      have h2 := hmem4 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := hmem4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := hmem4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      rw [diffDotRow_eval inst z hz.1] at h1 h2 h3 h4
      push_cast at h1 h2 h3 h4
      refine ⟨by linarith, by linarith, by linarith⟩
    · intro pIdx
      split_ifs with hown
      · rw [← hsep_scale]
        intro q
        have hr : 0 ≤ (∑ k, ((diffDotRow inst z (-GaussianInt.I * z (inst.triPairs.get pIdx).i *
              ((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).sideVec (sides pIdx).2)
              (inst.triPairs.get pIdx).j (((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).v q)
              (inst.triPairs.get pIdx).i (((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).v (sides pIdx).2) 0).a k : ℝ) * x k) -
            (∑ m, ((diffDotRow inst z (-GaussianInt.I * z (inst.triPairs.get pIdx).i *
              ((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).sideVec (sides pIdx).2)
              (inst.triPairs.get pIdx).j (((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).v q)
              (inst.triPairs.get pIdx).i (((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).v (sides pIdx).2) 0).b m : ℝ) * ‖(z m).toComplex‖) := by
          apply hall
          left; right
          rw [List.mem_flatMap]
          refine ⟨pIdx, List.mem_finRange _, ?_⟩
          simp only [hown, ↓reduceIte, List.mem_map]
          exact ⟨q, List.mem_finRange _, rfl⟩
        rw [diffDotRow_eval inst z hz.1] at hr
        simpa using hr
      · rw [← hsep_scale]
        intro q
        have hr : 0 ≤ (∑ k, ((diffDotRow inst z (-GaussianInt.I * z (inst.triPairs.get pIdx).j *
              ((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).sideVec (sides pIdx).2)
              (inst.triPairs.get pIdx).i (((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).v q)
              (inst.triPairs.get pIdx).j (((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).v (sides pIdx).2) 0).a k : ℝ) * x k) -
            (∑ m, ((diffDotRow inst z (-GaussianInt.I * z (inst.triPairs.get pIdx).j *
              ((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).sideVec (sides pIdx).2)
              (inst.triPairs.get pIdx).i (((inst.pieces (inst.triPairs.get pIdx).i).triangles.get (inst.triPairs.get pIdx).ti).v q)
              (inst.triPairs.get pIdx).j (((inst.pieces (inst.triPairs.get pIdx).j).triangles.get (inst.triPairs.get pIdx).tj).v (sides pIdx).2) 0).b m : ℝ) * ‖(z m).toComplex‖) := by
          apply hall
          left; right
          rw [List.mem_flatMap]
          refine ⟨pIdx, List.mem_finRange _, ?_⟩
          simp only [hown, Bool.false_eq_true, ↓reduceIte, List.mem_map]
          exact ⟨q, List.mem_finRange _, rfl⟩
        rw [diffDotRow_eval inst z hz.1] at hr
        simpa using hr
    · have hr := hall (marginLowRow inst) (Or.inr (Or.inl rfl))
      rw [marginLowRow_eval] at hr; exact hr
    · have hr := hall (marginHighRow inst) (Or.inr (Or.inr rfl))
      rw [marginHighRow_eval inst z hz.2.1] at hr; linarith
  · rintro ⟨hcont, hsep, hzl, hzh⟩ row hrow
    rcases hrow with (hrow | hrow) | rfl | rfl
    · rw [List.mem_flatMap] at hrow
      rcases hrow with ⟨idx, _, hrow⟩
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have hj : j ≠ ⟨0, inst.hn⟩ := fun h => by have := congr_arg Fin.val h; simp [j] at this
      rcases hcont j hj with ⟨hcol, hc1, hc2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl | rfl <;> rw [diffDotRow_eval inst z hz.1] <;>
        (try push_cast) <;> linarith
    · rw [List.mem_flatMap] at hrow
      rcases hrow with ⟨pIdx, _, hrow⟩
      have hsp := hsep pIdx
      split_ifs at hrow hsp with hown
      · rw [List.mem_map] at hrow
        rcases hrow with ⟨q, _, rfl⟩
        rw [diffDotRow_eval inst z hz.1]
        have := (hsep_scale _ _ _ _ _).mpr hsp q
        simpa using this
      · rw [List.mem_map] at hrow
        rcases hrow with ⟨q, _, rfl⟩
        rw [diffDotRow_eval inst z hz.1]
        have := (hsep_scale _ _ _ _ _).mpr hsp q
        simpa using this
    · rw [marginLowRow_eval]; exact hzl
    · rw [marginHighRow_eval inst z hz.2.1]; linarith

/-- Lemma 2.7(1): The translation polytope `Q` is bounded. -/
lemma lemma_2_7_bounded (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z) (sides : ChoiceOfSides inst) :
    ∃ M : ℝ, ∀ x ∈ TranslationPolytope inst T z sides, ∀ k : Fin (2 * inst.n - 1), |x k| ≤ M := by
  -- Prove by induction on T.depth j that ‖vecToTrans inst x j‖ is uniformly bounded.
  have hpiece_bd : ∀ (d : ℕ) (j : Fin inst.n), T.depth j ≤ d →
      ∃ M : ℝ, ∀ x ∈ TranslationPolytope inst T z sides, ‖vecToTrans inst x j‖ ≤ M := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj0 : j = ⟨0, inst.hn⟩ := by
        by_contra hne
        have := T.depth_parent_lt j hne
        omega
      subst hj0
      exact ⟨0, fun x _ => by rw [vecToTrans_root, norm_zero]⟩
    | succ d ih =>
      intro j hj
      by_cases hj0 : j = ⟨0, inst.hn⟩
      · subst hj0; exact ⟨0, fun x _ => by rw [vecToTrans_root, norm_zero]⟩
      have hlt := T.depth_parent_lt j hj0
      rcases ih (T.parent j) (by omega) with ⟨Mp, hMp⟩
      let i := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := (z i * eP.vec).toComplex
      let gPerp := (GaussianInt.I * z i * eP.vec).toComplex
      have hg_ne : gPar ≠ 0 := by
        dsimp only [gPar]
        rw [GaussianInt.toComplex_mul]
        exact mul_ne_zero ((GaussianInt.toComplex_ne_zero_iff _).mpr (hz.1 i))
          ((GaussianInt.toComplex_ne_zero_iff _).mpr eP.vec_ne_zero)
      have hg_sq_pos : 0 < ‖gPar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
      -- Fixed geometric constants independent of x.
      let C_const : ℝ :=
        ‖eP.a.toComplex‖ + ‖eP.b.toComplex‖ + ‖eC.a.toComplex‖ + ‖eC.b.toComplex‖ + 1
      let Mj : ℝ := (|Mp| + C_const) * 4 + 2
      refine ⟨Mj, fun x hx => ?_⟩
      have hx' := (mem_translationPolytope_iff inst T z hz sides x).mp hx
      rcases hx'.1 j hj0 with ⟨hcol, hc1, hc2⟩
      have hzl := hx'.2.2.1
      have hti : ‖vecToTrans inst x i‖ ≤ Mp := hMp x hx
      -- Express t_j via its projections onto the orthogonal basis (gPar, gPerp).
      have hPerp_eq : gPerp = Complex.I * gPar := by
        simp only [gPerp, gPar, GaussianInt.toComplex_mul, GaussianInt.toComplex_I]; ring
      have hpyth : ∀ w : ℂ, cdot gPar w ^ 2 + cdot gPerp w ^ 2 = ‖gPar‖ ^ 2 * ‖w‖ ^ 2 := by
        intro w
        rw [hPerp_eq, cdot_I_mul_left, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
          Complex.normSq_apply]
        unfold cdot ccross; ring
      -- Bound |cdot gPerp (t_j - t_i)| and |cdot gPar (t_j - t_i)|.
      have hdot_le : ∀ (u w : ℂ), |cdot u w| ≤ ‖u‖ * ‖w‖ := by
        intro u w
        have hcs : cdot u w ^ 2 + ccross u w ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          unfold cdot ccross; ring
        have hsq : cdot u w ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by nlinarith [sq_nonneg (ccross u w)]
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have hrot_i : ‖(z i).unitRot‖ = 1 := GaussianInt.norm_unitRot _ (hz.1 i)
      have hrot_j : ‖(z j).unitRot‖ = 1 := GaussianInt.norm_unitRot _ (hz.1 j)
      let tj := vecToTrans inst x j
      let ti := vecToTrans inst x i
      have hPerp_diff : cdot gPerp (tj - ti) =
          cdot gPerp ((z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex) := by
        simp only [placePt, cdot_add_right] at hcol
        rw [cdot_sub_right, cdot_sub_right]; linarith
      have hPerp_bd : |cdot gPerp (tj - ti)| ≤ ‖gPar‖ * C_const := by
        rw [hPerp_diff]
        have hgP : ‖gPerp‖ = ‖gPar‖ := by rw [hPerp_eq, norm_mul, Complex.norm_I, one_mul]
        have h1 := hdot_le gPerp ((z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex)
        rw [hgP] at h1
        have h2 : ‖(z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex‖ ≤ C_const := by
          calc ‖(z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex‖
              ≤ ‖(z i).unitRot * eP.a.toComplex‖ + ‖(z j).unitRot * eC.a.toComplex‖ := norm_sub_le _ _
            _ = ‖eP.a.toComplex‖ + ‖eC.a.toComplex‖ := by rw [norm_mul, norm_mul, hrot_i, hrot_j, one_mul, one_mul]
            _ ≤ C_const := by dsimp only [C_const]; linarith [norm_nonneg eP.b.toComplex, norm_nonneg eC.b.toComplex]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have hPar_lo : -‖gPar‖ * C_const ≤ cdot gPar (tj - ti) := by
        simp only [placePt, cdot_add_right] at hc1
        have h1 : cdot gPar ((z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex) ≤
            cdot gPar (tj - ti) := by rw [cdot_sub_right, cdot_sub_right]; linarith
        have h2 : |cdot gPar ((z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex)| ≤
            ‖gPar‖ * C_const := by
          refine le_trans (hdot_le _ _) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          calc ‖(z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex‖
              ≤ ‖(z i).unitRot * eP.a.toComplex‖ + ‖(z j).unitRot * eC.a.toComplex‖ := norm_sub_le _ _
            _ = ‖eP.a.toComplex‖ + ‖eC.a.toComplex‖ := by rw [norm_mul, norm_mul, hrot_i, hrot_j, one_mul, one_mul]
            _ ≤ C_const := by dsimp only [C_const]; linarith [norm_nonneg eP.b.toComplex, norm_nonneg eC.b.toComplex]
        linarith [neg_abs_le (cdot gPar ((z i).unitRot * eP.a.toComplex - (z j).unitRot * eC.a.toComplex))]
      have hPar_hi : cdot gPar (tj - ti) ≤ ‖gPar‖ * C_const := by
        simp only [placePt, cdot_add_right] at hc2
        have h1 : cdot gPar (tj - ti) ≤
            cdot gPar ((z i).unitRot * eP.b.toComplex - (z j).unitRot * eC.b.toComplex) := by
          rw [cdot_sub_right, cdot_sub_right]; linarith
        have h2 : |cdot gPar ((z i).unitRot * eP.b.toComplex - (z j).unitRot * eC.b.toComplex)| ≤
            ‖gPar‖ * C_const := by
          refine le_trans (hdot_le _ _) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          calc ‖(z i).unitRot * eP.b.toComplex - (z j).unitRot * eC.b.toComplex‖
              ≤ ‖(z i).unitRot * eP.b.toComplex‖ + ‖(z j).unitRot * eC.b.toComplex‖ := norm_sub_le _ _
            _ = ‖eP.b.toComplex‖ + ‖eC.b.toComplex‖ := by rw [norm_mul, norm_mul, hrot_i, hrot_j, one_mul, one_mul]
            _ ≤ C_const := by dsimp only [C_const]; linarith [norm_nonneg eP.a.toComplex, norm_nonneg eC.a.toComplex]
        linarith [le_abs_self (cdot gPar ((z i).unitRot * eP.b.toComplex - (z j).unitRot * eC.b.toComplex))]
      have hC_pos : 0 < C_const := by dsimp only [C_const]; positivity
      have hPar_bd : |cdot gPar (tj - ti)| ≤ ‖gPar‖ * C_const := abs_le.mpr ⟨by linarith, hPar_hi⟩
      have hdiff_sq : ‖tj - ti‖ ^ 2 ≤ (2 * C_const) ^ 2 := by
        have hp := hpyth (tj - ti)
        have h1 : cdot gPar (tj - ti) ^ 2 ≤ (‖gPar‖ * C_const) ^ 2 := by
          rw [← sq_abs (cdot gPar (tj - ti))]
          exact pow_le_pow_left₀ (abs_nonneg _) hPar_bd 2
        have h2 : cdot gPerp (tj - ti) ^ 2 ≤ (‖gPar‖ * C_const) ^ 2 := by
          rw [← sq_abs (cdot gPerp (tj - ti))]
          exact pow_le_pow_left₀ (abs_nonneg _) hPerp_bd 2
        have h3 : ‖gPar‖ ^ 2 * ‖tj - ti‖ ^ 2 ≤ ‖gPar‖ ^ 2 * (2 * C_const) ^ 2 := by nlinarith
        nlinarith
      have hdiff_le : ‖tj - ti‖ ≤ 2 * C_const := by
        have h1 := abs_le_of_sq_le_sq hdiff_sq (by positivity)
        rw [abs_of_nonneg (norm_nonneg _)] at h1; exact h1
      have htj_le : ‖tj‖ ≤ ‖ti‖ + ‖tj - ti‖ := by
        calc ‖tj‖ = ‖ti + (tj - ti)‖ := by ring_nf
          _ ≤ ‖ti‖ + ‖tj - ti‖ := norm_add_le _ _
      have hMp_le : Mp ≤ |Mp| := le_abs_self Mp
      dsimp only [Mj, tj, ti] at htj_le hdiff_le ⊢
      linarith [abs_nonneg Mp]
  -- Combine per-piece bounds into a single uniform bound on all coordinates of x.
  have hall_ex : ∀ i : Fin inst.n, ∃ M : ℝ, ∀ x ∈ TranslationPolytope inst T z sides,
      ‖vecToTrans inst x i‖ ≤ M := fun i => hpiece_bd (T.depth i) i le_rfl
  let Mfn (i : Fin inst.n) : ℝ := Classical.choose (hall_ex i)
  have hMfn : ∀ i x, x ∈ TranslationPolytope inst T z sides → ‖vecToTrans inst x i‖ ≤ Mfn i :=
    fun i => Classical.choose_spec (hall_ex i)
  let M : ℝ := (∑ i : Fin inst.n, |Mfn i|) + 1
  refine ⟨M, fun x hx k => ?_⟩
  by_cases hk : k.1 = 2 * inst.n - 2
  · have hkeq : k = ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ := Fin.ext hk
    rw [hkeq]
    have hx' := (mem_translationPolytope_iff inst T z hz sides x).mp hx
    have hzl : 0 ≤ x ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ := hx'.2.2.1
    have hzh : x ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ ≤ 1 := hx'.2.2.2
    rw [abs_of_nonneg hzl]
    have hsum_nn : 0 ≤ ∑ i : Fin inst.n, |Mfn i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [M]; linarith
  · let i : Fin inst.n := ⟨k.1 / 2 + 1, by have := inst.hn; omega⟩
    have hi_ne : i.1 ≠ 0 := by simp [i]
    have hbd_i : ‖vecToTrans inst x i‖ ≤ Mfn i := hMfn i x hx
    have hMfn_le : Mfn i ≤ M := by
      have h1 : |Mfn i| ≤ ∑ j : Fin inst.n, |Mfn j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (Mfn j)) (Finset.mem_univ i)
      dsimp only [M]; linarith [le_abs_self (Mfn i)]
    by_cases heven : k.1 % 2 = 0
    · have hk_eq : k = ⟨2 * (i.1 - 1), by omega⟩ := by ext; simp [i]; omega
      have hre : (vecToTrans inst x i).re = x k := by
        simp only [vecToTrans, dif_neg hi_ne]; congr 1; exact hk_eq.symm
      rw [← hre]
      exact le_trans (Complex.abs_re_le_norm _) (le_trans hbd_i hMfn_le)
    · have hk_eq : k = ⟨2 * (i.1 - 1) + 1, by omega⟩ := by ext; simp [i]; omega
      have him : (vecToTrans inst x i).im = x k := by
        simp only [vecToTrans, dif_neg hi_ne]; congr 1; exact hk_eq.symm
      rw [← him]
      exact le_trans (Complex.abs_im_le_norm _) (le_trans hbd_i hMfn_le)

/-- Lemma 2.7(2): If `Q` contains a point `x` with `ζ > 0`, then its translations with
rotations `ω_i = z_i / |z_i|` give a connected assembly. -/
lemma lemma_2_7_sound (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z) (sides : ChoiceOfSides inst)
    {x : Fin (2 * inst.n - 1) → ℝ} (hx : x ∈ TranslationPolytope inst T z sides)
    (hzeta : 0 < vecToZeta inst x) :
    IsConnectedAssembly inst
      ⟨vecToTrans inst x, fun i => (z i).unitRot, fun i => GaussianInt.norm_unitRot _ (hz.1 i)⟩ := by
  have hx' := (mem_translationPolytope_iff inst T z hz sides x).mp hx
  constructor
  · -- Pairwise interior-disjointness via Separating Axis Theorem!
    intro i j hij Δ₁ hΔ₁ Δ₂ hΔ₂
    rcases List.mem_iff_get.mp hΔ₁ with ⟨ti, rfl⟩
    rcases List.mem_iff_get.mp hΔ₂ with ⟨tj, rfl⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let tp : TriPair inst := ⟨i, ti, j, tj, hlt⟩
      rcases List.mem_iff_get.mp (inst.mem_triPairs tp) with ⟨pIdx, hpIdx⟩
      have hsp := hx'.2.1 pIdx
      rw [hpIdx] at hsp
      dsimp only [tp] at hsp
      rw [triangles_disjoint_iff_separated _ _ _ _ _ _
        (GaussianInt.norm_unitRot _ (hz.1 i)) (GaussianInt.norm_unitRot _ (hz.1 j))]
      split_ifs at hsp
      · exact Or.inl ⟨(sides pIdx).2, hsp⟩
      · exact Or.inr ⟨(sides pIdx).2, hsp⟩
    · let tp : TriPair inst := ⟨j, tj, i, ti, hgt⟩
      rcases List.mem_iff_get.mp (inst.mem_triPairs tp) with ⟨pIdx, hpIdx⟩
      have hsp := hx'.2.1 pIdx
      rw [hpIdx] at hsp
      dsimp only [tp] at hsp
      rw [triangles_disjoint_iff_separated _ _ _ _ _ _
        (GaussianInt.norm_unitRot _ (hz.1 i)) (GaussianInt.norm_unitRot _ (hz.1 j))]
      split_ifs at hsp
      · exact Or.inr ⟨(sides pIdx).2, hsp⟩
      · exact Or.inl ⟨(sides pIdx).2, hsp⟩
  · -- Connectedness along the contact tree T (by induction on T.depth i).
    have hreach : ∀ (d : ℕ) (j : Fin inst.n), T.depth j ≤ d →
        Relation.ReflTransGen
          (PiecesInContact inst ⟨vecToTrans inst x, fun i => (z i).unitRot,
            fun i => GaussianInt.norm_unitRot _ (hz.1 i)⟩)
          ⟨0, inst.hn⟩ j := by
      intro d
      induction d with
      | zero =>
        intro j hj
        have hj0 : j = ⟨0, inst.hn⟩ := by
          by_contra hne; have := T.depth_parent_lt j hne; omega
        subst hj0; exact .refl
      | succ d ih =>
        intro j hj
        by_cases hj0 : j = ⟨0, inst.hn⟩
        · subst hj0; exact .refl
        have hlt := T.depth_parent_lt j hj0
        have hp_reach := ih (T.parent j) (by omega)
        apply hp_reach.tail
        have hne : T.parent j ≠ j := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
        refine ⟨hne, T.psiEdge j, List.get_mem _ _, T.chiEdge j, List.get_mem _ _, ?_⟩
        -- Verify EdgesInContact from contact constraints + alignment!
        rcases hx'.1 j hj0 with ⟨hcol, hc1, hc2⟩
        rcases hz.2.2 j hj0 with ⟨lam, hlam, halign⟩
        have hzi_pos : 0 < ‖(z (T.parent j)).toComplex‖ :=
          GaussianInt.norm_toComplex_pos _ (hz.1 (T.parent j))
        have hzj_pos : 0 < ‖(z j).toComplex‖ := GaussianInt.norm_toComplex_pos _ (hz.1 j)
        have hzi_ne : (‖(z (T.parent j)).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzi_pos)
        have hzj_ne : (‖(z j).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzj_pos)
        have hgPar : (z (T.parent j) * (T.psiEdge j).vec).toComplex =
            ((‖(z (T.parent j)).toComplex‖ : ℝ) : ℂ) *
              ((z (T.parent j)).unitRot * (T.psiEdge j).vec.toComplex) := by
          simp only [GaussianInt.toComplex_mul, GaussianInt.unitRot]
          field_simp [hzi_ne]
        have hgPerp : (GaussianInt.I * z (T.parent j) * (T.psiEdge j).vec).toComplex =
            ((‖(z (T.parent j)).toComplex‖ : ℝ) : ℂ) *
              (Complex.I * ((z (T.parent j)).unitRot * (T.psiEdge j).vec.toComplex)) := by
          simp only [GaussianInt.toComplex_mul, GaussianInt.toComplex_I, GaussianInt.unitRot]
          field_simp [hzi_ne]
        refine ⟨⟨lam * ‖(z (T.parent j)).toComplex‖ / ‖(z j).toComplex‖, by positivity, ?_⟩, ?_, ?_, ?_⟩
        · dsimp only [GaussianInt.unitRot]
          push_cast
          calc (z j).toComplex / (‖(z j).toComplex‖ : ℂ) * (T.chiEdge j).vec.toComplex
              = ((z j).toComplex * (T.chiEdge j).vec.toComplex) / (‖(z j).toComplex‖ : ℂ) := by ring
            _ = (-(lam : ℂ) * ((z (T.parent j)).toComplex * (T.psiEdge j).vec.toComplex)) /
                  (‖(z j).toComplex‖ : ℂ) := by rw [halign]
            _ = -((lam : ℂ) * (‖(z (T.parent j)).toComplex‖ : ℂ) / (‖(z j).toComplex‖ : ℂ)) *
                  ((z (T.parent j)).toComplex / (‖(z (T.parent j)).toComplex‖ : ℂ) *
                    (T.psiEdge j).vec.toComplex) := by field_simp [hzi_ne, hzj_ne]
        · rw [hgPerp, cdot_smul_left, cdot_smul_left] at hcol
          exact mul_left_cancel₀ (ne_of_gt hzi_pos) hcol
        · rw [hgPar, cdot_smul_left, cdot_smul_left] at hc1
          nlinarith
        · rw [hgPar, cdot_smul_left, cdot_smul_left] at hc2
          nlinarith
    intro i; exact hreach (T.depth i) i le_rfl

/-- Lemma 2.7(3): If `(t, rotOfZ ∘ z)` is an interior-disjoint placement with tree contacts
along `T`, then for some `sides : ChoiceOfSides inst`, the translation polytope contains
a point with `ζ > 0`. -/
lemma lemma_2_7_complete (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z)
    (t : Fin inst.n → ℂ) (ht0 : t ⟨0, inst.hn⟩ = 0)
    (hdisj : InteriorDisjoint inst
      ⟨t, fun i => (z i).unitRot, fun i => GaussianInt.norm_unitRot _ (hz.1 i)⟩)
    (htree : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      EdgesInContact (t (T.parent j)) (z (T.parent j)).unitRot (t j) (z j).unitRot
        (T.psiEdge j) (T.chiEdge j)) :
    ∃ (sides : ChoiceOfSides inst) (x : Fin (2 * inst.n - 1) → ℝ),
      x ∈ TranslationPolytope inst T z sides ∧ 0 < vecToZeta inst x := by
  classical
  -- Choose a separating side for every triangle pair using the Separating Axis Theorem.
  have hsep_ex : ∀ pIdx : Fin inst.triPairs.length,
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      ∃ choice : Bool × Fin 3,
        if !choice.1 then
          SideSeparates Δi (t tp.i) (z tp.i).unitRot choice.2 Δj (t tp.j) (z tp.j).unitRot
        else
          SideSeparates Δj (t tp.j) (z tp.j).unitRot choice.2 Δi (t tp.i) (z tp.i).unitRot := by
    intro pIdx
    let tp := inst.triPairs.get pIdx
    have hdisj_tp := hdisj tp.i tp.j (ne_of_lt tp.hij)
      ((inst.pieces tp.i).triangles.get tp.ti) (List.get_mem _ _)
      ((inst.pieces tp.j).triangles.get tp.tj) (List.get_mem _ _)
    rw [triangles_disjoint_iff_separated _ _ _ _ _ _
      (GaussianInt.norm_unitRot _ (hz.1 tp.i)) (GaussianInt.norm_unitRot _ (hz.1 tp.j))] at hdisj_tp
    rcases hdisj_tp with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(false, k), by simpa [tp] using hk⟩
    · exact ⟨(true, k), by simpa [tp] using hk⟩
  let sides : ChoiceOfSides inst := fun pIdx => Classical.choose (hsep_ex pIdx)
  have hsides : ∀ pIdx : Fin inst.triPairs.length,
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      if !(sides pIdx).1 then
        SideSeparates Δi (t tp.i) (z tp.i).unitRot (sides pIdx).2 Δj (t tp.j) (z tp.j).unitRot
      else
        SideSeparates Δj (t tp.j) (z tp.j).unitRot (sides pIdx).2 Δi (t tp.i) (z tp.i).unitRot :=
    fun pIdx => Classical.choose_spec (hsep_ex pIdx)
  -- Compute the positive minimum slack ζ ∈ (0, 1] across all tree edges.
  let nonRoots : Finset (Fin inst.n) := Finset.univ.filter (fun j => j ≠ ⟨0, inst.hn⟩)
  let slack (j : Fin inst.n) : ℝ :=
    let i := T.parent j
    let eP := T.psiEdge j
    let eC := T.chiEdge j
    let gPar := (z i * eP.vec).toComplex
    min (cdot gPar (placePt (t j) (z j).unitRot eC.a) - cdot gPar (placePt (t i) (z i).unitRot eP.a))
        (cdot gPar (placePt (t i) (z i).unitRot eP.b) - cdot gPar (placePt (t j) (z j).unitRot eC.b))
  have hslack_pos : ∀ j ∈ nonRoots, 0 < slack j := by
    intro j hj
    have hj0 : j ≠ ⟨0, inst.hn⟩ := (Finset.mem_filter.mp hj).2
    rcases htree j hj0 with ⟨_, _, h1, h2⟩
    have hzi_pos : 0 < ‖(z (T.parent j)).toComplex‖ :=
      GaussianInt.norm_toComplex_pos _ (hz.1 (T.parent j))
    have hzi_ne : (‖(z (T.parent j)).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzi_pos)
    have hgPar : (z (T.parent j) * (T.psiEdge j).vec).toComplex =
        ((‖(z (T.parent j)).toComplex‖ : ℝ) : ℂ) *
          ((z (T.parent j)).unitRot * (T.psiEdge j).vec.toComplex) := by
      simp only [GaussianInt.toComplex_mul, GaussianInt.unitRot]
      field_simp [hzi_ne]
    dsimp only [slack]
    rw [hgPar, cdot_smul_left, cdot_smul_left, cdot_smul_left, cdot_smul_left, lt_min_iff]
    exact ⟨by nlinarith, by nlinarith⟩
  let ζ : ℝ := if hnr : nonRoots.Nonempty then min 1 (nonRoots.inf' hnr slack) else 1
  have hζ_pos : 0 < ζ := by
    dsimp only [ζ]
    split_ifs with hnr
    · rw [lt_min_iff]; exact ⟨by norm_num, (Finset.lt_inf'_iff _).mpr hslack_pos⟩
    · norm_num
  have hζ_le1 : ζ ≤ 1 := by
    dsimp only [ζ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  let x := transZetaToVec inst t ζ
  refine ⟨sides, x, ?_, by rw [vecToZeta_transZetaToVec]; exact hζ_pos⟩
  rw [mem_translationPolytope_iff inst T z hz sides x]
  have htx : ∀ i, vecToTrans inst x i = t i := vecToTrans_transZetaToVec inst t ht0 ζ
  have hzx : vecToZeta inst x = ζ := vecToZeta_transZetaToVec inst t ζ
  simp only [htx, hzx]
  refine ⟨?_, hsides, le_of_lt hζ_pos, hζ_le1⟩
  intro j hj
  have hj_mem : j ∈ nonRoots := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hnr : nonRoots.Nonempty := ⟨j, hj_mem⟩
  have hζ_le_slack : ζ ≤ slack j := by
    dsimp only [ζ]; rw [dif_pos hnr]
    exact le_trans (min_le_right _ _) (Finset.inf'_le slack hj_mem)
  rcases htree j hj with ⟨_, hcol, _, _⟩
  have hzi_pos : 0 < ‖(z (T.parent j)).toComplex‖ :=
    GaussianInt.norm_toComplex_pos _ (hz.1 (T.parent j))
  have hzi_ne : (‖(z (T.parent j)).toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzi_pos)
  have hgPerp : (GaussianInt.I * z (T.parent j) * (T.psiEdge j).vec).toComplex =
      ((‖(z (T.parent j)).toComplex‖ : ℝ) : ℂ) *
        (Complex.I * ((z (T.parent j)).unitRot * (T.psiEdge j).vec.toComplex)) := by
    simp only [GaussianInt.toComplex_mul, GaussianInt.toComplex_I, GaussianInt.unitRot]
    field_simp [hzi_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgPerp, cdot_smul_left, cdot_smul_left, hcol]
  · have := le_trans hζ_le_slack (min_le_left _ _); linarith
  · have := le_trans hζ_le_slack (min_le_right _ _); linarith

/-- Lemma 2.7(4): `Q` contains a point with `ζ > 0` iff some `2n - 1` rows `I` with
`A_I` nonsingular give `x^I = A_I⁻¹ B_I μ` satisfying `A x^I ≥ B μ` and `x^I_ζ > 0`. -/
theorem lemma_2_7_vertex_iff (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z) (sides : ChoiceOfSides inst) :
    (∃ x ∈ TranslationPolytope inst T z sides, 0 < vecToZeta inst x) ↔
      ∃ I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst),
        let A := polytopeA inst T z sides
        let B := polytopeB inst T z sides
        let AI := A.submatrix I id
        let BI := B.submatrix I id
        AI.det ≠ 0 ∧
        let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
          (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
        let xI : Fin (2 * inst.n - 1) → ℝ :=
          (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
        xI ∈ TranslationPolytope inst T z sides ∧ 0 < vecToZeta inst xI := by
  let A := polytopeA inst T z sides
  let B := polytopeB inst T z sides
  let AR : Matrix (Fin (polytopeNumRows inst)) (Fin (2 * inst.n - 1)) ℝ := A.map (Int.cast (R := ℝ))
  let BR : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℝ := B.map (Rat.cast (K := ℝ))
  let μ := ContactTree.muVec z
  let c : Fin (2 * inst.n - 1) → ℝ := fun k => if k = ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ then 1 else 0
  have hc_dot : ∀ x : Fin (2 * inst.n - 1) → ℝ, dotProduct c x = vecToZeta inst x := by
    intro x; simp only [dotProduct, c, vecToZeta]
    rw [Finset.sum_eq_single ⟨2 * inst.n - 2, by have := inst.hn; omega⟩]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rintro ⟨x₀, hx₀, hζ₀⟩
    have hbdd := lemma_2_7_bounded inst T z hz sides
    rcases bounded_polytope_has_basic_feasible_max AR (BR.mulVec μ) c hbdd hx₀ with
      ⟨I, hdetR, hfeas, hc_le⟩
    have hdetZ : (A.submatrix I id).det ≠ 0 := by
      intro h0
      apply hdetR
      have hmap : AR.submatrix I id = (Int.castRingHom ℝ).mapMatrix (A.submatrix I id) := rfl
      rw [hmap, ← RingHom.map_det, h0, map_zero]
    -- Show that the rational inverse mapped to ℝ equals the real inverse!
    have hdetQ : ((A.submatrix I id).map (Int.cast (R := ℚ))).det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix (A.submatrix I id)).det ≠ 0
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hdetZ
    have hinv_eq : (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) =
        (AR.submatrix I id)⁻¹ := by
      have h1 : (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) *
          (AR.submatrix I id) = 1 := by
        have hsub : AR.submatrix I id =
            ((A.submatrix I id).map (Int.cast (R := ℚ))).map (Rat.cast (K := ℝ)) := by
          ext i j; simp [AR]
        rw [hsub]
        have hmul_map : (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) *
            ((A.submatrix I id).map (Int.cast (R := ℚ))).map (Rat.cast (K := ℝ)) =
            (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ *
              (A.submatrix I id).map (Int.cast (R := ℚ))).map (Rat.cast (K := ℝ)) := by
          ext i j; simp [Matrix.mul_apply]
        rw [hmul_map, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ)]
        ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
      have h2 : (AR.submatrix I id) * (AR.submatrix I id)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetR)
      calc (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ))
          = (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) *
              ((AR.submatrix I id) * (AR.submatrix I id)⁻¹) := by rw [h2, Matrix.mul_one]
        _ = ((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) *
              (AR.submatrix I id)) * (AR.submatrix I id)⁻¹ := by rw [Matrix.mul_assoc]
        _ = (AR.submatrix I id)⁻¹ := by rw [h1, Matrix.one_mul]
    have hxI_eq : ((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map
        (Rat.cast (K := ℝ))).mulVec μ = (AR.submatrix I id)⁻¹.mulVec ((BR.mulVec μ) ∘ I) := by
      have hmul_map : ((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map
          (Rat.cast (K := ℝ))) =
          (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹).map (Rat.cast (K := ℝ)) *
            (B.submatrix I id).map (Rat.cast (K := ℝ)) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmul_map, hinv_eq, ← Matrix.mulVec_mulVec]
      congr 1
    refine ⟨I, hdetZ, ?_, ?_⟩
    · rw [hxI_eq]
      exact hfeas
    · rw [hxI_eq]
      rw [hc_dot, hc_dot] at hc_le
      linarith
  · rintro ⟨I, _, hmem, hζ⟩
    exact ⟨_, hmem, hζ⟩

/-- Theorem 2.5 (`thm:canonical`): Canonical assemblies.
If a normalized `CONN` instance has a connected assembly, it has one of the form
`P_i ↦ t_i + ω_i P_i`, where `ω_i` are the rotations of a contact tree `T` and every
coordinate of every `t_i` is a rational linear combination `r^T μ` of the lengths `|z_k|`. -/
theorem theorem_2_5_canonical_assembly (inst : NormalizedConnInstance) (hacc : ConnAccepted inst) :
    ∃ (T : ContactTree inst) (rx ry : Fin inst.n → Fin inst.n → ℚ),
      let μ := ContactTree.muVec T.stdZ
      let t : Fin inst.n → ℂ := fun i =>
        ⟨∑ k : Fin inst.n, (rx i k : ℝ) * μ k, ∑ k : Fin inst.n, (ry i k : ℝ) * μ k⟩
      IsConnectedAssembly inst
        ⟨t, fun i => (T.stdZ i).unitRot, fun i => GaussianInt.norm_unitRot _ (T.stdZ_ne_zero i)⟩ := by
  rcases lemma_2_4_rotations inst hacc with ⟨T, t0, ht0, ⟨hdisj, _⟩, htree⟩
  rcases lemma_2_7_complete inst T T.stdZ T.stdZ_aligns t0 ht0 hdisj htree with
    ⟨sides, x0, hx0, hζ0⟩
  rcases (lemma_2_7_vertex_iff inst T T.stdZ T.stdZ_aligns sides).mp ⟨x0, hx0, hζ0⟩ with
    ⟨I, _, hxI_mem, hxI_ζ⟩
  let A := polytopeA inst T T.stdZ sides
  let B := polytopeB inst T T.stdZ sides
  let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
    ((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id
  let rx : Fin inst.n → Fin inst.n → ℚ := fun i k =>
    if h : i.1 = 0 then 0 else M_rat ⟨2 * (i.1 - 1), by omega⟩ k
  let ry : Fin inst.n → Fin inst.n → ℚ := fun i k =>
    if h : i.1 = 0 then 0 else M_rat ⟨2 * (i.1 - 1) + 1, by omega⟩ k
  refine ⟨T, rx, ry, ?_⟩
  have hsound := lemma_2_7_sound inst T T.stdZ T.stdZ_aligns sides hxI_mem hxI_ζ
  have ht_eq : vecToTrans inst ((M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ)) =
      fun i => ⟨∑ k : Fin inst.n, (rx i k : ℝ) * ContactTree.muVec T.stdZ k,
                ∑ k : Fin inst.n, (ry i k : ℝ) * ContactTree.muVec T.stdZ k⟩ := by
    funext i
    by_cases hi : i.1 = 0
    · apply Complex.ext <;> simp [vecToTrans, rx, ry, hi]
    · apply Complex.ext <;>
        simp [vecToTrans, rx, ry, hi, Matrix.mulVec, dotProduct]
  simpa only [← ht_eq] using hsound

/-- Certificate of Corollary 2.8: a contact tree `T`, a choice of separating sides,
and `2n - 1` row indices `I`. -/
structure Certificate (inst : NormalizedConnInstance) where
  tree : ContactTree inst
  sides : ChoiceOfSides inst
  rows : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst)

/-- Verifier of Corollary 2.8: rejects (`none`) if `A_I` is singular,
otherwise returns the rational row vectors `r_1, ..., r_K ∈ ℚ^n` (rows of `A A_I⁻¹ B_I - B`)
and `r_* ∈ ℚ^n` (the `ζ`-row of `A_I⁻¹ B_I`). -/
noncomputable def evalCertificate (inst : NormalizedConnInstance) (c : Certificate inst) :
    Option ((Fin (polytopeNumRows inst) → Fin inst.n → ℚ) × (Fin inst.n → ℚ)) :=
  let A := polytopeA inst c.tree c.tree.stdZ c.sides
  let B := polytopeB inst c.tree c.tree.stdZ c.sides
  let AI := A.submatrix c.rows id
  if AI.det = 0 then none
  else
    let BI := B.submatrix c.rows id
    let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
      (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
    let R_weak : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
      A.map (Int.cast (R := ℚ)) * M_rat - B
    let rStar : Fin inst.n → ℚ := M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩
    some (fun ℓ => R_weak ℓ, rStar)

/-- Corollary 2.8 (`cor:tests`): Sign tests.
A normalized instance is accepted if and only if some certificate `c` is not rejected
by `evalCertificate` and satisfies `r_ℓ^T μ ≥ 0` (`1 ≤ ℓ ≤ K`) and `r_*^T μ > 0`. -/
theorem corollary_2_8_sign_tests (inst : NormalizedConnInstance) :
    ConnAccepted inst ↔
      ∃ (c : Certificate inst) (r : Fin (polytopeNumRows inst) → Fin inst.n → ℚ)
        (rStar : Fin inst.n → ℚ),
        evalCertificate inst c = some (r, rStar) ∧
        (∀ ℓ, 0 ≤ ∑ i : Fin inst.n, (r ℓ i : ℝ) * ContactTree.muVec c.tree.stdZ i) ∧
        0 < ∑ i : Fin inst.n, (rStar i : ℝ) * ContactTree.muVec c.tree.stdZ i := by
  constructor
  · intro hacc
    rcases lemma_2_4_rotations inst hacc with ⟨T, t0, ht0, ⟨hdisj, _⟩, htree⟩
    rcases lemma_2_7_complete inst T T.stdZ T.stdZ_aligns t0 ht0 hdisj htree with
      ⟨sides, x0, hx0, hζ0⟩
    rcases (lemma_2_7_vertex_iff inst T T.stdZ T.stdZ_aligns sides).mp ⟨x0, hx0, hζ0⟩ with
      ⟨I, hdet, hxI_mem, hxI_ζ⟩
    let c : Certificate inst := ⟨T, sides, I⟩
    let A := polytopeA inst T T.stdZ sides
    let B := polytopeB inst T T.stdZ sides
    let AI := A.submatrix I id
    let BI := B.submatrix I id
    let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
      (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
    let R_weak : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
      A.map (Int.cast (R := ℚ)) * M_rat - B
    let rStar : Fin inst.n → ℚ := M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩
    refine ⟨c, fun ℓ => R_weak ℓ, rStar, ?_, ?_, ?_⟩
    · simp only [evalCertificate, c, if_neg hdet]; rfl
    · intro ℓ
      have hℓ := hxI_mem ℓ
      have hrew : (∑ i : Fin inst.n, (R_weak ℓ i : ℝ) * ContactTree.muVec T.stdZ i) =
          ((A.map (Int.cast (R := ℝ))).mulVec
            ((M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ)) ℓ) -
          ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ) ℓ) := by
        have hmap : R_weak.map (Rat.cast (K := ℝ)) =
            A.map (Int.cast (R := ℝ)) * M_rat.map (Rat.cast (K := ℝ)) - B.map (Rat.cast (K := ℝ)) := by
          ext i j; simp [R_weak, Matrix.mul_apply]
        have h1 : (R_weak.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ) ℓ =
            ∑ i : Fin inst.n, (R_weak ℓ i : ℝ) * ContactTree.muVec T.stdZ i := rfl
        rw [← h1, hmap, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec]
      rw [hrew]; linarith
    · simpa [rStar, vecToZeta, Matrix.mulVec, dotProduct] using hxI_ζ
  · rintro ⟨c, r, rStar, heval, hweak, hstrict⟩
    dsimp only [evalCertificate] at heval
    by_cases hdet : ((polytopeA inst c.tree c.tree.stdZ c.sides).submatrix c.rows id).det = 0
    · rw [if_pos hdet] at heval; cases heval
    · rw [if_neg hdet] at heval
      injection heval with hp
      rcases Prod.mk.inj hp with ⟨hr_eq, hrStar_eq⟩
      subst hr_eq; subst hrStar_eq
      let A := polytopeA inst c.tree c.tree.stdZ c.sides
      let B := polytopeB inst c.tree c.tree.stdZ c.sides
      let AI := A.submatrix c.rows id
      let BI := B.submatrix c.rows id
      let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
        (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
      let xI : Fin (2 * inst.n - 1) → ℝ :=
        (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec c.tree.stdZ)
      have hxI_mem : xI ∈ TranslationPolytope inst c.tree c.tree.stdZ c.sides := by
        intro ℓ
        have hℓ := hweak ℓ
        have hmap : (A.map (Int.cast (R := ℚ)) * M_rat - B).map (Rat.cast (K := ℝ)) =
            A.map (Int.cast (R := ℝ)) * M_rat.map (Rat.cast (K := ℝ)) - B.map (Rat.cast (K := ℝ)) := by
          ext i j; simp [Matrix.mul_apply]
        have h1 : ((A.map (Int.cast (R := ℚ)) * M_rat - B).map (Rat.cast (K := ℝ))).mulVec
            (ContactTree.muVec c.tree.stdZ) ℓ =
            ∑ i : Fin inst.n, ((A.map (Int.cast (R := ℚ)) * M_rat - B) ℓ i : ℝ) *
              ContactTree.muVec c.tree.stdZ i := rfl
        rw [← h1, hmap, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec] at hℓ
        linarith
      have hxI_ζ : 0 < vecToZeta inst xI := by
        simpa [xI, vecToZeta, Matrix.mulVec, dotProduct] using hstrict
      exact ⟨_, lemma_2_7_sound inst c.tree c.tree.stdZ c.tree.stdZ_aligns c.sides hxI_mem hxI_ζ⟩

/-! ## Section 5A: Lengths of a Contact Tree (Lemma 2.9) -/

lemma NormalizedConnInstance.mem_allEdges (inst : NormalizedConnInstance) (i : Fin inst.n)
    (eIdx : Fin (inst.pieces i).edges.length) :
    (inst.pieces i).edges.get eIdx ∈ inst.allEdges :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.get_mem _ _⟩

/-- Global edge index `e ∈ Fin inst.numEdges` corresponding to local edge `(i, eIdx)`. -/
noncomputable def NormalizedConnInstance.globalEdgeIdx (inst : NormalizedConnInstance)
    (i : Fin inst.n) (eIdx : Fin (inst.pieces i).edges.length) : Fin inst.numEdges :=
  Classical.choose (List.mem_iff_get.mp (inst.mem_allEdges i eIdx))

lemma NormalizedConnInstance.allEdges_get_globalEdgeIdx (inst : NormalizedConnInstance)
    (i : Fin inst.n) (eIdx : Fin (inst.pieces i).edges.length) :
    inst.allEdges.get (inst.globalEdgeIdx i eIdx) = (inst.pieces i).edges.get eIdx :=
  Classical.choose_spec (List.mem_iff_get.mp (inst.mem_allEdges i eIdx))

lemma NormalizedConnInstance.edgeVec_len_globalEdgeIdx (inst : NormalizedConnInstance)
    (i : Fin inst.n) (eIdx : Fin (inst.pieces i).edges.length) :
    (inst.edgeVec (inst.globalEdgeIdx i eIdx)).len =
      ‖((inst.pieces i).edges.get eIdx).vec.toComplex‖ := by
  unfold edgeVec
  rw [allEdges_get_globalEdgeIdx, IntEdge.toIntVec2, GaussianInt.toIntVec2_len]

namespace ContactTree

variable {inst : NormalizedConnInstance}

/-- `N_{i, e}`: number of times global edge `e` occurs as `ψ` or `χ` on the tree path from `0` to `j`. -/
noncomputable def edgeCount (T : ContactTree inst) (j : Fin inst.n) (e : Fin inst.numEdges) : ℕ :=
  if h : j = ⟨0, inst.hn⟩ then 0
  else
    T.edgeCount (T.parent j) e +
    (if inst.globalEdgeIdx (T.parent j) (T.parentEdge j) = e then 1 else 0) +
    (if inst.globalEdgeIdx j (T.childEdge j) = e then 1 else 0)
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j h

lemma edgeCount_root (T : ContactTree inst) (e : Fin inst.numEdges) :
    T.edgeCount ⟨0, inst.hn⟩ e = 0 := by
  rw [edgeCount]; simp

lemma edgeCount_child (T : ContactTree inst) (j : Fin inst.n) (hj : j ≠ ⟨0, inst.hn⟩)
    (e : Fin inst.numEdges) :
    T.edgeCount j e =
      T.edgeCount (T.parent j) e +
      (if inst.globalEdgeIdx (T.parent j) (T.parentEdge j) = e then 1 else 0) +
      (if inst.globalEdgeIdx j (T.childEdge j) = e then 1 else 0) := by
  rw [edgeCount, dif_neg hj]

/-- Positive integer factor `κ_i = ∏_e |u_e|^{2 ⌊N_{i,e}/2⌋}` (Lemma 2.9). -/
noncomputable def kappa (T : ContactTree inst) (j : Fin inst.n) : ℕ :=
  ∏ e : Fin inst.numEdges, (inst.edgeVec e).normSq ^ (T.edgeCount j e / 2)

/-- Parity bit `α_{i, e} = (N_{i, e} mod 2 == 1)` (Lemma 2.9). -/
noncomputable def alpha (T : ContactTree inst) (j : Fin inst.n) (e : Fin inst.numEdges) : Bool :=
  (T.edgeCount j e % 2 == 1)

lemma kappa_pos (T : ContactTree inst) (j : Fin inst.n) : 0 < T.kappa j := by
  unfold kappa
  apply Finset.prod_pos
  intro e _
  exact pow_pos (IntVec2.normSq_pos _) _

lemma norm_stdZ_eq_prod_pow (T : ContactTree inst) (j : Fin inst.n) :
    ‖(T.stdZ j).toComplex‖ = ∏ e : Fin inst.numEdges, (inst.edgeVec e).len ^ (T.edgeCount j e) := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj
    simp [stdZ_root, edgeCount_root, GaussianInt.toComplex_one]
  · have hlt := T.depth_parent_lt j hj
    have ih := T.norm_stdZ_eq_prod_pow (T.parent j)
    rw [stdZ_child T j hj]
    simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_mul, GaussianInt.toComplex_conj,
      norm_neg, norm_mul, Complex.norm_conj]
    rw [ih]
    have hpsi : ‖(T.psiEdge j).vec.toComplex‖ =
        (inst.edgeVec (inst.globalEdgeIdx (T.parent j) (T.parentEdge j))).len :=
      (inst.edgeVec_len_globalEdgeIdx (T.parent j) (T.parentEdge j)).symm
    have hchi : ‖(T.chiEdge j).vec.toComplex‖ =
        (inst.edgeVec (inst.globalEdgeIdx j (T.childEdge j))).len :=
      (inst.edgeVec_len_globalEdgeIdx j (T.childEdge j)).symm
    rw [hpsi, hchi]
    have h1 : ∀ (ep : Fin inst.numEdges),
        (inst.edgeVec ep).len = ∏ e : Fin inst.numEdges, (inst.edgeVec e).len ^ (if ep = e then 1 else 0) := by
      intro ep
      rw [Finset.prod_eq_single ep]
      · simp
      · intro e _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs =>
      rw [h1 (inst.globalEdgeIdx (T.parent j) (T.parentEdge j)),
          h1 (inst.globalEdgeIdx j (T.childEdge j))]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [edgeCount_child T j hj e, pow_add, pow_add]
termination_by T.depth j

/-- Lemma 2.9 (`lem:lengths`): `|z_i| = κ_i * ∏_e |u_e|^{α_{i,e}}`. -/
theorem lemma_2_9_lengths (T : ContactTree inst) (j : Fin inst.n) :
    ‖(T.stdZ j).toComplex‖ =
      (T.kappa j : ℝ) * ∏ e : Fin inst.numEdges,
        if T.alpha j e then (inst.edgeVec e).len else 1 := by
  rw [T.norm_stdZ_eq_prod_pow j]
  unfold kappa alpha
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have hdiv : T.edgeCount j e = 2 * (T.edgeCount j e / 2) + T.edgeCount j e % 2 :=
    (Nat.div_add_mod _ 2).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul]
  have hsq : (inst.edgeVec e).len ^ 2 = ((inst.edgeVec e).normSq : ℝ) := by
    rw [IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsq, Nat.cast_pow]
  congr 1
  have hmod : T.edgeCount j e % 2 = 0 ∨ T.edgeCount j e % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

end ContactTree

/-! ## Section 5B: Length-Product Row Systems (Definition 2.10) & Encoding in PLL-ETR (Lemma 2.11) -/

/-- Definition 2.10: Length-product row system, extending `WeakRowSystem` with an optional
strict row `F_0(w) > 0`. -/
structure LengthProductRowSystem extends WeakRowSystem where
  strictRow : Option (List (RowTermSpec (circuit.numInputs + circuit.numGates) m coeffWidth))
  strictRowNonempty : ∀ ts, strictRow = some ts → ts.length ≥ 1

/-- Evaluate a list of row terms under witness `w`. -/
noncomputable def LengthProductRowSystem.evalTerms (S : LengthProductRowSystem)
    (w : Fin S.circuit.numInputs → Bool)
    (terms : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)) : ℝ :=
  let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
    S.circuit.evalWire w idx.1 idx.2
  (terms.map fun term =>
    let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
    let prod : ℝ := ∏ e : Fin S.m,
      if wireVal (term.alphaWires e) then (S.vecs e).len else 1
    (h : ℝ) * prod).sum

/-- Acceptance of a `LengthProductRowSystem` (Definition 2.10). -/
def LengthProductRowSystem.Accepted (S : LengthProductRowSystem) : Prop :=
  ∃ w : Fin S.circuit.numInputs → Bool,
    S.circuit.evalWire w S.accWire.1 S.accWire.2 = true ∧
    (∀ j : Fin S.k, 0 ≤ S.evalRow w j) ∧
    (∀ ts, S.strictRow = some ts → 0 < S.evalTerms w ts)

section Lemma_2_11

/-- Helper: sparse monomial `c * x_v`. -/
def smLinear {n : ℕ} (c : ℤ) (v : Fin n) : SparseMonomial n where
  coeff := c
  exps := fun i => if i = v then 1 else 0

/-- Helper: sparse monomial `c` (constant). -/
def smConst {n : ℕ} (c : ℤ) : SparseMonomial n where
  coeff := c
  exps := fun _ => 0

/-- Helper: sparse monomial `c * x_v^2`. -/
def smSq {n : ℕ} (c : ℤ) (v : Fin n) : SparseMonomial n where
  coeff := c
  exps := fun i => if i = v then 2 else 0

/-- Helper: sparse monomial `c * x_u * x_v`. -/
def smMul {n : ℕ} (c : ℤ) (u v : Fin n) : SparseMonomial n where
  coeff := c
  exps := fun i => (if i = u then 1 else 0) + (if i = v then 1 else 0)

lemma smConst_eval {n : ℕ} (c : ℤ) (x : Fin n → ℝ) :
    (smConst c).eval x = (c : ℝ) := by
  simp [SparseMonomial.eval, smConst]

lemma smLinear_eval {n : ℕ} (c : ℤ) (v : Fin n) (x : Fin n → ℝ) :
    (smLinear c v).eval x = (c : ℝ) * x v := by
  simp only [SparseMonomial.eval, smLinear]
  rw [Finset.prod_eq_single v]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma smSq_eval {n : ℕ} (c : ℤ) (v : Fin n) (x : Fin n → ℝ) :
    (smSq c v).eval x = (c : ℝ) * (x v) ^ 2 := by
  simp only [SparseMonomial.eval, smSq]
  rw [Finset.prod_eq_single v]
  · simp
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma smMul_eval {n : ℕ} (c : ℤ) (u v : Fin n) (x : Fin n → ℝ) :
    (smMul c u v).eval x = (c : ℝ) * (x u * x v) := by
  simp only [SparseMonomial.eval, smMul, pow_add, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin n, x i ^ if i = u then 1 else 0) = x u := by
    rw [Finset.prod_eq_single u] <;> simp +contextual
  have h2 : (∏ i : Fin n, x i ^ if i = v then 1 else 0) = x v := by
    rw [Finset.prod_eq_single v] <;> simp +contextual
  rw [h1, h2]

/-- Conjunction of a list of quantifier-free formulas. -/
private def QFFormula.bigAnd {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .const true
  | φ :: fs => .and φ (bigAnd fs)

private lemma QFFormula.eval_bigAnd {n : ℕ} (fs : List (QFFormula n)) (x : Fin n → ℝ) :
    (QFFormula.bigAnd fs).eval x ↔ ∀ φ ∈ fs, φ.eval x := by
  induction fs with
  | nil => simp [bigAnd, QFFormula.eval]
  | cons φ fs ih =>
    simp only [bigAnd, QFFormula.eval, ih, List.mem_cons, forall_eq_or_imp]

lemma SparsePoly.eval_append {n : ℕ} (p q : SparsePoly n) (x : Fin n → ℝ) :
    (p ++ q).eval x = p.eval x + q.eval x := by
  simp [SparsePoly.eval]

lemma SparsePoly.eval_flatMap {n : ℕ} {α : Type*} (l : List α) (f : α → SparsePoly n)
    (x : Fin n → ℝ) :
    SparsePoly.eval (l.flatMap f) x = (l.map fun a => (f a).eval x).sum := by
  induction l with
  | nil => simp [SparsePoly.eval]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [SparsePoly.eval_append, ih]

/-- Two's-complement affine identity (Section 2.4, `upper.tex` line 389):
if `s b = if bits b then 1 else -1`, then
`2 * twosComplement bits = ∑_{i < W-1} 2^i s_i - 2^{W-1} s_{W-1} - 1` (for `W ≥ 1`). -/
lemma two_mul_twosComplement_eq {W : ℕ} (hW : 1 ≤ W) (bits : Fin W → Bool) :
    (2 * twosComplement bits : ℝ) =
      (∑ i : Fin (W - 1), ((2 : ℤ) ^ i.1 : ℝ) * (if bits ⟨i.1, by omega⟩ then (1 : ℝ) else -1)) -
      ((2 : ℤ) ^ (W - 1) : ℝ) * (if bits ⟨W - 1, by omega⟩ then (1 : ℝ) else -1) - 1 := by
  have hW0 : W ≠ 0 := by omega
  unfold twosComplement
  rw [dif_neg hW0]
  push_cast
  have hgeom : (∑ i : Fin (W - 1), (2 : ℝ) ^ i.1) = (2 : ℝ) ^ (W - 1) - 1 := by
    have h := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (W - 1)
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i)]
    linarith
  have hsum : (∑ i : Fin (W - 1), (2 : ℝ) ^ i.1 * (if bits ⟨i.1, by omega⟩ then (1 : ℝ) else -1)) =
      2 * (∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℝ) ^ i.1 else 0) -
      (∑ i : Fin (W - 1), (2 : ℝ) ^ i.1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases bits ⟨i.1, by omega⟩
    · simp
    · simp; ring
  rw [hsum, hgeom]
  cases bits ⟨W - 1, by omega⟩ <;> (simp; ring)

/-- Variable layout for `rowSystemToPLLETR S`:
- `0 .. numWires - 1`: wire variables `s_w ∈ {-1, 1}`,
- `numWires + w * S.m + e`: selector variables `y_{w, e} ∈ {1, |u_e|}`. -/
def rowSysNumVars (S : LengthProductRowSystem) : ℕ :=
  (S.circuit.numInputs + S.circuit.numGates) + (S.circuit.numInputs + S.circuit.numGates) * S.m

def rowSysWireVar (S : LengthProductRowSystem)
    (w : Fin (S.circuit.numInputs + S.circuit.numGates)) : Fin (rowSysNumVars S) :=
  ⟨w.1, by unfold rowSysNumVars; omega⟩

def rowSysSelVar (S : LengthProductRowSystem)
    (w : Fin (S.circuit.numInputs + S.circuit.numGates)) (e : Fin S.m) : Fin (rowSysNumVars S) :=
  ⟨(S.circuit.numInputs + S.circuit.numGates) + w.1 * S.m + e.1, by
    unfold rowSysNumVars
    have h1 : w.1 * S.m + e.1 < (w.1 + 1) * S.m := by
      rw [Nat.add_mul, one_mul]; omega
    have h2 : (w.1 + 1) * S.m ≤ (S.circuit.numInputs + S.circuit.numGates) * S.m :=
      Nat.mul_le_mul_right S.m w.2
    omega⟩

lemma rowSysWireVar_ne_selVar (S : LengthProductRowSystem) (w₁ w₂) (e) :
    rowSysWireVar S w₁ ≠ rowSysSelVar S w₂ e := by
  intro h; have := congr_arg Fin.val h; simp [rowSysWireVar, rowSysSelVar] at this; omega

lemma rowSysSelVar_inj (S : LengthProductRowSystem) {w₁ w₂} {e₁ e₂}
    (h : rowSysSelVar S w₁ e₁ = rowSysSelVar S w₂ e₂) : w₁ = w₂ ∧ e₁ = e₂ := by
  have hv := congr_arg Fin.val h
  simp only [rowSysSelVar] at hv
  have hmul : w₁.1 * S.m + e₁.1 = w₂.1 * S.m + e₂.1 := by omega
  have he : e₁.1 = e₂.1 := by
    have h1 := congr_arg (· % S.m) hmul
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt e₁.2, Nat.mod_eq_of_lt e₂.2] at h1
    exact h1
  have hw : w₁.1 = w₂.1 := by
    have hm : 0 < S.m := S.hm
    have : w₁.1 * S.m = w₂.1 * S.m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm this
  exact ⟨Fin.ext hw, Fin.ext he⟩

/-- Sparse polynomial for one term `(2 h_t) * ∏_e y_{α_{t,e}, e}` scaled by `sgn ∈ {1, -1}`. -/
def encodeRowTermPoly (S : LengthProductRowSystem) (sgn : ℤ)
    (term : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) :
    SparsePoly (rowSysNumVars S) :=
  let baseExps : Fin (rowSysNumVars S) → ℕ := fun v =>
    ∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0
  if hW : S.coeffWidth = 0 then []
  else
    let lowMons : List (SparseMonomial (rowSysNumVars S)) :=
      (List.finRange (S.coeffWidth - 1)).map fun i =>
        let wVar := rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩)
        { coeff := sgn * (2 : ℤ) ^ i.1
          exps := fun v => baseExps v + (if v = wVar then 1 else 0) }
    let msbVar := rowSysWireVar S (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩)
    let msbMon : SparseMonomial (rowSysNumVars S) :=
      { coeff := -sgn * (2 : ℤ) ^ (S.coeffWidth - 1)
        exps := fun v => baseExps v + (if v = msbVar then 1 else 0) }
    let constMon : SparseMonomial (rowSysNumVars S) :=
      { coeff := -sgn
        exps := baseExps }
    lowMons ++ [msbMon, constMon]

lemma encodeRowTermPoly_eval (S : LengthProductRowSystem) (sgn : ℤ)
    (term : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)
    (x : Fin (rowSysNumVars S) → ℝ)
    (w : Fin S.circuit.numInputs → Bool)
    (hx_wire : ∀ idx : Fin (S.circuit.numInputs + S.circuit.numGates),
      x (rowSysWireVar S idx) = if S.circuit.evalWire w idx.1 idx.2 then 1 else -1)
    (hx_sel : ∀ (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) (e : Fin S.m),
      x (rowSysSelVar S idx e) =
        if S.circuit.evalWire w idx.1 idx.2 then (S.vecs e).len else 1) :
    (encodeRowTermPoly S sgn term).eval x =
      (sgn : ℝ) * (2 * (twosComplement (fun b =>
        S.circuit.evalWire w (term.coeffWires b).1 (term.coeffWires b).2) : ℝ)) *
      (∏ e : Fin S.m,
        if S.circuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2 then (S.vecs e).len else 1) := by
  let baseExps : Fin (rowSysNumVars S) → ℕ := fun v =>
    ∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0
  have hprod_base : (∏ v : Fin (rowSysNumVars S), (x v) ^ (baseExps v)) =
      ∏ e : Fin S.m,
        if S.circuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2 then (S.vecs e).len else 1 := by
    have hpow : ∀ v : Fin (rowSysNumVars S),
        (x v) ^ (baseExps v) =
          ∏ e : Fin S.m, (x v) ^ (if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) := by
      intro v; dsimp only [baseExps]; rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [hpow]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro e _
    rw [Finset.prod_eq_single (rowSysSelVar S (term.alphaWires e) e)]
    · simp [hx_sel]
    · intro v _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmon_prod : ∀ (c : ℤ) (wVar : Fin (rowSysNumVars S)),
      (SparseMonomial.mk c (fun v => baseExps v + if v = wVar then 1 else 0)).eval x =
        (c : ℝ) * x wVar * (∏ v : Fin (rowSysNumVars S), (x v) ^ (baseExps v)) := by
    intro c wVar
    simp only [SparseMonomial.eval, pow_add, Finset.prod_mul_distrib]
    have h1 : (∏ v : Fin (rowSysNumVars S), x v ^ if v = wVar then 1 else 0) = x wVar := by
      rw [Finset.prod_eq_single wVar] <;> simp +contextual
    rw [h1]; ring
  unfold encodeRowTermPoly
  split_ifs with hW
  · simp [SparsePoly.eval, twosComplement, hW]
  · have hW1 : 1 ≤ S.coeffWidth := by omega
    rw [SparsePoly.eval_append]
    simp only [SparsePoly.eval, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hlow : ((List.finRange (S.coeffWidth - 1)).map fun i =>
        (SparseMonomial.mk (sgn * (2 : ℤ) ^ i.1)
          (fun v => baseExps v + if v = rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩) then 1 else 0)).eval x).sum =
        (sgn : ℝ) * (∑ i : Fin (S.coeffWidth - 1),
          ((2 : ℤ) ^ i.1 : ℝ) * (if S.circuit.evalWire w (term.coeffWires ⟨i.1, by omega⟩).1
            (term.coeffWires ⟨i.1, by omega⟩).2 then (1 : ℝ) else -1)) *
          (∏ v : Fin (rowSysNumVars S), (x v) ^ (baseExps v)) := by
      rw [← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hmon_prod, hx_wire]
      push_cast; ring
    have hmsb := hmon_prod (-sgn * (2 : ℤ) ^ (S.coeffWidth - 1))
      (rowSysWireVar S (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩))
    rw [hx_wire] at hmsb
    have hconst : (SparseMonomial.mk (-sgn) baseExps).eval x =
        -(sgn : ℝ) * (∏ v : Fin (rowSysNumVars S), (x v) ^ (baseExps v)) := by
      simp [SparseMonomial.eval]
    rw [hlow, hmsb, hconst, hprod_base]
    rw [two_mul_twosComplement_eq hW1]
    push_cast; ring

/-- Lemma 2.11 (`lem:rows-to-plletr`): Explicit reduction from `LengthProductRowSystem` to
`PLLETRInstance` with listed pairs `(1, 0)` and `S.vecs 0, ..., S.vecs (m-1)`. -/
def rowSystemToPLLETR (S : LengthProductRowSystem) : PLLETRInstance where
  m := 1 + S.m
  pairs := fun idx =>
    if h : idx.1 = 0 then ⟨1, 0, Or.inl one_ne_zero⟩
    else S.vecs ⟨idx.1 - 1, by omega⟩
  n := rowSysNumVars S
  formula :=
    let W := S.circuit.numInputs + S.circuit.numGates
    -- 1. Every wire variable satisfies s_w^2 - 1 = 0
    let wireSignFs : List (QFFormula (rowSysNumVars S)) :=
      (List.finRange W).map fun w =>
        .atom (.eqZero [smSq 1 (rowSysWireVar S w), smConst (-1)])
    -- 2. Gate constraints
    let gateFs : List (QFFormula (rowSysNumVars S)) :=
      (List.finRange S.circuit.numGates).map fun k =>
        let outVar := rowSysWireVar S ⟨S.circuit.numInputs + k.1, by omega⟩
        match S.circuit.gates k with
        | .const b =>
          .atom (.eqZero [smLinear 1 outVar, smConst (if b then -1 else 1)])
        | .not src =>
          let sVar := rowSysWireVar S ⟨src.1, by omega⟩
          .atom (.eqZero [smLinear 1 outVar, smLinear 1 sVar])
        | .and s₁ s₂ =>
          let uVar := rowSysWireVar S ⟨s₁.1, by omega⟩
          let vVar := rowSysWireVar S ⟨s₂.1, by omega⟩
          .atom (.eqZero [smMul 1 uVar vVar, smLinear 1 uVar, smLinear 1 vVar,
            smLinear (-2) outVar, smConst (-1)])
    -- 3. Acceptance wire = 1
    let accF : QFFormula (rowSysNumVars S) :=
      .atom (.eqZero [smLinear 1 (rowSysWireVar S S.accWire), smConst (-1)])
    -- 4. Selector constraints: y_{w, e} ≥ 0 and 2 y_{w, e}^2 - (d_e + 1) - (d_e - 1) s_w = 0
    let selFs : List (QFFormula (rowSysNumVars S)) :=
      (List.finRange W).flatMap fun w =>
        (List.finRange S.m).flatMap fun e =>
          let d : ℤ := (S.vecs e).normSq
          let yV := rowSysSelVar S w e
          let sV := rowSysWireVar S w
          [ .atom (.geZero [smLinear 1 yV]),
            .atom (.eqZero [smSq 2 yV, smLinear (-(d - 1)) sV, smConst (-(d + 1))]) ]
    -- 5. Weak rows: ∑_t (2 h_{jt}) ∏_e y_{α, e} ≥ 0
    let weakRowFs : List (QFFormula (rowSysNumVars S)) :=
      (List.finRange S.k).map fun j =>
        .atom (.geZero ((S.rowTerms j).flatMap (encodeRowTermPoly S 1)))
    -- 6. Optional strict row: ¬( - ∑_t (2 h_{0t}) ∏_e y_{α, e} ≥ 0 )
    let strictRowFs : List (QFFormula (rowSysNumVars S)) :=
      match S.strictRow with
      | none => []
      | some ts => [.not (.atom (.geZero (ts.flatMap (encodeRowTermPoly S (-1)))))]
    QFFormula.bigAnd (wireSignFs ++ gateFs ++ [accF] ++ selFs ++ weakRowFs ++ strictRowFs)

lemma list_mul_sum (c : ℝ) (l : List ℝ) : c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

private lemma BoolCircuit.evalWire_gate (C : BoolCircuit) (w : Fin C.numInputs → Bool)
    (k : Fin C.numGates) :
    C.evalWire w (C.numInputs + k.1) (by omega) =
      match C.gates k with
      | .const b => b
      | .not src => !(C.evalWire w src.1 (by omega))
      | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega)) := by
  rw [BoolCircuit.evalWire, dif_neg (by omega)]
  have hgen : ∀ (k₁ k₂ : Fin C.numGates), k₁ = k₂ →
      (match C.gates k₁ with
        | .const b => b
        | .not src => !(C.evalWire w src.1 (by omega))
        | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega))) =
      (match C.gates k₂ with
        | .const b => b
        | .not src => !(C.evalWire w src.1 (by omega))
        | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega))) := by
    rintro k₁ _ rfl; rfl
  exact hgen _ k (by ext; dsimp only; omega)

/-- Lemma 2.11 (`lem:rows-to-plletr`): Acceptance equivalence
`PLLETR.Accepted (rowSystemToPLLETR S) ↔ S.Accepted`. -/
theorem lemma_2_11_rows_to_plletr (S : LengthProductRowSystem) :
    PLLETR.Accepted (rowSystemToPLLETR S) ↔ S.Accepted := by
  let X := rowSystemToPLLETR S
  have h1_dom : X.inDomain 1 := by
    refine ⟨⟨0, by simp [X, rowSystemToPLLETR]⟩, true, ?_⟩
    simp [X, rowSystemToPLLETR, IntVec2.len]
  have hm1_dom : X.inDomain (-1) := by
    refine ⟨⟨0, by simp [X, rowSystemToPLLETR]⟩, false, ?_⟩
    simp [X, rowSystemToPLLETR, IntVec2.len]
  have hvec_dom : ∀ e : Fin S.m, X.inDomain (S.vecs e).len := by
    intro e
    refine ⟨⟨e.1 + 1, by simp [X, rowSystemToPLLETR]; omega⟩, true, ?_⟩
    simp [X, rowSystemToPLLETR]
  constructor
  · -- (→) From a satisfying assignment x of X, extract witness w for S.
    rintro ⟨x, _, hform⟩
    change (rowSystemToPLLETR S).formula.eval x at hform
    simp only [rowSystemToPLLETR, QFFormula.eval_bigAnd, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hform
    -- Extract wire sign condition: x (wire w) ∈ {-1, 1}.
    have hwire_sq : ∀ w : Fin (S.circuit.numInputs + S.circuit.numGates),
        x (rowSysWireVar S w) ^ 2 = 1 := by
      intro w
      have hf := hform _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (List.mem_map.mpr ⟨w, List.mem_finRange _, rfl⟩))))))
      simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval] at hf
      push_cast at hf; linarith
    let w : Fin S.circuit.numInputs → Bool := fun i =>
      decide (x (rowSysWireVar S ⟨i.1, by omega⟩) = 1)
    -- Prove by strong induction on idx that x (wire idx) = if evalWire w idx then 1 else -1.
    have hwire_eval : ∀ (idx : ℕ) (hidx : idx < S.circuit.numInputs + S.circuit.numGates),
        x (rowSysWireVar S ⟨idx, hidx⟩) =
          if S.circuit.evalWire w idx hidx then 1 else -1 := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | _ idx ih =>
        intro hidx
        by_cases hlt : idx < S.circuit.numInputs
        · rw [BoolCircuit.evalWire, dif_pos hlt]
          have hsq := hwire_sq ⟨idx, hidx⟩
          have hpm : x (rowSysWireVar S ⟨idx, hidx⟩) = 1 ∨ x (rowSysWireVar S ⟨idx, hidx⟩) = -1 :=
            sq_eq_one_iff.mp hsq
          rcases hpm with h1 | hm1
          · simp [w, h1]
          · simp [w, hm1]
        · let k : Fin S.circuit.numGates := ⟨idx - S.circuit.numInputs, by omega⟩
          have hidx_eq : S.circuit.numInputs + k.1 = idx := by dsimp only [k]; omega
          have heval_eq : S.circuit.evalWire w idx hidx =
              S.circuit.evalWire w (S.circuit.numInputs + k.1) (by omega) := by
            congr 1; exact hidx_eq.symm
          rw [heval_eq, S.circuit.evalWire_gate w k]
          have hf := hform _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩))))))
          have hvar_eq : rowSysWireVar S ⟨S.circuit.numInputs + k.1, by omega⟩ =
              rowSysWireVar S ⟨idx, hidx⟩ := by congr 1; exact Fin.ext hidx_eq
          generalize hg : S.circuit.gates k = gate at hf ⊢
          cases gate with
          | const b =>
            simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, hvar_eq] at hf
            cases b <;> (simp at hf ⊢; linarith)
          | not src =>
            simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, smLinear_eval, hvar_eq] at hf
            have hsrc_lt : src.1 < idx := by have := src.2; dsimp only [k] at this; omega
            have hih := ih src.1 hsrc_lt (by omega)
            rw [hih] at hf
            cases hb : S.circuit.evalWire w src.1 (by omega) <;> (simp [hb] at hf ⊢; linarith)
          | and s₁ s₂ =>
            simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, smMul_eval, smLinear_eval, smConst_eval,
              hvar_eq] at hf
            have hs₁_lt : s₁.1 < idx := by have := s₁.2; dsimp only [k] at this; omega
            have hs₂_lt : s₂.1 < idx := by have := s₂.2; dsimp only [k] at this; omega
            have hih₁ := ih s₁.1 hs₁_lt (by omega)
            have hih₂ := ih s₂.1 hs₂_lt (by omega)
            rw [hih₁, hih₂] at hf
            cases hb₁ : S.circuit.evalWire w s₁.1 (by omega) <;>
              cases hb₂ : S.circuit.evalWire w s₂.1 (by omega) <;>
              (simp [hb₁, hb₂] at hf ⊢; linarith)
    -- Selector variables evaluate to 1 or |u_e|.
    have hsel_eval : ∀ (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) (e : Fin S.m),
        x (rowSysSelVar S idx e) =
          if S.circuit.evalWire w idx.1 idx.2 then (S.vecs e).len else 1 := by
      intro idx e
      have hmem_sel : ∀ φ ∈ [QFFormula.atom (.geZero [smLinear 1 (rowSysSelVar S idx e)]),
            QFFormula.atom (.eqZero [smSq 2 (rowSysSelVar S idx e),
              smLinear (-(((S.vecs e).normSq : ℤ) - 1)) (rowSysWireVar S idx),
              smConst (-(((S.vecs e).normSq : ℤ) + 1))])],
          φ.eval x := by
        intro φ hφ
        apply hform
        left; left; right
        rw [List.mem_flatMap]; refine ⟨idx, List.mem_finRange _, ?_⟩
        rw [List.mem_flatMap]; exact ⟨e, List.mem_finRange _, hφ⟩
      have hge := hmem_sel _ (List.mem_cons_self ..)
      have heq := hmem_sel _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smSq_eval, smConst_eval] at hge heq
      rw [hwire_eval idx.1 idx.2] at heq
      have hnn : 0 ≤ x (rowSysSelVar S idx e) := by push_cast at hge; linarith
      cases hb : S.circuit.evalWire w idx.1 idx.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        push_cast at heq
        have hsq1 : x (rowSysSelVar S idx e) ^ 2 = 1 := by linarith
        have := sq_eq_one_iff.mp hsq1
        rcases this with h1 | hm1
        · exact h1
        · linarith
      · simp only [hb, ↓reduceIte] at heq ⊢
        push_cast at heq
        have hsqd : x (rowSysSelVar S idx e) ^ 2 = ((S.vecs e).normSq : ℝ) := by linarith
        rw [IntVec2.len_eq_sqrt_normSq, ← hsqd, Real.sqrt_sq hnn]
    -- Acceptance wire = true.
    have hacc : S.circuit.evalWire w S.accWire.1 S.accWire.2 = true := by
      have hf := hform _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval] at hf
      rw [hwire_eval S.accWire.1 S.accWire.2] at hf
      cases hb : S.circuit.evalWire w S.accWire.1 S.accWire.2
      · simp [hb] at hf
      · rfl
    refine ⟨w, hacc, ?_, ?_⟩
    · intro j
      have hf := hform _ (Or.inl (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)))
      simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval_flatMap] at hf
      have heval : ((S.rowTerms j).map fun t => (encodeRowTermPoly S 1 t).eval x).sum =
          2 * S.evalRow w j := by
        unfold WeakRowSystem.evalRow
        rw [list_mul_sum, List.map_map]
        congr 1
        apply List.map_congr_left
        intro term _
        dsimp only [Function.comp_apply]
        rw [encodeRowTermPoly_eval S 1 term x w (fun idx => hwire_eval idx.1 idx.2) hsel_eval]
        push_cast; ring
      rw [heval] at hf; linarith
    · intro ts hts
      have hf := hform (.not (.atom (.geZero (ts.flatMap (encodeRowTermPoly S (-1))))))
        (Or.inr (by simp [hts]))
      simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval_flatMap] at hf
      have heval : (ts.map fun t => (encodeRowTermPoly S (-1) t).eval x).sum =
          -(2 * S.evalTerms w ts) := by
        unfold LengthProductRowSystem.evalTerms
        rw [show -(2 * (ts.map _).sum) = (-2 : ℝ) * (ts.map _).sum by ring,
          list_mul_sum, List.map_map]
        congr 1
        apply List.map_congr_left
        intro term _
        dsimp only [Function.comp_apply]
        rw [encodeRowTermPoly_eval S (-1) term x w (fun idx => hwire_eval idx.1 idx.2) hsel_eval]
        push_cast; ring
      rw [heval] at hf
      linarith
  · -- (←) From an accepting witness w of S, construct a satisfying assignment x of X.
    rintro ⟨w, hacc, hweak, hstrict⟩
    let W := S.circuit.numInputs + S.circuit.numGates
    let x : Fin (rowSysNumVars S) → ℝ := fun v =>
      if hv : v.1 < W then
        if S.circuit.evalWire w v.1 hv then 1 else -1
      else
        let rem := v.1 - W
        let wIdx : Fin W := ⟨rem / S.m, by
          have hv2 := v.2; unfold rowSysNumVars at hv2
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [rem, W]; omega)⟩
        let eIdx : Fin S.m := ⟨rem % S.m, Nat.mod_lt _ S.hm⟩
        if S.circuit.evalWire w wIdx.1 wIdx.2 then (S.vecs eIdx).len else 1
    have hx_wire : ∀ idx : Fin W,
        x (rowSysWireVar S idx) = if S.circuit.evalWire w idx.1 idx.2 then 1 else -1 := by
      intro idx; simp [x, rowSysWireVar, idx.2]
    have hx_sel : ∀ (idx : Fin W) (e : Fin S.m),
        x (rowSysSelVar S idx e) =
          if S.circuit.evalWire w idx.1 idx.2 then (S.vecs e).len else 1 := by
      intro idx e
      have hge : ¬ (W + idx.1 * S.m + e.1 < W) := by omega
      have hsub : W + idx.1 * S.m + e.1 - W = idx.1 * S.m + e.1 := by omega
      have hdiv : (W + idx.1 * S.m + e.1 - W) / S.m = idx.1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_div S.hm, Nat.div_eq_of_lt e.2, add_zero]
      have hmod : (W + idx.1 * S.m + e.1 - W) % S.m = e.1 := by
        rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt e.2]
      dsimp only [x, rowSysSelVar]
      rw [dif_neg hge]
      have hw_eval : ∀ hlt, S.circuit.evalWire w ((W + idx.1 * S.m + e.1 - W) / S.m) hlt =
          S.circuit.evalWire w idx.1 idx.2 := fun _ => by congr 1
      rw [hw_eval]
      have he_eq : (⟨(W + idx.1 * S.m + e.1 - W) % S.m, Nat.mod_lt _ S.hm⟩ : Fin S.m) = e :=
        Fin.ext hmod
      rw [he_eq]
    refine ⟨x, ?_, ?_⟩
    · intro v
      dsimp only [x]
      split_ifs with hv hb
      · exact h1_dom
      · exact hm1_dom
      · exact hvec_dom _
      · exact h1_dom
    · simp only [rowSystemToPLLETR, QFFormula.eval_bigAnd, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      intro φ hφ
      rcases hφ with ((((hφ | hφ) | rfl) | hφ) | hφ) | hφ
      · -- Wire sign constraints
        rw [List.mem_map] at hφ; rcases hφ with ⟨idx, _, rfl⟩
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, hx_wire]
        cases S.circuit.evalWire w idx.1 idx.2 <;> norm_num
      · -- Gate constraints
        rw [List.mem_map] at hφ; rcases hφ with ⟨k, _, rfl⟩
        have heval_k := S.circuit.evalWire_gate w k
        generalize hg : S.circuit.gates k = gate at heval_k ⊢
        cases gate with
        | const b =>
          simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, hx_wire, heval_k]
          cases b <;> norm_num
        | not src =>
          simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, smLinear_eval, hx_wire, heval_k]
          cases S.circuit.evalWire w src.1 (by omega) <;> norm_num
        | and s₁ s₂ =>
          simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, smMul_eval, smLinear_eval, smConst_eval,
            hx_wire, heval_k]
          cases S.circuit.evalWire w s₁.1 (by omega) <;>
            cases S.circuit.evalWire w s₂.1 (by omega) <;> norm_num
      · -- Acceptance wire
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, hx_wire, hacc]
        norm_num
      · -- Selector constraints
        rw [List.mem_flatMap] at hφ; rcases hφ with ⟨idx, _, hφ⟩
        rw [List.mem_flatMap] at hφ; rcases hφ with ⟨e, _, hφ⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl
        · simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, smLinear_eval, hx_sel]
          cases S.circuit.evalWire w idx.1 idx.2
          · norm_num
          · simp [IntVec2.len]
        · simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, smSq_eval, smLinear_eval, smConst_eval,
            hx_sel, hx_wire]
          cases S.circuit.evalWire w idx.1 idx.2
          · simp; ring
          · simp only [↓reduceIte]
            rw [IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
            push_cast; ring
      · -- Weak rows
        rw [List.mem_map] at hφ; rcases hφ with ⟨j, _, rfl⟩
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval_flatMap]
        have heval : ((S.rowTerms j).map fun t => (encodeRowTermPoly S 1 t).eval x).sum =
            2 * S.evalRow w j := by
          unfold WeakRowSystem.evalRow
          rw [list_mul_sum, List.map_map]
          congr 1; apply List.map_congr_left; intro term _
          dsimp only [Function.comp_apply]
          rw [encodeRowTermPoly_eval S 1 term x w hx_wire hx_sel]
          push_cast; ring
        rw [heval]; linarith [hweak j]
      · -- Strict row
        cases hsr : S.strictRow with
        | none => simp [hsr] at hφ
        | some ts =>
          simp only [hsr, List.mem_cons, List.not_mem_nil, or_false] at hφ
          subst hφ
          simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval_flatMap]
          have heval : (ts.map fun t => (encodeRowTermPoly S (-1) t).eval x).sum =
              -(2 * S.evalTerms w ts) := by
            unfold LengthProductRowSystem.evalTerms
            rw [show -(2 * (ts.map _).sum) = (-2 : ℝ) * (ts.map _).sum by ring,
              list_mul_sum, List.map_map]
            congr 1; apply List.map_congr_left; intro term _
            dsimp only [Function.comp_apply]
            rw [encodeRowTermPoly_eval S (-1) term x w hx_wire hx_sel]
            push_cast; ring
          rw [heval]
          linarith [hstrict ts hsr]

end Lemma_2_11

/-! ## Section 5C: Theorem 2.12 (`CONN ≤_m LengthProductRowSystem` and `CONN ≤_m PLL-ETR`) -/

section Theorem_2_12

/-- A contact tree with bounded depth `< n` (so the set of contact trees is finite). -/
structure BoundedContactTree (inst : NormalizedConnInstance) where
  parent : Fin inst.n → Fin inst.n
  depth : Fin inst.n → Fin inst.n
  depth_root : (depth ⟨0, inst.hn⟩).1 = 0
  depth_parent_lt : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ → (depth (parent j)).1 < (depth j).1
  parentEdge : (j : Fin inst.n) → Fin (inst.pieces (parent j)).edges.length
  childEdge : (j : Fin inst.n) → Fin (inst.pieces j).edges.length

def BoundedContactTree.toContactTree {inst : NormalizedConnInstance}
    (T : BoundedContactTree inst) : ContactTree inst where
  parent := T.parent
  depth := fun j => (T.depth j).1
  depth_root := T.depth_root
  depth_parent_lt := T.depth_parent_lt
  parentEdge := T.parentEdge
  childEdge := T.childEdge

/-- Exact tree height (length of path to root `0`) of vertex `j` in a contact tree. -/
def ContactTree.treeHeight {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) : ℕ :=
  if h : j = ⟨0, inst.hn⟩ then 0
  else 1 + T.treeHeight (T.parent j)
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j h

lemma ContactTree.treeHeight_root {inst : NormalizedConnInstance} (T : ContactTree inst) :
    T.treeHeight ⟨0, inst.hn⟩ = 0 := by
  rw [treeHeight]; simp

lemma ContactTree.treeHeight_child {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) (hj : j ≠ ⟨0, inst.hn⟩) :
    T.treeHeight j = 1 + T.treeHeight (T.parent j) := by
  rw [treeHeight, dif_neg hj]

lemma ContactTree.treeHeight_lt_n {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) : T.treeHeight j < inst.n := by
  -- Ancestor map k ↦ parent^[k] j is strictly decreasing in T.depth for k ≤ treeHeight T j.
  have hdec : ∀ (k : ℕ) (x : Fin inst.n), k < T.treeHeight x →
      T.depth (T.parent^[k + 1] x) < T.depth (T.parent^[k] x) ∧
      T.treeHeight (T.parent^[k + 1] x) + (k + 1) = T.treeHeight x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hne : x ≠ ⟨0, inst.hn⟩ := by
        intro h0; subst h0; rw [T.treeHeight_root] at hx; omega
      simp only [Function.iterate_zero, id_eq, Nat.zero_add, Function.iterate_one]
      exact ⟨T.depth_parent_lt x hne, by rw [T.treeHeight_child x hne]; omega⟩
    | succ k ih =>
      intro x hx
      have hne : x ≠ ⟨0, inst.hn⟩ := by
        intro h0; subst h0; rw [T.treeHeight_root] at hx; omega
      have hxp : k < T.treeHeight (T.parent x) := by rw [T.treeHeight_child x hne] at hx; omega
      rcases ih (T.parent x) hxp with ⟨hd, hh⟩
      rw [Function.iterate_succ_apply T.parent (k + 1) x, Function.iterate_succ_apply T.parent k x]
      exact ⟨hd, by rw [T.treeHeight_child x hne]; omega⟩
  have hstrict : ∀ a b : Fin (T.treeHeight j + 1), a < b →
      T.depth (T.parent^[b.1] j) < T.depth (T.parent^[a.1] j) := by
    intro a b hab
    obtain ⟨m, hm⟩ : ∃ m, b.1 = a.1 + 1 + m := ⟨b.1 - a.1 - 1, by omega⟩
    have hstep : ∀ m : ℕ, a.1 + 1 + m ≤ T.treeHeight j →
        T.depth (T.parent^[a.1 + 1 + m] j) < T.depth (T.parent^[a.1] j) := by
      intro m
      induction m with
      | zero =>
        intro hle; simpa using (hdec a.1 j (by omega)).1
      | succ m ihm =>
        intro hle
        have h1 := (hdec (a.1 + 1 + m) j (by omega)).1
        have h2 := ihm (by omega)
        exact lt_trans h1 h2
    rw [hm]; exact hstep m (by omega)
  have hinj : Function.Injective (fun a : Fin (T.treeHeight j + 1) => T.parent^[a.1] j) := by
    intro a b hab
    dsimp only at hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := hstrict a b hlt; rw [hab] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · have := hstrict b a hgt; rw [hab] at this; exact absurd this (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Re-index any `ContactTree` with bounded depths `< n`, preserving `parent`, `parentEdge`, `childEdge`. -/
def ContactTree.toBounded {inst : NormalizedConnInstance} (T : ContactTree inst) :
    BoundedContactTree inst where
  parent := T.parent
  depth := fun j => ⟨T.treeHeight j, T.treeHeight_lt_n j⟩
  depth_root := T.treeHeight_root
  depth_parent_lt := fun j hj => by dsimp only; rw [T.treeHeight_child j hj]; omega
  parentEdge := T.parentEdge
  childEdge := T.childEdge

lemma ContactTree.stdZ_toBounded {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) :
    T.toBounded.toContactTree.stdZ j = T.stdZ j := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj; rw [ContactTree.stdZ_root, ContactTree.stdZ_root]
  · have hlt := T.depth_parent_lt j hj
    have ih := T.stdZ_toBounded (T.parent j)
    rw [ContactTree.stdZ_child _ j hj, ContactTree.stdZ_child _ j hj]
    change -(T.toBounded.toContactTree.stdZ (T.parent j) * (T.psiEdge j).vec * (T.chiEdge j).vec.conj) = _
    rw [ih]
termination_by T.depth j

/-- Bounded certificate (finite type) corresponding to Corollary 2.8. -/
structure BoundedCertificate (inst : NormalizedConnInstance) where
  tree : BoundedContactTree inst
  sides : ChoiceOfSides inst
  rows : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst)

def BoundedCertificate.toCertificate {inst : NormalizedConnInstance}
    (c : BoundedCertificate inst) : Certificate inst where
  tree := c.tree.toContactTree
  sides := c.sides
  rows := c.rows

instance instFiniteBoundedContactTree (inst : NormalizedConnInstance) :
    Finite (BoundedContactTree inst) := by
  let f : BoundedContactTree inst →
      (Fin inst.n → Fin inst.n) × (Fin inst.n → Fin inst.n) ×
      (Fin inst.n → ℕ) × (Fin inst.n → ℕ) :=
    fun T => (T.parent, T.depth, fun j => (T.parentEdge j).1, fun j => (T.childEdge j).1)
  have hf_sub : ∀ T : BoundedContactTree inst,
      (∀ j, (T.parentEdge j).1 < inst.numEdges) ∧ (∀ j, (T.childEdge j).1 < inst.numEdges) := by
    intro T
    have hle : ∀ i : Fin inst.n, (inst.pieces i).edges.length ≤ inst.numEdges := by
      intro i
      unfold NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges
      have hmem : (inst.pieces i).edges ∈ (List.finRange inst.n).map (fun k => (inst.pieces k).edges) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hlen : ((List.finRange inst.n).flatMap (fun k => (inst.pieces k).edges)).length =
          ((List.finRange inst.n).map (fun k => (inst.pieces k).edges.length)).sum := by
        rw [List.length_flatMap]
      rw [hlen]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    exact ⟨fun j => lt_of_lt_of_le (T.parentEdge j).2 (hle (T.parent j)),
           fun j => lt_of_lt_of_le (T.childEdge j).2 (hle j)⟩
  let g : BoundedContactTree inst →
      (Fin inst.n → Fin inst.n) × (Fin inst.n → Fin inst.n) ×
      (Fin inst.n → Fin inst.numEdges) × (Fin inst.n → Fin inst.numEdges) :=
    fun T => (T.parent, T.depth,
      fun j => ⟨(T.parentEdge j).1, (hf_sub T).1 j⟩,
      fun j => ⟨(T.childEdge j).1, (hf_sub T).2 j⟩)
  refine Finite.of_injective g ?_
  intro T₁ T₂ h
  simp only [g, Prod.mk.injEq] at h
  rcases h with ⟨hp, hd, hpe, hce⟩
  cases T₁; cases T₂
  dsimp only at hp hd hpe hce
  subst hp; subst hd
  congr 1
  · funext j; exact Fin.ext (by simpa using congr_arg Fin.val (congr_fun hpe j))
  · funext j; exact Fin.ext (by simpa using congr_arg Fin.val (congr_fun hce j))

instance instFiniteBoundedCertificate (inst : NormalizedConnInstance) :
    Finite (BoundedCertificate inst) := by
  let g : BoundedCertificate inst →
      BoundedContactTree inst × ChoiceOfSides inst × (Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst)) :=
    fun c => (c.tree, c.sides, c.rows)
  refine Finite.of_injective g ?_
  intro c₁ c₂ h
  cases c₁; cases c₂
  simp only [g, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Minimal self-contained circuit builder over `{const, not, and}` for compiling any
finite family of Boolean functions into a `BoolCircuit`. -/
private inductive MiniGate where
  | const (b : Bool)
  | not (s : ℕ)
  | and (s₁ s₂ : ℕ)

private structure MiniBuilder (numInputs : ℕ) where
  gates : Array MiniGate
  wf : ∀ (k : ℕ) (hk : k < gates.size),
    match gates[k] with
    | .const _ => True
    | .not s => s < numInputs + k
    | .and s₁ s₂ => s₁ < numInputs + k ∧ s₂ < numInputs + k

namespace MiniBuilder

variable {numInputs : ℕ}

private def empty (numInputs : ℕ) : MiniBuilder numInputs where
  gates := #[]
  wf := fun k hk => absurd hk (Nat.not_lt_zero k)

private def numWires (cb : MiniBuilder numInputs) : ℕ := numInputs + cb.gates.size

private def toBoolCircuit (cb : MiniBuilder numInputs) : BoolCircuit where
  numInputs := numInputs
  numGates := cb.gates.size
  gates := fun k =>
    match h : cb.gates[k.1] with
    | .const b => .const b
    | .not s => .not ⟨s, by have := cb.wf k.1 k.2; rw [h] at this; exact this⟩
    | .and s₁ s₂ => .and
        ⟨s₁, by have := cb.wf k.1 k.2; rw [h] at this; exact this.1⟩
        ⟨s₂, by have := cb.wf k.1 k.2; rw [h] at this; exact this.2⟩

private def eval (cb : MiniBuilder numInputs) (w : Fin numInputs → Bool) (idx : ℕ)
    (h : idx < cb.numWires) : Bool :=
  cb.toBoolCircuit.evalWire w idx h

private lemma eval_input (cb : MiniBuilder numInputs) (w : Fin numInputs → Bool)
    (idx : ℕ) (hlt : idx < numInputs) :
    cb.eval w idx (by unfold numWires; omega) = w ⟨idx, hlt⟩ := by
  unfold eval
  rw [BoolCircuit.evalWire]
  simp [toBoolCircuit, hlt]

private lemma eval_gate_const (cb : MiniBuilder numInputs) (w : Fin numInputs → Bool)
    (k : Fin cb.gates.size) (b : Bool) (h : cb.gates[k.1] = .const b) :
    cb.eval w (numInputs + k.1) (by unfold numWires; omega) = b := by
  unfold eval
  have h1 := cb.toBoolCircuit.evalWire_gate w k
  have hg : cb.toBoolCircuit.gates k = .const b := by
    dsimp only [toBoolCircuit]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl
  rw [hg] at h1
  exact h1

private lemma eval_gate_not (cb : MiniBuilder numInputs) (w : Fin numInputs → Bool)
    (k : Fin cb.gates.size) (s : ℕ) (h : cb.gates[k.1] = .not s) :
    cb.eval w (numInputs + k.1) (by unfold numWires; omega) =
      !(cb.eval w s (by have := cb.wf k.1 k.2; rw [h] at this; unfold numWires; omega)) := by
  unfold eval
  have h1 := cb.toBoolCircuit.evalWire_gate w k
  have hs : s < numInputs + k.1 := by have := cb.wf k.1 k.2; rw [h] at this; exact this
  have hg : cb.toBoolCircuit.gates k = .not ⟨s, hs⟩ := by
    dsimp only [toBoolCircuit]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl
  rw [hg] at h1
  exact h1

private lemma eval_gate_and (cb : MiniBuilder numInputs) (w : Fin numInputs → Bool)
    (k : Fin cb.gates.size) (s₁ s₂ : ℕ) (h : cb.gates[k.1] = .and s₁ s₂) :
    cb.eval w (numInputs + k.1) (by unfold numWires; omega) =
      (cb.eval w s₁ (by have := cb.wf k.1 k.2; rw [h] at this; unfold numWires; omega) &&
       cb.eval w s₂ (by have := cb.wf k.1 k.2; rw [h] at this; unfold numWires; omega)) := by
  unfold eval
  have h1 := cb.toBoolCircuit.evalWire_gate w k
  have hs : s₁ < numInputs + k.1 ∧ s₂ < numInputs + k.1 := by
    have := cb.wf k.1 k.2; rw [h] at this; exact this
  have hg : cb.toBoolCircuit.gates k = .and ⟨s₁, hs.1⟩ ⟨s₂, hs.2⟩ := by
    dsimp only [toBoolCircuit]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl
  rw [hg] at h1
  exact h1

private def pushGate (cb : MiniBuilder numInputs) (g : MiniGate)
    (hg : match g with
      | .const _ => True
      | .not s => s < cb.numWires
      | .and s₁ s₂ => s₁ < cb.numWires ∧ s₂ < cb.numWires) :
    MiniBuilder numInputs × ℕ :=
  let cb' : MiniBuilder numInputs := {
    gates := cb.gates.push g
    wf := fun k hk => by
      rw [Array.size_push] at hk
      by_cases hlt : k < cb.gates.size
      · rw [Array.getElem_push_lt hlt]; exact cb.wf k hlt
      · have heq : k = cb.gates.size := by omega
        subst heq
        rw [Array.getElem_push_eq]
        exact hg
  }
  (cb', cb.numWires)

private lemma pushGate_numWires (cb : MiniBuilder numInputs) (g : MiniGate) (hg) :
    (cb.pushGate g hg).1.numWires = cb.numWires + 1 := by
  simp [pushGate, numWires, Array.size_push]; omega

private lemma pushGate_eval_old (cb : MiniBuilder numInputs) (g : MiniGate) (hg)
    (w : Fin numInputs → Bool) (idx : ℕ) (hidx : idx < cb.numWires) :
    (cb.pushGate g hg).1.eval w idx (by rw [pushGate_numWires]; omega) = cb.eval w idx hidx := by
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    by_cases hlt : idx < numInputs
    · rw [eval_input _ w idx hlt, eval_input _ w idx hlt]
    · let k : Fin cb.gates.size := ⟨idx - numInputs, by unfold numWires at hidx; omega⟩
      let k' : Fin (cb.pushGate g hg).1.gates.size := ⟨idx - numInputs, by
        simp [pushGate, Array.size_push]; unfold numWires at hidx; omega⟩
      have heq_idx : numInputs + k.1 = idx := by dsimp only [k]; omega
      have h1 : (cb.pushGate g hg).1.eval w idx (by rw [pushGate_numWires]; omega) =
          (cb.pushGate g hg).1.eval w (numInputs + k'.1) (by rw [pushGate_numWires]; unfold numWires; omega) := by
        congr 1; exact heq_idx.symm
      have h2 : cb.eval w idx hidx = cb.eval w (numInputs + k.1) (by unfold numWires; omega) := by
        congr 1; exact heq_idx.symm
      rw [h1, h2]
      have hgate_eq : (cb.pushGate g hg).1.gates[k'.1] = cb.gates[k.1] :=
        Array.getElem_push_lt k.2
      cases hgk : cb.gates[k.1] with
      | const b =>
        rw [eval_gate_const _ w k' b (hgate_eq.trans hgk), eval_gate_const _ w k b hgk]
      | not s =>
        rw [eval_gate_not _ w k' s (hgate_eq.trans hgk), eval_gate_not _ w k s hgk]
        have hs_lt : s < idx := by
          have := cb.wf k.1 k.2; rw [hgk] at this; dsimp only [k] at this; omega
        exact congr_arg (! ·) (ih s hs_lt (by omega))
      | and s₁ s₂ =>
        rw [eval_gate_and _ w k' s₁ s₂ (hgate_eq.trans hgk), eval_gate_and _ w k s₁ s₂ hgk]
        have hs₁_lt : s₁ < idx := by
          have := cb.wf k.1 k.2; rw [hgk] at this; dsimp only [k] at this; omega
        have hs₂_lt : s₂ < idx := by
          have := cb.wf k.1 k.2; rw [hgk] at this; dsimp only [k] at this; omega
        exact congr_arg₂ (· && ·) (ih s₁ hs₁_lt (by omega)) (ih s₂ hs₂_lt (by omega))

private lemma pushGate_eval_const (cb : MiniBuilder numInputs) (b : Bool)
    (w : Fin numInputs → Bool) :
    (cb.pushGate (.const b) trivial).1.eval w cb.numWires (by rw [pushGate_numWires]; omega) = b := by
  let k : Fin (cb.pushGate (.const b) trivial).1.gates.size :=
    ⟨cb.gates.size, by simp [pushGate, Array.size_push]⟩
  exact eval_gate_const (cb.pushGate (.const b) trivial).1 w k b Array.getElem_push_eq

private lemma pushGate_eval_not (cb : MiniBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    (w : Fin numInputs → Bool) :
    (cb.pushGate (.not s) hs).1.eval w cb.numWires (by rw [pushGate_numWires]; omega) =
      !(cb.eval w s hs) := by
  let k : Fin (cb.pushGate (.not s) hs).1.gates.size :=
    ⟨cb.gates.size, by simp [pushGate, Array.size_push]⟩
  have h := eval_gate_not (cb.pushGate (.not s) hs).1 w k s Array.getElem_push_eq
  exact h.trans (congr_arg (! ·) (pushGate_eval_old cb (.not s) hs w s hs))

private lemma pushGate_eval_and (cb : MiniBuilder numInputs) (s₁ s₂ : ℕ)
    (hs : s₁ < cb.numWires ∧ s₂ < cb.numWires) (w : Fin numInputs → Bool) :
    (cb.pushGate (.and s₁ s₂) hs).1.eval w cb.numWires (by rw [pushGate_numWires]; omega) =
      (cb.eval w s₁ hs.1 && cb.eval w s₂ hs.2) := by
  let k : Fin (cb.pushGate (.and s₁ s₂) hs).1.gates.size :=
    ⟨cb.gates.size, by simp [pushGate, Array.size_push]⟩
  have h := eval_gate_and (cb.pushGate (.and s₁ s₂) hs).1 w k s₁ s₂ Array.getElem_push_eq
  exact h.trans (congr_arg₂ (· && ·)
    (pushGate_eval_old cb (.and s₁ s₂) hs w s₁ hs.1)
    (pushGate_eval_old cb (.and s₁ s₂) hs w s₂ hs.2))

/-- Bundled result of adding gates computing a single Boolean function `spec`. -/
private structure BuildRes (numInputs : ℕ) (cb : MiniBuilder numInputs)
    (spec : (Fin numInputs → Bool) → Bool) where
  cb' : MiniBuilder numInputs
  out : ℕ
  mono : cb.numWires ≤ cb'.numWires
  out_lt : out < cb'.numWires
  eval_old : ∀ w idx (h : idx < cb.numWires), cb'.eval w idx (lt_of_lt_of_le h mono) = cb.eval w idx h
  eval_out : ∀ w, cb'.eval w out out_lt = spec w

private def addConst (cb : MiniBuilder numInputs) (b : Bool) :
    BuildRes numInputs cb (fun _ => b) where
  cb' := (cb.pushGate (.const b) trivial).1
  out := cb.numWires
  mono := by rw [pushGate_numWires]; omega
  out_lt := by rw [pushGate_numWires]; omega
  eval_old := fun w idx h => pushGate_eval_old cb (.const b) trivial w idx h
  eval_out := fun w => pushGate_eval_const cb b w

private def addNot (cb : MiniBuilder numInputs) (s : ℕ) (hs : s < cb.numWires) :
    BuildRes numInputs cb (fun w => !(cb.eval w s hs)) where
  cb' := (cb.pushGate (.not s) hs).1
  out := cb.numWires
  mono := by rw [pushGate_numWires]; omega
  out_lt := by rw [pushGate_numWires]; omega
  eval_old := fun w idx h => pushGate_eval_old cb (.not s) hs w idx h
  eval_out := fun w => pushGate_eval_not cb s hs w

private def addAnd (cb : MiniBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires) :
    BuildRes numInputs cb (fun w => cb.eval w s₁ hs₁ && cb.eval w s₂ hs₂) where
  cb' := (cb.pushGate (.and s₁ s₂) ⟨hs₁, hs₂⟩).1
  out := cb.numWires
  mono := by rw [pushGate_numWires]; omega
  out_lt := by rw [pushGate_numWires]; omega
  eval_old := fun w idx h => pushGate_eval_old cb (.and s₁ s₂) ⟨hs₁, hs₂⟩ w idx h
  eval_out := fun w => pushGate_eval_and cb s₁ s₂ ⟨hs₁, hs₂⟩ w

/-- Add a 2-to-1 multiplexer `if sel then a else b` using `{not, and}`. -/
private def addMux (cb : MiniBuilder numInputs) (sel a b : ℕ)
    (hsel : sel < cb.numWires) (ha : a < cb.numWires) (hb : b < cb.numWires) :
    BuildRes numInputs cb (fun w => if cb.eval w sel hsel then cb.eval w a ha else cb.eval w b hb) :=
  let r1 := addNot cb sel hsel
  let r2 := addAnd r1.cb' sel a (lt_of_lt_of_le hsel r1.mono) (lt_of_lt_of_le ha r1.mono)
  let r3 := addAnd r2.cb' r1.out b (lt_of_lt_of_le r1.out_lt r2.mono)
    (lt_of_lt_of_le (lt_of_lt_of_le hb r1.mono) r2.mono)
  let r4 := addNot r3.cb' r2.out (lt_of_lt_of_le r2.out_lt r3.mono)
  let r5 := addNot r4.cb' r3.out (lt_of_lt_of_le r3.out_lt r4.mono)
  let r6 := addAnd r5.cb' r4.out r5.out (lt_of_lt_of_le r4.out_lt r5.mono) r5.out_lt
  let r7 := addNot r6.cb' r6.out r6.out_lt
  have hm : cb.numWires ≤ r7.cb'.numWires :=
    le_trans r1.mono (le_trans r2.mono (le_trans r3.mono (le_trans r4.mono
      (le_trans r5.mono (le_trans r6.mono r7.mono)))))
  { cb' := r7.cb'
    out := r7.out
    mono := hm
    out_lt := r7.out_lt
    eval_old := fun w idx h => by
      have h1 := lt_of_lt_of_le h r1.mono
      have h2 := lt_of_lt_of_le h1 r2.mono
      have h3 := lt_of_lt_of_le h2 r3.mono
      have h4 := lt_of_lt_of_le h3 r4.mono
      have h5 := lt_of_lt_of_le h4 r5.mono
      have h6 := lt_of_lt_of_le h5 r6.mono
      rw [r7.eval_old w idx h6, r6.eval_old w idx h5, r5.eval_old w idx h4,
        r4.eval_old w idx h3, r3.eval_old w idx h2, r2.eval_old w idx h1, r1.eval_old w idx h]
    eval_out := fun w => by
      rw [r7.eval_out w, r6.eval_out w,
        r5.eval_old w r4.out r4.out_lt, r4.eval_out w,
        r3.eval_old w r2.out r2.out_lt, r2.eval_out w,
        r1.eval_old w sel hsel, r1.eval_old w a ha,
        r5.eval_out w, r4.eval_old w r3.out r3.out_lt, r3.eval_out w,
        r2.eval_old w r1.out r1.out_lt, r1.eval_out w,
        r2.eval_old w b (lt_of_lt_of_le hb r1.mono), r1.eval_old w b hb]
      cases cb.eval w sel hsel <;> cases cb.eval w a ha <;> cases cb.eval w b hb <;> rfl }

/-- Compile any Boolean function `f` (depending only on inputs `< k`) via Shannon expansion. -/
private def compileFn (cb : MiniBuilder numInputs) :
    (k : ℕ) → (hk : k ≤ numInputs) → (f : (Fin numInputs → Bool) → Bool) →
    (hdep : ∀ w₁ w₂, (∀ i : Fin numInputs, i.1 < k → w₁ i = w₂ i) → f w₁ = f w₂) →
    BuildRes numInputs cb f
  | 0, _, f, hdep =>
    let r := addConst cb (f (fun _ => false))
    { cb' := r.cb', out := r.out, mono := r.mono, out_lt := r.out_lt, eval_old := r.eval_old
      eval_out := fun w => (r.eval_out w).trans (hdep _ w (fun i hi => absurd hi (Nat.not_lt_zero _))) }
  | k + 1, hk, f, hdep =>
    let fT : (Fin numInputs → Bool) → Bool := fun w => f (fun i => if i.1 = k then true else w i)
    let fF : (Fin numInputs → Bool) → Bool := fun w => f (fun i => if i.1 = k then false else w i)
    have hdepT : ∀ w₁ w₂, (∀ i : Fin numInputs, i.1 < k → w₁ i = w₂ i) → fT w₁ = fT w₂ := by
      intro w₁ w₂ h; apply hdep; intro i hi
      by_cases hik : i.1 = k <;> simp [hik]; exact h i (by omega)
    have hdepF : ∀ w₁ w₂, (∀ i : Fin numInputs, i.1 < k → w₁ i = w₂ i) → fF w₁ = fF w₂ := by
      intro w₁ w₂ h; apply hdep; intro i hi
      by_cases hik : i.1 = k <;> simp [hik]; exact h i (by omega)
    let rT := compileFn cb k (by omega) fT hdepT
    let rF := compileFn rT.cb' k (by omega) fF hdepF
    have hk_lt : k < rF.cb'.numWires := by
      have := rT.mono; have := rF.mono; unfold numWires at *; omega
    have hrT_lt : rT.out < rF.cb'.numWires := lt_of_lt_of_le rT.out_lt rF.mono
    let rM := addMux rF.cb' k rT.out rF.out hk_lt hrT_lt rF.out_lt
    { cb' := rM.cb'
      out := rM.out
      mono := le_trans rT.mono (le_trans rF.mono rM.mono)
      out_lt := rM.out_lt
      eval_old := fun w idx h => by
        have h1 := lt_of_lt_of_le h rT.mono
        have h2 := lt_of_lt_of_le h1 rF.mono
        rw [rM.eval_old w idx h2, rF.eval_old w idx h1, rT.eval_old w idx h]
      eval_out := fun w => by
        rw [rM.eval_out w, eval_input rF.cb' w k (by omega), rF.eval_old w rT.out rT.out_lt,
          rT.eval_out w, rF.eval_out w]
        cases hwk : w ⟨k, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, fF]
          apply hdep; intro i _
          by_cases hik : i.1 = k
          · simp only [hik, ↓reduceIte]; rw [show i = ⟨k, by omega⟩ from Fin.ext hik, hwk]
          · simp [hik]
        · simp only [↓reduceIte, fT]
          apply hdep; intro i _
          by_cases hik : i.1 = k
          · simp only [hik, ↓reduceIte]; rw [show i = ⟨k, by omega⟩ from Fin.ext hik, hwk]
          · simp [hik] }

/-- Bundled result of compiling a list of Boolean functions into one `BoolCircuit`. -/
private structure BuildListRes (numInputs : ℕ) (cb : MiniBuilder numInputs)
    (fs : List ((Fin numInputs → Bool) → Bool)) where
  cb' : MiniBuilder numInputs
  wires : List ℕ
  mono : cb.numWires ≤ cb'.numWires
  len_eq : wires.length = fs.length
  wires_lt : ∀ idx ∈ wires, idx < cb'.numWires
  eval_old : ∀ w idx (h : idx < cb.numWires), cb'.eval w idx (lt_of_lt_of_le h mono) = cb.eval w idx h
  eval_at : ∀ (i : Fin fs.length) (w : Fin numInputs → Bool),
    cb'.eval w (wires.get ⟨i.1, by omega⟩) (wires_lt _ (List.get_mem _ _)) = fs.get i w

private def compileList (cb : MiniBuilder numInputs) :
    (fs : List ((Fin numInputs → Bool) → Bool)) → BuildListRes numInputs cb fs
  | [] =>
    { cb' := cb, wires := [], mono := le_rfl, len_eq := rfl,
      wires_lt := fun _ h => absurd h (List.not_mem_nil),
      eval_old := fun _ _ _ => rfl,
      eval_at := fun i => absurd i.2 (Nat.not_lt_zero _) }
  | f :: fs =>
    let r1 := compileFn cb numInputs le_rfl f (fun w₁ w₂ h => by congr 1; funext i; exact h i i.2)
    let r2 := compileList r1.cb' fs
    { cb' := r2.cb'
      wires := r1.out :: r2.wires
      mono := le_trans r1.mono r2.mono
      len_eq := by simp [r2.len_eq]
      wires_lt := fun idx hidx => by
        rcases List.mem_cons.mp hidx with rfl | hmem
        · exact lt_of_lt_of_le r1.out_lt r2.mono
        · exact r2.wires_lt idx hmem
      eval_old := fun w idx h => by
        rw [r2.eval_old w idx (lt_of_lt_of_le h r1.mono), r1.eval_old w idx h]
      eval_at := fun i w => by
        cases i using Fin.cases with
        | zero => exact (r2.eval_old w r1.out r1.out_lt).trans (r1.eval_out w)
        | succ j => exact r2.eval_at j w }

end MiniBuilder

/-- Two's-complement bit representation of an integer `z` in width `W ≥ 1`. -/
def intToTwosComp (W : ℕ) (z : ℤ) : Fin W → Bool :=
  let u : ℕ := (if z < 0 then z + (2 : ℤ) ^ W else z).toNat
  fun b => u.testBit b.1

lemma sum_testBit_two_pow (W : ℕ) (u : ℕ) (hu : u < 2 ^ W) :
    (∑ i : Fin W, if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) = (u : ℤ) := by
  induction W generalizing u with
  | zero =>
    simp only [pow_zero] at hu
    have : u = 0 := by omega
    subst this; simp
  | succ W ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : u / 2 < 2 ^ W := by
      have : 2 ^ (W + 1) = 2 * 2 ^ W := by ring
      omega
    have hih := ih (u / 2) hdiv
    have hstep : (∑ i : Fin W, if u.testBit (i.1 + 1) then (2 : ℤ) ^ (i.1 + 1) else 0) =
        2 * (∑ i : Fin W, if (u / 2).testBit i.1 then (2 : ℤ) ^ i.1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_succ, pow_succ]
      split_ifs <;> ring
    simp only [Fin.val_zero, Fin.val_succ]
    rw [hstep, hih]
    have h0 : u.testBit 0 = (u % 2 == 1) := by
      rw [Nat.testBit_zero]
      have hmod : u % 2 = 0 ∨ u % 2 = 1 := by omega
      rcases hmod with h | h <;> simp [h]
    rw [h0]
    have hmod : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

lemma twosComplement_intToTwosComp {W : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1)) :
    twosComplement (intToTwosComp W z) = z := by
  have hW0 : W ≠ 0 := by omega
  have hpow : (2 : ℤ) ^ W = 2 * (2 : ℤ) ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ]
    ring
  unfold twosComplement intToTwosComp
  rw [dif_neg hW0]
  let u : ℕ := (if z < 0 then z + (2 : ℤ) ^ W else z).toNat
  have hu_eq : (u : ℤ) = if z < 0 then z + (2 : ℤ) ^ W else z := by
    apply Int.toNat_of_nonneg
    split_ifs <;> linarith
  have hu_lt : u < 2 ^ W := by
    have : (u : ℤ) < (2 : ℤ) ^ W := by rw [hu_eq]; split_ifs <;> linarith
    exact_mod_cast this
  have hsum_all := sum_testBit_two_pow W u hu_lt
  have hsplit : (∑ i : Fin W, if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) =
      (∑ i : Fin (W - 1), if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) +
      (if u.testBit (W - 1) then (2 : ℤ) ^ (W - 1) else 0) := by
    have hW_eq : W = (W - 1) + 1 := by omega
    have h1 : (∑ i : Fin ((W - 1) + 1), if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) =
        (∑ i : Fin (W - 1), if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) +
        (if u.testBit (W - 1) then (2 : ℤ) ^ (W - 1) else 0) :=
      Fin.sum_univ_castSucc (fun i : Fin ((W - 1) + 1) => if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0)
    have h2 : ∀ (n : ℕ), W = n →
        (∑ i : Fin W, if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) =
        ∑ i : Fin n, if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0 := by
      rintro _ rfl; rfl
    exact (h2 _ hW_eq).trans h1
  have hmsb : u.testBit (W - 1) = decide (z < 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hz : z < 0
    · simp only [hz, decide_true]
      have hu_ge : 2 ^ (W - 1) ≤ u := by
        have : (2 : ℤ) ^ (W - 1) ≤ (u : ℤ) := by rw [hu_eq, if_pos hz]; linarith
        exact_mod_cast this
      have hdiv : u / 2 ^ (W - 1) = 1 := by
        have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
          conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ]; rw [mul_comm]
        have hpos : 0 < 2 ^ (W - 1) := by positivity
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hdiv]
    · simp only [hz, decide_false]
      have hu_lt_half : u < 2 ^ (W - 1) := by
        have : (u : ℤ) < (2 : ℤ) ^ (W - 1) := by rw [hu_eq, if_neg hz]; exact hhi
        exact_mod_cast this
      have hdiv : u / 2 ^ (W - 1) = 0 := Nat.div_eq_of_lt hu_lt_half
      simp [hdiv]
  change (∑ i : Fin (W - 1), if u.testBit i.1 then (2 : ℤ) ^ i.1 else 0) -
      (if u.testBit (W - 1) then (2 : ℤ) ^ (W - 1) else 0) = z
  rw [hmsb] at hsplit ⊢
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte] at hsplit hu_eq ⊢
    linarith
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hsplit hu_eq ⊢
    linarith

/-- Positive common denominator of a rational vector `r : Fin n → ℚ`. -/
def vecCommonDenom {n : ℕ} (r : Fin n → ℚ) : ℕ :=
  ∏ i : Fin n, (r i).den

lemma vecCommonDenom_pos {n : ℕ} (r : Fin n → ℚ) : 0 < vecCommonDenom r :=
  Finset.prod_pos fun i _ => (r i).pos

/-- Clear denominators of `r i` by multiplying by `vecCommonDenom r`, yielding an integer. -/
def clearDenomInt {n : ℕ} (r : Fin n → ℚ) (i : Fin n) : ℤ :=
  (r i).num * ((∏ j ∈ Finset.univ.erase i, (r j).den : ℕ) : ℤ)

lemma clearDenomInt_cast {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    (clearDenomInt r i : ℝ) = (vecCommonDenom r : ℝ) * (r i : ℝ) := by
  unfold clearDenomInt vecCommonDenom
  have hprod : (∏ j : Fin n, (r j).den) = (r i).den * ∏ j ∈ Finset.univ.erase i, (r j).den :=
    (Finset.mul_prod_erase Finset.univ (fun j => (r j).den) (Finset.mem_univ i)).symm
  rw [hprod]
  have hden_ne : ((r i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (r i).pos)
  have hrat : (r i : ℝ) = ((r i).num : ℝ) / ((r i).den : ℝ) := Rat.cast_def (r i)
  rw [hrat]
  push_cast
  field_simp [hden_ne]

/-- Decode a witness bitvector `w : Fin numBits → Bool` into a natural number `< 2 ^ numBits`. -/
def bitsToNat {numBits : ℕ} (w : Fin numBits → Bool) : ℕ :=
  ∑ b : Fin numBits, if w b then 2 ^ b.1 else 0

def natToBits (numBits : ℕ) (x : ℕ) : Fin numBits → Bool :=
  fun b => x.testBit b.1

lemma bitsToNat_natToBits {numBits x : ℕ} (hx : x < 2 ^ numBits) :
    bitsToNat (natToBits numBits x) = x := by
  have h := sum_testBit_two_pow numBits x hx
  unfold bitsToNat natToBits
  exact_mod_cast h

/-- Helper: indexing into a flatMap of fixed-length lists over `List.finRange`. -/
private lemma list_get_flatMap_finRange {α : Type*} (A B : ℕ)
    (f : Fin A → List α) (hlen : ∀ a, (f a).length = B)
    (a : Fin A) (b : Fin B) :
    ((List.finRange A).flatMap f).get
      ⟨a.1 * B + b.1, by
        rw [List.length_flatMap]
        simp only [hlen, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        calc a.1 * B + b.1 < (a.1 + 1) * B := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ A * B := Nat.mul_le_mul_right B (by omega)⟩ =
    (f a).get ⟨b.1, by rw [hlen]; exact b.2⟩ := by
  induction A with
  | zero => exact Fin.elim0 a
  | succ A ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [List.finRange_succ, List.flatMap_cons, Fin.val_zero, zero_mul, zero_add,
        List.get_eq_getElem]
      rw [List.getElem_append_left (by rw [hlen]; exact b.2)]
    | succ a' =>
      simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_succ,
        List.get_eq_getElem]
      have hge : (f 0).length ≤ (a'.1 + 1) * B + b.1 := by rw [hlen, Nat.add_mul, one_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (a'.1 + 1) * B + b.1 - (f 0).length = a'.1 * B + b.1 := by
        rw [hlen, Nat.add_mul, one_mul]; omega
      have hih := ih (fun x => f x.succ) (fun x => hlen x.succ) a'
      simpa [List.get_eq_getElem, hsub] using hih

/-- Bundled reduction `NormalizedConnInstance → LengthProductRowSystem` together with
its acceptance equivalence proof (avoids re-elaborating the compiled circuit). -/
noncomputable def connToRowSystemBundled (inst : NormalizedConnInstance) :
    { S : LengthProductRowSystem // S.Accepted ↔ ConnAccepted inst } := by
  classical
  letI : Fintype (BoundedCertificate inst) := Fintype.ofFinite _
  let Ncert := Fintype.card (BoundedCertificate inst)
  let equiv : BoundedCertificate inst ≃ Fin Ncert := Fintype.equivFin (BoundedCertificate inst)
  let numBits := Nat.clog 2 (Ncert + 1)
  have hNcert_lt : Ncert < 2 ^ numBits := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (Ncert + 1)
    dsimp only [numBits]; omega
  let K := polytopeNumRows inst
  let m := inst.numEdges
  let decodeCert (w : Fin numBits → Bool) : Option (BoundedCertificate inst) :=
    let idx := bitsToNat w
    if h : idx < Ncert then some (equiv.symm ⟨idx, h⟩) else none
  let accFn (w : Fin numBits → Bool) : Bool :=
    match decodeCert w with
    | none => false
    | some bc => (evalCertificate inst bc.toCertificate).isSome
  let weakCoeff (j : Fin K) (i : Fin inst.n) (w : Fin numBits → Bool) : ℤ :=
    match decodeCert w with
    | none => 0
    | some bc =>
      match evalCertificate inst bc.toCertificate with
      | none => 0
      | some (r, _) => clearDenomInt (r j) i * (bc.tree.toContactTree.kappa i : ℤ)
  let strictCoeff (i : Fin inst.n) (w : Fin numBits → Bool) : ℤ :=
    match decodeCert w with
    | none => 0
    | some bc =>
      match evalCertificate inst bc.toCertificate with
      | none => 0
      | some (_, rStar) => clearDenomInt rStar i * (bc.tree.toContactTree.kappa i : ℤ)
  let alphaFn (i : Fin inst.n) (e : Fin m) (w : Fin numBits → Bool) : Bool :=
    match decodeCert w with
    | none => false
    | some bc => bc.tree.toContactTree.alpha i e
  let maxAbs : ℕ :=
    Finset.univ.sup fun w : Fin numBits → Bool =>
      max (Finset.univ.sup fun j : Fin K => Finset.univ.sup fun i : Fin inst.n => (weakCoeff j i w).natAbs)
          (Finset.univ.sup fun i : Fin inst.n => (strictCoeff i w).natAbs)
  let W : ℕ := Nat.clog 2 (maxAbs + 2) + 1
  have hW_ge1 : 1 ≤ W := by dsimp only [W]; omega
  have hpow_max : (maxAbs : ℤ) < (2 : ℤ) ^ (W - 1) := by
    have h1 : maxAbs + 2 ≤ 2 ^ Nat.clog 2 (maxAbs + 2) := Nat.le_pow_clog (by norm_num) _
    have h2 : W - 1 = Nat.clog 2 (maxAbs + 2) := by dsimp only [W]; omega
    rw [h2]
    exact_mod_cast (show maxAbs < 2 ^ Nat.clog 2 (maxAbs + 2) by omega)
  have hweak_bd : ∀ j i w, -((2 : ℤ) ^ (W - 1)) ≤ weakCoeff j i w ∧ weakCoeff j i w < (2 : ℤ) ^ (W - 1) := by
    intro j i w
    have hle : (weakCoeff j i w).natAbs ≤ maxAbs := by
      have h1 : (weakCoeff j i w).natAbs ≤
          Finset.univ.sup (fun i' : Fin inst.n => (weakCoeff j i' w).natAbs) :=
        Finset.le_sup (f := fun i' : Fin inst.n => (weakCoeff j i' w).natAbs) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun i' : Fin inst.n => (weakCoeff j i' w).natAbs) ≤
          Finset.univ.sup (fun j' : Fin K => Finset.univ.sup (fun i' : Fin inst.n => (weakCoeff j' i' w).natAbs)) :=
        Finset.le_sup (f := fun j' : Fin K => Finset.univ.sup (fun i' : Fin inst.n => (weakCoeff j' i' w).natAbs))
          (Finset.mem_univ j)
      have h3 : max (Finset.univ.sup fun j' : Fin K => Finset.univ.sup fun i' : Fin inst.n => (weakCoeff j' i' w).natAbs)
            (Finset.univ.sup fun i' : Fin inst.n => (strictCoeff i' w).natAbs) ≤ maxAbs :=
        Finset.le_sup (f := fun w' : Fin numBits → Bool =>
          max (Finset.univ.sup fun j' : Fin K => Finset.univ.sup fun i' : Fin inst.n => (weakCoeff j' i' w').natAbs)
              (Finset.univ.sup fun i' : Fin inst.n => (strictCoeff i' w').natAbs)) (Finset.mem_univ w)
      exact le_trans h1 (le_trans h2 (le_trans (le_max_left _ _) h3))
    have habs : |(weakCoeff j i w)| ≤ (maxAbs : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact ⟨by linarith [neg_abs_le (weakCoeff j i w)], by linarith [le_abs_self (weakCoeff j i w)]⟩
  have hstrict_bd : ∀ i w, -((2 : ℤ) ^ (W - 1)) ≤ strictCoeff i w ∧ strictCoeff i w < (2 : ℤ) ^ (W - 1) := by
    intro i w
    have hle : (strictCoeff i w).natAbs ≤ maxAbs := by
      have h1 : (strictCoeff i w).natAbs ≤
          Finset.univ.sup (fun i' : Fin inst.n => (strictCoeff i' w).natAbs) :=
        Finset.le_sup (f := fun i' : Fin inst.n => (strictCoeff i' w).natAbs) (Finset.mem_univ i)
      have h3 : max (Finset.univ.sup fun j' : Fin K => Finset.univ.sup fun i' : Fin inst.n => (weakCoeff j' i' w).natAbs)
            (Finset.univ.sup fun i' : Fin inst.n => (strictCoeff i' w).natAbs) ≤ maxAbs :=
        Finset.le_sup (f := fun w' : Fin numBits → Bool =>
          max (Finset.univ.sup fun j' : Fin K => Finset.univ.sup fun i' : Fin inst.n => (weakCoeff j' i' w').natAbs)
              (Finset.univ.sup fun i' : Fin inst.n => (strictCoeff i' w').natAbs)) (Finset.mem_univ w)
      exact le_trans h1 (le_trans (le_max_right _ _) h3)
    have habs : |(strictCoeff i w)| ≤ (maxAbs : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact ⟨by linarith [neg_abs_le (strictCoeff i w)], by linarith [le_abs_self (strictCoeff i w)]⟩
  let weakFns : List ((Fin numBits → Bool) → Bool) :=
    (List.finRange K).flatMap fun j =>
      (List.finRange inst.n).flatMap fun i =>
        (List.finRange W).map fun b => fun w => intToTwosComp W (weakCoeff j i w) b
  let strictFns : List ((Fin numBits → Bool) → Bool) :=
    (List.finRange inst.n).flatMap fun i =>
      (List.finRange W).map fun b => fun w => intToTwosComp W (strictCoeff i w) b
  let alphaFns : List ((Fin numBits → Bool) → Bool) :=
    (List.finRange inst.n).flatMap fun i =>
      (List.finRange m).map fun e => fun w => alphaFn i e w
  let allFns := [accFn] ++ weakFns ++ strictFns ++ alphaFns
  let compiled := MiniBuilder.compileList (MiniBuilder.empty numBits) allFns
  let cb := compiled.cb'
  let wires := compiled.wires
  have hlen_w : wires.length = allFns.length := compiled.len_eq
  have hweak_len : weakFns.length = K * inst.n * W := by
    simp [weakFns, List.length_flatMap, List.map_const', mul_assoc, mul_comm, mul_left_comm]
  have hstrict_len : strictFns.length = inst.n * W := by
    simp [strictFns, List.length_flatMap, List.map_const']
  have halpha_len : alphaFns.length = inst.n * m := by
    simp [alphaFns, List.length_flatMap, List.map_const']
  have hall_len : allFns.length = 1 + K * inst.n * W + inst.n * W + inst.n * m := by
    simp only [allFns, List.length_append, List.length_cons, List.length_nil,
      hweak_len, hstrict_len, halpha_len]
  let getWire (pos : ℕ) (hpos : pos < allFns.length) :
      Fin (cb.toBoolCircuit.numInputs + cb.toBoolCircuit.numGates) :=
    ⟨wires.get ⟨pos, by omega⟩, compiled.wires_lt _ (List.get_mem _ _)⟩
  have hgetWire_eval : ∀ (pos : ℕ) (hpos : pos < allFns.length) (w : Fin numBits → Bool),
      cb.toBoolCircuit.evalWire w (getWire pos hpos).1 (getWire pos hpos).2 =
        allFns.get ⟨pos, hpos⟩ w :=
    fun pos hpos w => compiled.eval_at ⟨pos, hpos⟩ w
  have hweak_pos : ∀ (j : Fin K) (i : Fin inst.n) (b : Fin W),
      1 + (j.1 * inst.n + i.1) * W + b.1 < allFns.length := by
    intro j i b; rw [hall_len]
    have h1 : j.1 * inst.n + i.1 < K * inst.n := by
      calc j.1 * inst.n + i.1 < (j.1 + 1) * inst.n := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ K * inst.n := Nat.mul_le_mul_right inst.n (by omega)
    have h2 : (j.1 * inst.n + i.1) * W + b.1 < K * inst.n * W := by
      calc (j.1 * inst.n + i.1) * W + b.1 < (j.1 * inst.n + i.1 + 1) * W := by
            rw [Nat.add_mul (j.1 * inst.n + i.1) 1 W, one_mul]; omega
        _ ≤ K * inst.n * W := Nat.mul_le_mul_right W (by omega)
    omega
  have hstrict_pos : ∀ (i : Fin inst.n) (b : Fin W),
      1 + K * inst.n * W + i.1 * W + b.1 < allFns.length := by
    intro i b; rw [hall_len]
    have h1 : i.1 * W + b.1 < inst.n * W := by
      calc i.1 * W + b.1 < (i.1 + 1) * W := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ inst.n * W := Nat.mul_le_mul_right W (by omega)
    omega
  have halpha_pos : ∀ (i : Fin inst.n) (e : Fin m),
      1 + K * inst.n * W + inst.n * W + i.1 * m + e.1 < allFns.length := by
    intro i e; rw [hall_len]
    have h1 : i.1 * m + e.1 < inst.n * m := by
      calc i.1 * m + e.1 < (i.1 + 1) * m := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ inst.n * m := Nat.mul_le_mul_right m (by omega)
    omega
  let accW := getWire 0 (by omega)
  let weakCoeffW (j : Fin K) (i : Fin inst.n) (b : Fin W) := getWire _ (hweak_pos j i b)
  let strictCoeffW (i : Fin inst.n) (b : Fin W) := getWire _ (hstrict_pos i b)
  let alphaW (i : Fin inst.n) (e : Fin m) := getWire _ (halpha_pos i e)
  let S : LengthProductRowSystem := {
    m := m
    hm := inst.numEdges_pos
    vecs := inst.edgeVec
    circuit := cb.toBoolCircuit
    accWire := accW
    coeffWidth := W
    k := K
    hk := polytopeNumRows_pos inst
    rowTerms := fun j =>
      (List.finRange inst.n).map fun i =>
        { coeffWires := fun b => weakCoeffW j i b
          alphaWires := fun e => alphaW i e }
    rowNonempty := fun j => by simp; exact inst.hn
    strictRow := some ((List.finRange inst.n).map fun i =>
        { coeffWires := fun b => strictCoeffW i b
          alphaWires := fun e => alphaW i e })
    strictRowNonempty := fun ts hts => by
      injection hts with h; subst h; simp; exact inst.hn
  }
  -- Wire-to-function evaluation lemmas (instant, zero unfolding of compiled!).
  have hacc_eval : ∀ w : Fin numBits → Bool,
      S.circuit.evalWire w S.accWire.1 S.accWire.2 = accFn w := by
    intro w; exact hgetWire_eval 0 (by omega) w
  have hweakW_eval : ∀ w (j : Fin K) (i : Fin inst.n) (b : Fin W),
      S.circuit.evalWire w (weakCoeffW j i b).1 (weakCoeffW j i b).2 =
        intToTwosComp W (weakCoeff j i w) b := by
    intro w j i b
    rw [hgetWire_eval _ (hweak_pos j i b) w]
    have hlt_w : (j.1 * inst.n + i.1) * W + b.1 < K * inst.n * W := by
      have h1 : j.1 * inst.n + i.1 < K * inst.n := by
        calc j.1 * inst.n + i.1 < (j.1 + 1) * inst.n := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ K * inst.n := Nat.mul_le_mul_right inst.n (by omega)
      calc (j.1 * inst.n + i.1) * W + b.1 < (j.1 * inst.n + i.1 + 1) * W := by
            rw [Nat.add_mul (j.1 * inst.n + i.1) 1 W, one_mul]; omega
        _ ≤ K * inst.n * W := Nat.mul_le_mul_right W (by omega)
    have hget : allFns.get ⟨1 + (j.1 * inst.n + i.1) * W + b.1, hweak_pos j i b⟩ =
        fun w' => intToTwosComp W (weakCoeff j i w') b := by
      simp only [allFns, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp [hweak_len, hstrict_len]; omega)]
      rw [List.getElem_append_left (by simp [hweak_len]; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : 1 + (j.1 * inst.n + i.1) * W + b.1 - 1 = j.1 * (inst.n * W) + (i.1 * W + b.1) := by
        have : (j.1 * inst.n + i.1) * W = j.1 * (inst.n * W) + i.1 * W := by ring
        omega
      have hfl1 := list_get_flatMap_finRange K (inst.n * W)
        (fun j' => (List.finRange inst.n).flatMap fun i' =>
          (List.finRange W).map fun b' => fun w' => intToTwosComp W (weakCoeff j' i' w') b')
        (fun j' => by simp [List.length_flatMap, List.map_const'])
        j ⟨i.1 * W + b.1, by
          calc i.1 * W + b.1 < (i.1 + 1) * W := by rw [Nat.add_mul, one_mul]; omega
            _ ≤ inst.n * W := Nat.mul_le_mul_right W (by omega)⟩
      have hfl2 := list_get_flatMap_finRange inst.n W
        (fun i' => (List.finRange W).map fun b' => fun w' => intToTwosComp W (weakCoeff j i' w') b')
        (fun i' => by simp) i b
      simpa [weakFns, List.get_eq_getElem, hsub] using hfl1.trans (by simpa [List.get_eq_getElem] using hfl2)
    rw [hget]
  have hstrictW_eval : ∀ w (i : Fin inst.n) (b : Fin W),
      S.circuit.evalWire w (strictCoeffW i b).1 (strictCoeffW i b).2 =
        intToTwosComp W (strictCoeff i w) b := by
    intro w i b
    rw [hgetWire_eval _ (hstrict_pos i b) w]
    have hlt_s : i.1 * W + b.1 < inst.n * W := by
      calc i.1 * W + b.1 < (i.1 + 1) * W := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ inst.n * W := Nat.mul_le_mul_right W (by omega)
    have hget : allFns.get ⟨1 + K * inst.n * W + i.1 * W + b.1, hstrict_pos i b⟩ =
        fun w' => intToTwosComp W (strictCoeff i w') b := by
      simp only [allFns, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp [hweak_len, hstrict_len]; omega)]
      rw [List.getElem_append_right (by simp [hweak_len]; omega)]
      have hsub : 1 + K * inst.n * W + i.1 * W + b.1 - (weakFns.length + 1) = i.1 * W + b.1 := by
        rw [hweak_len]; omega
      have hfl := list_get_flatMap_finRange inst.n W
        (fun i' => (List.finRange W).map fun b' => fun w' => intToTwosComp W (strictCoeff i' w') b')
        (fun i' => by simp) i b
      simpa [strictFns, List.get_eq_getElem, hsub] using hfl
    rw [hget]
  have halphaW_eval : ∀ w (i : Fin inst.n) (e : Fin m),
      S.circuit.evalWire w (alphaW i e).1 (alphaW i e).2 = alphaFn i e w := by
    intro w i e
    rw [hgetWire_eval _ (halpha_pos i e) w]
    have hget : allFns.get ⟨1 + K * inst.n * W + inst.n * W + i.1 * m + e.1, halpha_pos i e⟩ =
        fun w' => alphaFn i e w' := by
      simp only [allFns, List.get_eq_getElem]
      rw [List.getElem_append_right (by simp [hweak_len, hstrict_len]; omega)]
      have hsub : 1 + K * inst.n * W + inst.n * W + i.1 * m + e.1 -
          (weakFns.length + strictFns.length + 1) = i.1 * m + e.1 := by
        rw [hweak_len, hstrict_len]; omega
      have hfl := list_get_flatMap_finRange inst.n m
        (fun i' => (List.finRange m).map fun e' => fun w' => alphaFn i' e' w')
        (fun i' => by simp) i e
      simpa [alphaFns, List.get_eq_getElem, hsub] using hfl
    rw [hget]
  have hweak_eval : ∀ (w : Fin numBits → Bool) (j : Fin K),
      S.evalRow w j =
        ∑ i : Fin inst.n, (weakCoeff j i w : ℝ) *
          ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1 := by
    intro w j
    unfold WeakRowSystem.evalRow
    simp only [S, List.map_map]
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Function.comp_apply]
    have hfun : (fun b : Fin W => S.circuit.evalWire w (weakCoeffW j i b).1 (weakCoeffW j i b).2) =
        intToTwosComp W (weakCoeff j i w) := funext (hweakW_eval w j i)
    have htwos : twosComplement (fun b : Fin W =>
        cb.toBoolCircuit.evalWire w (weakCoeffW j i b).1 (weakCoeffW j i b).2) = weakCoeff j i w := by
      rw [show (fun b : Fin W => cb.toBoolCircuit.evalWire w (weakCoeffW j i b).1 (weakCoeffW j i b).2) =
          intToTwosComp W (weakCoeff j i w) from hfun]
      exact twosComplement_intToTwosComp hW_ge1 (hweak_bd j i w).1 (hweak_bd j i w).2
    congr 1
    · exact_mod_cast htwos
    · apply Finset.prod_congr rfl; intro e _; rw [halphaW_eval w i e]
  have hstrict_eval : ∀ (w : Fin numBits → Bool) ts,
      S.strictRow = some ts →
      S.evalTerms w ts =
        ∑ i : Fin inst.n, (strictCoeff i w : ℝ) *
          ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1 := by
    intro w ts hts
    dsimp only [S] at hts
    injection hts with hts_eq
    subst hts_eq
    unfold LengthProductRowSystem.evalTerms
    simp only [S, List.map_map]
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Function.comp_apply]
    have hfun : (fun b : Fin W => cb.toBoolCircuit.evalWire w (strictCoeffW i b).1 (strictCoeffW i b).2) =
        intToTwosComp W (strictCoeff i w) := funext (hstrictW_eval w i)
    have htwos : twosComplement (fun b : Fin W =>
        cb.toBoolCircuit.evalWire w (strictCoeffW i b).1 (strictCoeffW i b).2) = strictCoeff i w := by
      rw [hfun]
      exact twosComplement_intToTwosComp hW_ge1 (hstrict_bd i w).1 (hstrict_bd i w).2
    congr 1
    · exact_mod_cast htwos
    · apply Finset.prod_congr rfl; intro e _; rw [halphaW_eval w i e]
  refine ⟨S, ?_⟩
  rw [corollary_2_8_sign_tests inst]
  constructor
  · rintro ⟨w, hacc, hweak, hstrict⟩
    rw [hacc_eval w] at hacc
    cases hdec : decodeCert w with
    | none => simp [accFn, hdec] at hacc
    | some bc =>
      cases hev : evalCertificate inst bc.toCertificate with
      | none => simp [accFn, hdec, hev] at hacc
      | some rr =>
        rcases rr with ⟨r, rStar⟩
        refine ⟨bc.toCertificate, r, rStar, hev, ?_, ?_⟩
        · intro ℓ
          have hℓ := hweak ℓ
          rw [hweak_eval w ℓ] at hℓ
          have hsum_eq : (∑ i : Fin inst.n, (weakCoeff ℓ i w : ℝ) *
              ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1) =
              (vecCommonDenom (r ℓ) : ℝ) *
                ∑ i : Fin inst.n, (r ℓ i : ℝ) * ContactTree.muVec bc.tree.toContactTree.stdZ i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [weakCoeff, alphaFn, hdec, hev, Int.cast_mul, Int.cast_natCast,
              clearDenomInt_cast]
            rw [ContactTree.muVec, bc.tree.toContactTree.lemma_2_9_lengths i]
            ring
          rw [hsum_eq] at hℓ
          have hden_pos : (0 : ℝ) < (vecCommonDenom (r ℓ) : ℝ) :=
            Nat.cast_pos.mpr (vecCommonDenom_pos _)
          exact nonneg_of_mul_nonneg_right hℓ hden_pos
        · have hs := hstrict _ rfl
          rw [hstrict_eval w _ rfl] at hs
          have hsum_eq : (∑ i : Fin inst.n, (strictCoeff i w : ℝ) *
              ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1) =
              (vecCommonDenom rStar : ℝ) *
                ∑ i : Fin inst.n, (rStar i : ℝ) * ContactTree.muVec bc.tree.toContactTree.stdZ i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [strictCoeff, alphaFn, hdec, hev, Int.cast_mul, Int.cast_natCast,
              clearDenomInt_cast]
            rw [ContactTree.muVec, bc.tree.toContactTree.lemma_2_9_lengths i]
            ring
          rw [hsum_eq] at hs
          have hden_pos : (0 : ℝ) < (vecCommonDenom rStar : ℝ) :=
            Nat.cast_pos.mpr (vecCommonDenom_pos _)
          exact pos_of_mul_pos_right hs (le_of_lt hden_pos)
  · rintro ⟨c, r, rStar, hev, hweak, hstrict⟩
    let bc : BoundedCertificate inst := ⟨c.tree.toBounded, c.sides, c.rows⟩
    have hstdZ_eq : bc.toCertificate.tree.stdZ = c.tree.stdZ :=
      funext (c.tree.stdZ_toBounded)
    have hev_bc : evalCertificate inst bc.toCertificate = some (r, rStar) := by
      have hA : polytopeA inst bc.toCertificate.tree bc.toCertificate.tree.stdZ bc.toCertificate.sides =
          polytopeA inst c.tree c.tree.stdZ c.sides := by
        rw [hstdZ_eq]; rfl
      have hB : polytopeB inst bc.toCertificate.tree bc.toCertificate.tree.stdZ bc.toCertificate.sides =
          polytopeB inst c.tree c.tree.stdZ c.sides := by
        rw [hstdZ_eq]; rfl
      unfold evalCertificate at hev ⊢
      rw [hA, hB]
      exact hev
    let w : Fin numBits → Bool := natToBits numBits (equiv bc).1
    have hdec : decodeCert w = some bc := by
      unfold decodeCert
      have hbits : bitsToNat w = (equiv bc).1 :=
        bitsToNat_natToBits (lt_trans (equiv bc).2 hNcert_lt)
      simp only [hbits, (equiv bc).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [hacc_eval w]; simp [accFn, hdec, hev_bc]
    · intro ℓ
      rw [hweak_eval w ℓ]
      have hsum_eq : (∑ i : Fin inst.n, (weakCoeff ℓ i w : ℝ) *
          ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1) =
          (vecCommonDenom (r ℓ) : ℝ) *
            ∑ i : Fin inst.n, (r ℓ i : ℝ) * ContactTree.muVec c.tree.stdZ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [weakCoeff, alphaFn, hdec, hev_bc, Int.cast_mul, Int.cast_natCast,
          clearDenomInt_cast]
        have hmu : ContactTree.muVec c.tree.stdZ i = ‖(bc.tree.toContactTree.stdZ i).toComplex‖ := by
          unfold ContactTree.muVec; rw [← hstdZ_eq]; rfl
        rw [hmu, bc.tree.toContactTree.lemma_2_9_lengths i]
        ring
      rw [hsum_eq]
      exact mul_nonneg (Nat.cast_nonneg _) (hweak ℓ)
    · intro ts hts
      rw [hstrict_eval w ts hts]
      have hsum_eq : (∑ i : Fin inst.n, (strictCoeff i w : ℝ) *
          ∏ e : Fin m, if alphaFn i e w then (inst.edgeVec e).len else 1) =
          (vecCommonDenom rStar : ℝ) *
            ∑ i : Fin inst.n, (rStar i : ℝ) * ContactTree.muVec c.tree.stdZ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [strictCoeff, alphaFn, hdec, hev_bc, Int.cast_mul, Int.cast_natCast,
          clearDenomInt_cast]
        have hmu : ContactTree.muVec c.tree.stdZ i = ‖(bc.tree.toContactTree.stdZ i).toComplex‖ := by
          unfold ContactTree.muVec; rw [← hstdZ_eq]; rfl
        rw [hmu, bc.tree.toContactTree.lemma_2_9_lengths i]
        ring
      rw [hsum_eq]
      exact mul_pos (Nat.cast_pos.mpr (vecCommonDenom_pos _)) hstrict

/-- Theorem 2.12 (`thm:upper`): Explicit reduction `NormalizedConnInstance → LengthProductRowSystem`
whose Gaussian integers are the boundary edge vectors `inst.edgeVec`. -/
noncomputable def connToRowSystem (inst : NormalizedConnInstance) : LengthProductRowSystem :=
  (connToRowSystemBundled inst).1

/-- Theorem 2.12 (`thm:upper`, part 1): `CONN` reduces to `LengthProductRowSystem`. -/
theorem theorem_2_12_conn_to_row_system (inst : NormalizedConnInstance) :
    (connToRowSystem inst).Accepted ↔ ConnAccepted inst :=
  (connToRowSystemBundled inst).2

/-- Theorem 2.12 (`thm:upper`, part 2): Explicit reduction `CONN ≤_m PLL-ETR`,
whose listed pairs are `(1, 0)` and the boundary edge vectors `inst.edgeVec`. -/
noncomputable def connToPLLETR (inst : NormalizedConnInstance) : PLLETRInstance :=
  rowSystemToPLLETR (connToRowSystem inst)

/-- Theorem 2.12 (`thm:upper`): `PLLETR.Accepted (connToPLLETR inst) ↔ ConnAccepted inst`. -/
theorem theorem_2_12_conn_to_plletr (inst : NormalizedConnInstance) :
    PLLETR.Accepted (connToPLLETR inst) ↔ ConnAccepted inst :=
  (lemma_2_11_rows_to_plletr (connToRowSystem inst)).trans (theorem_2_12_conn_to_row_system inst)

end Theorem_2_12

end ConnLean

