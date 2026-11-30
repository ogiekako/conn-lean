import ConnLean.Spec
import ConnLean.UpperBound

/-!
# Triangulation and Normalization Bridge (`ConnLean.Spec` → `ConnLean.UpperBound`)

This file bridges the minimal naive `CONN` specification (`RatSimplePolygon`, `ConnInstance`,
`CONN.Accepted`) in `ConnLean.Spec` to `NormalizedConnInstance` / `ConnAccepted` in
`ConnLean.UpperBound`:

1. `Sized NormalizedConnInstance`: binary encoding size of normalized instances.
2. `commonDenom`: computable common-denominator scaling turning rational polygon vertices
   into `GaussianInt` coordinates with polynomial bit-size growth.
3. Orientation detection (via the lexicographically minimum vertex) and computable
   diagonal-splitting triangulation of any integer-vertex simple polygon into positively-oriented
   `IntTriangle`s using only original vertices.
4. `normalizeConn : ConnInstance → NormalizedConnInstance`, together with:
   - `normalizeConn_accepted_iff : ConnAccepted (normalizeConn inst) ↔ CONN.Accepted inst`
   - `normalizeConn_size_bound : ∃ C d, ∀ inst, Sized.bitSize (normalizeConn inst) ≤ C * (Sized.bitSize inst + 1) ^ d`
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Section 1: `Sized NormalizedConnInstance` and `commonDenom` -/

/-- Bit length of a `GaussianInt`. -/
def gaussianIntBitLen (g : GaussianInt) : ℕ :=
  intBitLen g.re + intBitLen g.im

/-- Bit length of an `IntEdge`. -/
def intEdgeBitLen (e : IntEdge) : ℕ :=
  gaussianIntBitLen e.a + gaussianIntBitLen e.b

/-- Bit length of an `IntTriangle`. -/
def intTriangleBitLen (Δ : IntTriangle) : ℕ :=
  gaussianIntBitLen (Δ.v 0) + gaussianIntBitLen (Δ.v 1) + gaussianIntBitLen (Δ.v 2)

/-- Bit length of a `NormalizedPolygon`. -/
def normalizedPolygonBitLen (P : NormalizedPolygon) : ℕ :=
  1 + P.edges.length + P.triangles.length +
  (P.edges.map intEdgeBitLen).sum + (P.triangles.map intTriangleBitLen).sum

instance : Sized NormalizedConnInstance where
  bitSize inst := 1 + inst.n + ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i)

/-- Product of all vertex coordinate denominators of a `RatSimplePolygon`. -/
def polyDenom (P : RatSimplePolygon) : ℕ :=
  ∏ i : Fin (P.m + 3),
    (P.verts (i.1 : ZMod (P.m + 3))).1.den * (P.verts (i.1 : ZMod (P.m + 3))).2.den

/-- Computable positive common denominator for all vertices in a `ConnInstance`. -/
def commonDenom (inst : ConnInstance) : ℕ :=
  ∏ i : Fin inst.n, polyDenom (inst.pieces i)

lemma polyDenom_pos (P : RatSimplePolygon) : 0 < polyDenom P := by
  unfold polyDenom
  exact Finset.prod_pos fun i _ => Nat.mul_pos (P.verts _).1.den_pos (P.verts _).2.den_pos

lemma commonDenom_pos (inst : ConnInstance) : 0 < commonDenom inst := by
  unfold commonDenom
  exact Finset.prod_pos fun i _ => polyDenom_pos (inst.pieces i)

lemma vert_den_dvd_polyDenom (P : RatSimplePolygon) (k : ZMod (P.m + 3)) :
    (P.verts k).1.den ∣ polyDenom P ∧ (P.verts k).2.den ∣ polyDenom P := by
  haveI : NeZero (P.m + 3) := ⟨Nat.succ_ne_zero _⟩
  let idx : Fin (P.m + 3) := ⟨k.val, k.val_lt⟩
  have hcast : ((idx.1 : ℕ) : ZMod (P.m + 3)) = k := ZMod.natCast_zmod_val k
  have hdvd : (P.verts k).1.den * (P.verts k).2.den ∣ polyDenom P := by
    unfold polyDenom
    have hmem : idx ∈ (Finset.univ : Finset (Fin (P.m + 3))) := Finset.mem_univ idx
    simpa [hcast] using Finset.dvd_prod_of_mem
      (fun i : Fin (P.m + 3) => (P.verts (i.1 : ZMod (P.m + 3))).1.den *
        (P.verts (i.1 : ZMod (P.m + 3))).2.den) hmem
  exact ⟨dvd_trans (dvd_mul_right _ _) hdvd, dvd_trans (dvd_mul_left _ _) hdvd⟩

lemma vert_den_dvd_commonDenom (inst : ConnInstance) (i : Fin inst.n)
    (k : ZMod ((inst.pieces i).m + 3)) :
    ((inst.pieces i).verts k).1.den ∣ commonDenom inst ∧
    ((inst.pieces i).verts k).2.den ∣ commonDenom inst := by
  have hdvd : polyDenom (inst.pieces i) ∣ commonDenom inst := by
    unfold commonDenom
    exact Finset.dvd_prod_of_mem (fun j => polyDenom (inst.pieces j)) (Finset.mem_univ i)
  have h := vert_den_dvd_polyDenom (inst.pieces i) k
  exact ⟨dvd_trans h.1 hdvd, dvd_trans h.2 hdvd⟩

/-- Scale a rational `q` by `D` into an exact integer when `q.den ∣ D`. -/
def scaleRatToInt (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

lemma scaleRatToInt_cast_rat {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((scaleRatToInt D q : ℤ) : ℚ) = (D : ℚ) * q := by
  unfold scaleRatToInt
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hrat : (q.num : ℚ) = q * (q.den : ℚ) := by
    have := q.mul_den_eq_num
    linarith
  push_cast
  calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
      = (q * (q.den : ℚ)) * ((D / q.den : ℕ) : ℚ) := by rw [hrat]
    _ = q * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by ring
    _ = q * (D : ℚ) := by rw [hmul]
    _ = (D : ℚ) * q := by ring

/-- Scale a rational point `(x, y)` by `D` into a `GaussianInt`. -/
def scalePtToGaussian (D : ℕ) (p : ℚ × ℚ) : GaussianInt :=
  ⟨scaleRatToInt D p.1, scaleRatToInt D p.2⟩

/-! ### Bit-length lemmas -/

private lemma natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

private lemma natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hab_lt : a * b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' ha_lt hb_lt
  have hlog : Nat.log 2 (a * b) < Nat.log 2 a + 1 + (Nat.log 2 b + 1) :=
    (Nat.log_lt_iff_lt_pow (by omega) hab).mpr hab_lt
  omega

lemma natBitLen_finset_prod_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    natBitLen (∏ x ∈ s, f x) ≤ 1 + ∑ x ∈ s, natBitLen (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [natBitLen]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := natBitLen_mul_le (f a) (∏ x ∈ s, f x)
    omega

lemma natBitLen_polyDenom_le (P : RatSimplePolygon) :
    natBitLen (polyDenom P) ≤ 1 + Sized.bitSize P := by
  unfold polyDenom
  have h1 := natBitLen_finset_prod_le (Finset.univ : Finset (Fin (P.m + 3)))
    (fun i => (P.verts (i.1 : ZMod (P.m + 3))).1.den * (P.verts (i.1 : ZMod (P.m + 3))).2.den)
  have h2 : ∑ i : Fin (P.m + 3),
      natBitLen ((P.verts (i.1 : ZMod (P.m + 3))).1.den * (P.verts (i.1 : ZMod (P.m + 3))).2.den) ≤
      Sized.bitSize P := by
    calc ∑ i : Fin (P.m + 3),
          natBitLen ((P.verts (i.1 : ZMod (P.m + 3))).1.den * (P.verts (i.1 : ZMod (P.m + 3))).2.den)
        ≤ ∑ i : Fin (P.m + 3),
          (natBitLen (P.verts (i.1 : ZMod (P.m + 3))).1.den +
           natBitLen (P.verts (i.1 : ZMod (P.m + 3))).2.den) :=
          Finset.sum_le_sum fun i _ => natBitLen_mul_le _ _
      _ ≤ ∑ i : Fin (P.m + 3),
          (ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).1 +
           ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold ratBitLen; omega
      _ ≤ Sized.bitSize P := by
          change _ ≤ (P.m + 3) + _
          omega
  omega

lemma natBitLen_commonDenom_le (inst : ConnInstance) :
    natBitLen (commonDenom inst) ≤ 1 + 2 * Sized.bitSize inst := by
  unfold commonDenom
  have h1 := natBitLen_finset_prod_le (Finset.univ : Finset (Fin inst.n))
    (fun i => polyDenom (inst.pieces i))
  have h2 : ∑ i : Fin inst.n, natBitLen (polyDenom (inst.pieces i)) ≤
      inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) := by
    calc ∑ i : Fin inst.n, natBitLen (polyDenom (inst.pieces i))
        ≤ ∑ i : Fin inst.n, (1 + Sized.bitSize (inst.pieces i)) :=
          Finset.sum_le_sum fun i _ => natBitLen_polyDenom_le (inst.pieces i)
      _ = inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  change _ ≤ 1 + 2 * (inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i))
  omega

lemma intBitLen_scaleRatToInt_le (D : ℕ) (q : ℚ) :
    intBitLen (scaleRatToInt D q) ≤ ratBitLen q + natBitLen D := by
  unfold ratBitLen intBitLen scaleRatToInt
  have habs : (q.num * ((D / q.den : ℕ) : ℤ)).natAbs ≤ q.num.natAbs * D := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self D q.den)
  have h1 := natBitLen_mono habs
  have h2 := natBitLen_mul_le q.num.natAbs D
  omega

lemma gaussianIntBitLen_scalePtToGaussian_le (D : ℕ) (p : ℚ × ℚ) :
    gaussianIntBitLen (scalePtToGaussian D p) ≤ ratBitLen p.1 + ratBitLen p.2 + 2 * natBitLen D := by
  simp only [gaussianIntBitLen, scalePtToGaussian]
  have h1 := intBitLen_scaleRatToInt_le D p.1
  have h2 := intBitLen_scaleRatToInt_le D p.2
  omega

/-! ## Section 2: `Plane ↔ ℂ` Bridge and Triangle Interior Characterization -/

/-- Convert a point in `Schoenflies.Plane` to `ℂ`. -/
noncomputable def planeToComplex (x : Plane) : ℂ := ⟨x 0, x 1⟩

/-- Convert a point in `ℂ` to `Schoenflies.Plane`. -/
noncomputable def complexToPlane (z : ℂ) : Plane := Plane.mk z.re z.im

/-- Embed a `GaussianInt` into `Schoenflies.Plane`. -/
noncomputable def gaussianIntToPlane (g : GaussianInt) : Plane := Plane.mk (g.re : ℝ) (g.im : ℝ)

@[simp] lemma planeToComplex_re (x : Plane) : (planeToComplex x).re = x 0 := rfl
@[simp] lemma planeToComplex_im (x : Plane) : (planeToComplex x).im = x 1 := rfl
@[simp] lemma complexToPlane_zero (z : ℂ) : complexToPlane z 0 = z.re := rfl
@[simp] lemma complexToPlane_one (z : ℂ) : complexToPlane z 1 = z.im := rfl
@[simp] lemma gaussianIntToPlane_zero (g : GaussianInt) : gaussianIntToPlane g 0 = (g.re : ℝ) := rfl
@[simp] lemma gaussianIntToPlane_one (g : GaussianInt) : gaussianIntToPlane g 1 = (g.im : ℝ) := rfl

lemma planeToComplex_complexToPlane (z : ℂ) : planeToComplex (complexToPlane z) = z := by
  apply Complex.ext <;> rfl

lemma complexToPlane_planeToComplex (x : Plane) : complexToPlane (planeToComplex x) = x := by
  ext i; fin_cases i <;> rfl

lemma planeToComplex_injective : Function.Injective planeToComplex :=
  Function.LeftInverse.injective complexToPlane_planeToComplex

lemma complexToPlane_injective : Function.Injective complexToPlane :=
  Function.LeftInverse.injective planeToComplex_complexToPlane

lemma planeToComplex_gaussianInt (g : GaussianInt) :
    planeToComplex (gaussianIntToPlane g) = g.toComplex := by
  apply Complex.ext <;> rfl

lemma complexToPlane_gaussianInt (g : GaussianInt) :
    complexToPlane g.toComplex = gaussianIntToPlane g := by
  ext i; fin_cases i <;> rfl

lemma planeToComplex_add (x y : Plane) :
    planeToComplex (x + y) = planeToComplex x + planeToComplex y := by
  apply Complex.ext <;> simp [planeToComplex]

lemma planeToComplex_sub (x y : Plane) :
    planeToComplex (x - y) = planeToComplex x - planeToComplex y := by
  apply Complex.ext <;> simp [planeToComplex]

lemma planeToComplex_smul (c : ℝ) (x : Plane) :
    planeToComplex (c • x) = (c : ℂ) * planeToComplex x := by
  apply Complex.ext <;> simp [planeToComplex]

lemma ccross_planeToComplex (u v : Plane) :
    ccross (planeToComplex u) (planeToComplex v) = Plane.det u v := by
  simp [ccross, Plane.det, planeToComplex]

lemma cdot_planeToComplex (u v : Plane) :
    cdot (planeToComplex u) (planeToComplex v) = u 0 * v 0 + u 1 * v 1 := by
  simp [cdot, planeToComplex]

lemma gaussianIntToPlane_sub (a b : GaussianInt) :
    gaussianIntToPlane (a - b) = gaussianIntToPlane a - gaussianIntToPlane b := by
  ext i; fin_cases i <;> simp [gaussianIntToPlane]

lemma det_gaussianIntToPlane (a b : GaussianInt) :
    Plane.det (gaussianIntToPlane a) (gaussianIntToPlane b) =
      ccross a.toComplex b.toComplex := by
  simp [Plane.det, ccross, gaussianIntToPlane]

lemma planeToComplex_rigidMotion_apply (M : PlaneRigidMotion) (x : Plane) :
    planeToComplex (M.apply x) =
      planeToComplex M.trans + planeToComplex M.rot * planeToComplex x := by
  apply Complex.ext
  · simp [planeToComplex, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]; ring
  · simp [planeToComplex, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]; ring

lemma norm_planeToComplex_rot (M : PlaneRigidMotion) :
    ‖planeToComplex M.rot‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [planeToComplex_re, planeToComplex_im, M.rot_unit, Real.sqrt_one]

/-- Convert a `PlaneRigidMotion` family into a `Placement`. -/
noncomputable def rigidMotionsToPlacement {n : ℕ} (M : Fin n → PlaneRigidMotion) : Placement n where
  t i := planeToComplex (M i).trans
  R i := planeToComplex (M i).rot
  R_unit i := norm_planeToComplex_rot (M i)

/-- Convert a `Placement` into a `PlaneRigidMotion` family. -/
noncomputable def placementToRigidMotions {n : ℕ} (pl : Placement n) : Fin n → PlaneRigidMotion :=
  fun i =>
    { rot := complexToPlane (pl.R i)
      rot_unit := by
        have h := Complex.sq_norm (pl.R i)
        rw [pl.R_unit i, one_pow, Complex.normSq_apply] at h
        simp only [complexToPlane_zero, complexToPlane_one]
        linarith
      trans := complexToPlane (pl.t i) }

lemma rigidMotionsToPlacement_placementToRigidMotions {n : ℕ} (pl : Placement n) :
    rigidMotionsToPlacement (placementToRigidMotions pl) = pl := by
  cases pl
  simp only [rigidMotionsToPlacement, placementToRigidMotions, Placement.mk.injEq]
  exact ⟨funext fun i => planeToComplex_complexToPlane _,
         funext fun i => planeToComplex_complexToPlane _⟩

lemma placePt_eq_planeToComplex_apply (M : PlaneRigidMotion) (p : GaussianInt) :
    placePt (planeToComplex M.trans) (planeToComplex M.rot) p =
      planeToComplex (M.apply (gaussianIntToPlane p)) := by
  rw [placePt, planeToComplex_rigidMotion_apply, planeToComplex_gaussianInt]

/-- Open interior of an `IntTriangle` in `Schoenflies.Plane`. -/
def IntTriangle.planeOpenInterior (Δ : IntTriangle) : Set Plane :=
  let a := gaussianIntToPlane (Δ.v 0)
  let b := gaussianIntToPlane (Δ.v 1)
  let c := gaussianIntToPlane (Δ.v 2)
  {p : Plane | 0 < Plane.det (b - a) (p - a) ∧
               0 < Plane.det (c - b) (p - b) ∧
               0 < Plane.det (a - c) (p - c)}

lemma IntTriangle.openInterior_eq_image_planeOpenInterior (Δ : IntTriangle) (M : PlaneRigidMotion) :
    Δ.openInterior (planeToComplex M.trans) (planeToComplex M.rot) =
      planeToComplex '' (M.apply '' Δ.planeOpenInterior) := by
  have hR : ‖planeToComplex M.rot‖ = 1 := norm_planeToComplex_rot M
  have hmul : ∀ u v : ℂ, cdot (-Complex.I * planeToComplex M.rot * u) (planeToComplex M.rot * v) =
      -ccross u v := by
    intro u v
    have h1 : -Complex.I * planeToComplex M.rot * u = planeToComplex M.rot * (-Complex.I * u) := by
      ring
    rw [h1, cdot_mul_unit _ _ _ hR, cdot_neg_I_mul_left]
  ext z
  rw [← planeToComplex_complexToPlane z]
  set y := complexToPlane z
  rw [← M.right_inv y]
  set p := M.inv.apply y
  simp only [Set.mem_image, planeToComplex_injective.eq_iff, M.isometry.injective.eq_iff,
    exists_eq_right]
  have hside : ∀ k : Fin 3,
      cdot (-Complex.I * planeToComplex M.rot * (Δ.sideVec k).toComplex)
        (planeToComplex (M.apply p) -
          placePt (planeToComplex M.trans) (planeToComplex M.rot) (Δ.v k)) =
      -Plane.det (gaussianIntToPlane (Δ.sideVec k)) (p - gaussianIntToPlane (Δ.v k)) := by
    intro k
    rw [placePt_eq_planeToComplex_apply, ← planeToComplex_sub, M.apply_sub]
    have hrot : planeToComplex (M.rotApply (p - gaussianIntToPlane (Δ.v k))) =
        planeToComplex M.rot * planeToComplex (p - gaussianIntToPlane (Δ.v k)) := by
      apply Complex.ext
      · simp [planeToComplex, PlaneRigidMotion.rotApply]
      · simp [planeToComplex, PlaneRigidMotion.rotApply]; ring
    rw [hrot, hmul, ← planeToComplex_gaussianInt, ccross_planeToComplex]
  constructor
  · intro hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    rw [hside 0] at h0
    rw [hside 1] at h1
    rw [hside 2] at h2
    simp only [IntTriangle.sideVec, gaussianIntToPlane_sub] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ k
    rw [hside k]
    fin_cases k
    · change -(gaussianIntToPlane (Δ.v 1 - Δ.v 0)).det (p - gaussianIntToPlane (Δ.v 0)) < 0
      rw [gaussianIntToPlane_sub]; linarith
    · change -(gaussianIntToPlane (Δ.v 2 - Δ.v 1)).det (p - gaussianIntToPlane (Δ.v 1)) < 0
      rw [gaussianIntToPlane_sub]; linarith
    · change -(gaussianIntToPlane (Δ.v 0 - Δ.v 2)).det (p - gaussianIntToPlane (Δ.v 2)) < 0
      rw [gaussianIntToPlane_sub]; linarith

/-- Barycentric decomposition of any point `p` with respect to a nondegenerate triangle `(a, b, c)`. -/
lemma barycentric_coords {a b c : Plane} (hD : Plane.det (b - a) (c - a) ≠ 0) (p : Plane) :
    let D := Plane.det (b - a) (c - a)
    let l0 := Plane.det (c - b) (p - b) / D
    let l1 := Plane.det (a - c) (p - c) / D
    let l2 := Plane.det (b - a) (p - a) / D
    l0 + l1 + l2 = 1 ∧ l0 • a + l1 • b + l2 • c = p := by
  dsimp only
  set D := Plane.det (b - a) (c - a)
  constructor
  · have hsum : Plane.det (c - b) (p - b) + Plane.det (a - c) (p - c) + Plane.det (b - a) (p - a) = D := by
      simp only [D, Plane.det, Plane.sub_apply]; ring
    field_simp [hD]
    linarith
  · ext i
    fin_cases i
    · change (Plane.det (c - b) (p - b) / D) * a 0 + (Plane.det (a - c) (p - c) / D) * b 0 +
          (Plane.det (b - a) (p - a) / D) * c 0 = p 0
      field_simp [hD]
      simp only [D, Plane.det, Plane.sub_apply]; ring
    · change (Plane.det (c - b) (p - b) / D) * a 1 + (Plane.det (a - c) (p - c) / D) * b 1 +
          (Plane.det (b - a) (p - a) / D) * c 1 = p 1
      field_simp [hD]
      simp only [D, Plane.det, Plane.sub_apply]; ring

/-- For a CCW `IntTriangle`, `planeOpenInterior` coincides with `Schoenflies.inside` of the
corresponding `Schoenflies.triangle`. -/
lemma IntTriangle.planeOpenInterior_eq_inside (Δ : IntTriangle) :
    let a := gaussianIntToPlane (Δ.v 0)
    let b := gaussianIntToPlane (Δ.v 1)
    let c := gaussianIntToPlane (Δ.v 2)
    have hpos : 0 < Plane.det (b - a) (c - a) := by
      simpa [a, b, c, ← gaussianIntToPlane_sub, det_gaussianIntToPlane] using Δ.posArea
    Δ.planeOpenInterior = Schoenflies.inside (Schoenflies.triangle (ne_of_gt hpos)).carrier := by
  intro a b c hpos
  set T := Schoenflies.triangle (ne_of_gt hpos)
  set U := Δ.planeOpenInterior
  set D := Plane.det (b - a) (c - a)
  have hD : D ≠ 0 := ne_of_gt hpos
  -- Step 1: `U` is open
  have hcont_det : ∀ u q : Plane, Continuous (fun p : Plane => Plane.det u (p - q)) := fun u q => by
    have hfun : (fun p : Plane => Plane.det u (p - q)) =
        (fun p : Plane => u 0 * (p 1 - q 1) - u 1 * (p 0 - q 0)) := by
      funext p; simp [Plane.det]
    rw [hfun]
    fun_prop
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (hcont_det (b - a) a)).inter
      ((isOpen_lt continuous_const (hcont_det (c - b) b)).inter
       (isOpen_lt continuous_const (hcont_det (a - c) c)))
  -- Step 2: `U` is convex, hence preconnected
  have hU_conv : Convex ℝ U := by
    intro x hx y hy s t hs ht hst
    have hlin : ∀ u q : Plane, Plane.det u ((s • x + t • y) - q) =
        s * Plane.det u (x - q) + t * Plane.det u (y - q) := by
      intro u q
      have hsub : (s • x + t • y) - q = s • (x - q) + t • (y - q) := by
        ext i; simp only [Plane.sub_apply, Plane.add_apply, Plane.smul_apply]
        linear_combination q i * hst
      rw [hsub, Plane.det_add_right, Plane.det_smul_right, Plane.det_smul_right]
    have hcomb_pos : ∀ {A B : ℝ}, 0 < A → 0 < B → 0 < s * A + t * B := by
      intro A B hA hB
      by_cases hs0 : s = 0
      · subst hs0; simp only [zero_mul, zero_add]; nlinarith
      · nlinarith [lt_of_le_of_ne hs (Ne.symm hs0)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlin]; exact hcomb_pos hx.1 hy.1
    · rw [hlin]; exact hcomb_pos hx.2.1 hy.2.1
    · rw [hlin]; exact hcomb_pos hx.2.2 hy.2.2
  -- Step 3: `U` is nonempty (contains the centroid)
  have hcent : ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · have : Plane.det (b - a) (((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) - a) = D / 3 := by
        simp only [D, Plane.det, Plane.sub_apply, Plane.add_apply, Plane.smul_apply]; ring
      linarith
    · have : Plane.det (c - b) (((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) - b) = D / 3 := by
        simp only [D, Plane.det, Plane.sub_apply, Plane.add_apply, Plane.smul_apply]; ring
      linarith
    · have : Plane.det (a - c) (((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) - c) = D / 3 := by
        simp only [D, Plane.det, Plane.sub_apply, Plane.add_apply, Plane.smul_apply]; ring
      linarith
  -- Step 4: `U ⊆ T.carrierᶜ`
  have hU_compl : U ⊆ T.carrierᶜ := by
    intro p hp hcar
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hcar
    obtain ⟨i, hi⟩ := hcar
    rw [ClosedPolygon.edge, segment_eq_image' ℝ] at hi
    obtain ⟨t, _, rfl⟩ := hi
    fin_cases i
    · have h0 : Plane.det (b - a) (a + t • (b - a) - a) = 0 := by
        simp [Plane.det]; ring
      exact lt_irrefl 0 (h0 ▸ hp.1)
    · have h0 : Plane.det (c - b) (b + t • (c - b) - b) = 0 := by
        simp [Plane.det]; ring
      exact lt_irrefl 0 (h0 ▸ hp.2.1)
    · have h0 : Plane.det (a - c) (c + t • (a - c) - c) = 0 := by
        simp [Plane.det]; ring
      exact lt_irrefl 0 (h0 ▸ hp.2.2)
  -- Step 5: `frontier U ⊆ T.carrier`
  have hfront : frontier U ⊆ T.carrier := by
    intro p hp
    have hcl : p ∈ closure U := hp.1
    have hnot : p ∉ U := by
      have h2 := hp.2
      rwa [hU_open.interior_eq] at h2
    have hge0 : 0 ≤ Plane.det (b - a) (p - a) :=
      isClosed_le continuous_const (hcont_det (b - a) a) |>.closure_subset_iff.mpr
        (fun x hx => le_of_lt hx.1) hcl
    have hge1 : 0 ≤ Plane.det (c - b) (p - b) :=
      isClosed_le continuous_const (hcont_det (c - b) b) |>.closure_subset_iff.mpr
        (fun x hx => le_of_lt hx.2.1) hcl
    have hge2 : 0 ≤ Plane.det (a - c) (p - c) :=
      isClosed_le continuous_const (hcont_det (a - c) c) |>.closure_subset_iff.mpr
        (fun x hx => le_of_lt hx.2.2) hcl
    have hzero : Plane.det (b - a) (p - a) = 0 ∨ Plane.det (c - b) (p - b) = 0 ∨
        Plane.det (a - c) (p - c) = 0 := by
      by_contra h
      push Not at h
      exact hnot ⟨lt_of_le_of_ne hge0 (Ne.symm h.1),
                  lt_of_le_of_ne hge1 (Ne.symm h.2.1),
                  lt_of_le_of_ne hge2 (Ne.symm h.2.2)⟩
    obtain ⟨hsum, hcomb⟩ := barycentric_coords hD p
    set l0 := Plane.det (c - b) (p - b) / D
    set l1 := Plane.det (a - c) (p - c) / D
    set l2 := Plane.det (b - a) (p - a) / D
    have hl0 : 0 ≤ l0 := div_nonneg hge1 hpos.le
    have hl1 : 0 ≤ l1 := div_nonneg hge2 hpos.le
    have hl2 : 0 ≤ l2 := div_nonneg hge0 hpos.le
    rw [ClosedPolygon.carrier, Set.mem_iUnion]
    rcases hzero with hz | hz | hz
    · refine ⟨0, ?_⟩
      have hl20 : l2 = 0 := by simp [l2, hz]
      refine ⟨l0, l1, hl0, hl1, by linarith, ?_⟩
      simpa [T, Schoenflies.triangle, ClosedPolygon.edge, hl20] using hcomb
    · refine ⟨1, ?_⟩
      have hl00 : l0 = 0 := by simp [l0, hz]
      have hv1 : T.vertex 1 = b := rfl
      have hv2 : T.vertex (1 + 1) = c := rfl
      rw [ClosedPolygon.edge, hv1, hv2]
      refine ⟨l1, l2, hl1, hl2, by linarith, ?_⟩
      simpa [hl00] using hcomb
    · refine ⟨2, ?_⟩
      have hl10 : l1 = 0 := by simp [l1, hz]
      have hv2 : T.vertex 2 = c := rfl
      have hv0 : T.vertex (2 + 1) = a := rfl
      rw [ClosedPolygon.edge, hv2, hv0]
      refine ⟨l2, l0, hl2, hl0, by linarith, ?_⟩
      have hcomb' : l2 • c + l0 • a = p := by
        have := hcomb
        simp only [hl10, zero_smul, add_zero] at this
        rwa [add_comm] at this
      exact hcomb'
  -- Step 6: `U` is a bounded connected component of `T.carrierᶜ`, hence equals `inside T.carrier`
  set z₀ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hcomp : connectedComponentIn T.carrierᶜ z₀ = U := by
    refine Plane.connectedComponentIn_eq_of_frontier_disjoint hU_open hU_conv.isPreconnected
      hU_compl ?_ hcent
    exact Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwf, hwc⟩ => hwc (hfront hwf)
  have hU_bdd : IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖a‖ + ‖b‖ + ‖c‖, fun p hp => ?_⟩
    obtain ⟨hsum, hcomb⟩ := barycentric_coords hD p
    set l0 := Plane.det (c - b) (p - b) / D
    set l1 := Plane.det (a - c) (p - c) / D
    set l2 := Plane.det (b - a) (p - a) / D
    have hl0 : 0 ≤ l0 := div_nonneg hp.2.1.le hpos.le
    have hl1 : 0 ≤ l1 := div_nonneg hp.2.2.le hpos.le
    have hl2 : 0 ≤ l2 := div_nonneg hp.1.le hpos.le
    have hl01 : l0 ≤ 1 := by linarith
    have hl11 : l1 ≤ 1 := by linarith
    have hl21 : l2 ≤ 1 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, ← hcomb]
    calc ‖l0 • a + l1 • b + l2 • c‖
        ≤ ‖l0 • a + l1 • b‖ + ‖l2 • c‖ := norm_add_le _ _
      _ ≤ ‖l0 • a‖ + ‖l1 • b‖ + ‖l2 • c‖ := by linarith [norm_add_le (l0 • a) (l1 • b)]
      _ = l0 * ‖a‖ + l1 * ‖b‖ + l2 * ‖c‖ := by
          simp only [norm_smul, Real.norm_of_nonneg hl0, Real.norm_of_nonneg hl1,
            Real.norm_of_nonneg hl2]
      _ ≤ 1 * ‖a‖ + 1 * ‖b‖ + 1 * ‖c‖ := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
      _ = ‖a‖ + ‖b‖ + ‖c‖ := by ring
  rcases T.connectedComponentIn_eq_inside_or_outside (hU_compl hcent) with hin | hout
  · exact hcomp.symm.trans hin
  · exfalso
    exact T.isSeparating_carrier.not_isBounded_outside (hout ▸ hcomp ▸ hU_bdd)

/-! ## Section 3: Polygon Orientation (CCW vs CW) via Lex-Min Vertex -/

/-- Integer 2D cross product `u.re * v.im - u.im * v.re`. -/
def intCross (u v : GaussianInt) : ℤ :=
  u.re * v.im - u.im * v.re

lemma intCross_cast_real (u v : GaussianInt) :
    (intCross u v : ℝ) = Plane.det (gaussianIntToPlane u) (gaussianIntToPlane v) := by
  simp [intCross, Plane.det, gaussianIntToPlane]

/-- Reverse the cyclic vertex order of a `ClosedPolygon m` via `i ↦ -i`. -/
def reversePolygon {m : ℕ} (P : ClosedPolygon m) : ClosedPolygon m where
  vertex i := P.vertex (-i)
  vertex_inj i j hij := neg_inj.mp (P.vertex_inj hij)
  edges_meet i j hij := by
    have hneg : ∀ k : ZMod (m + 3),
        segment ℝ (P.vertex (-k)) (P.vertex (-(k + 1))) = P.edge (-k - 1) := by
      intro k
      rw [ClosedPolygon.edge, segment_symm]
      have hk1 : -k - 1 + 1 = -k := by ring
      have hk2 : -(k + 1) = -k - 1 := by ring
      rw [hk1, hk2]
    rw [hneg i, hneg j]
    have hij' : -i - 1 ≠ -j - 1 := by
      intro h; apply hij; linear_combination -h
    intro x hx
    rcases P.edges_meet (-i - 1) (-j - 1) hij' hx with h | h
    · right; rw [show -(i + 1) = -i - 1 by ring]; exact h
    · left; rw [show -i - 1 + 1 = -i by ring] at h; exact h
  corner i := by
    have h1 : -(i - 1) = -i + 1 := by ring
    have h2 : -(i + 1) = -i - 1 := by ring
    rw [h1, h2, Plane.det_comm]
    exact neg_ne_zero.mpr (P.corner (-i))

lemma edge_reversePolygon {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3)) :
    (reversePolygon P).edge i = P.edge (-i - 1) := by
  rw [ClosedPolygon.edge, ClosedPolygon.edge, segment_symm]
  simp only [reversePolygon]
  have hk1 : -i - 1 + 1 = -i := by ring
  have hk2 : -(i + 1) = -i - 1 := by ring
  rw [hk1, hk2]

lemma carrier_reversePolygon {m : ℕ} (P : ClosedPolygon m) :
    (reversePolygon P).carrier = P.carrier := by
  ext x
  simp only [ClosedPolygon.carrier, Set.mem_iUnion, edge_reversePolygon]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨-i - 1, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨-j - 1, ?_⟩
    have : -(-j - 1) - 1 = j := by ring
    rwa [this]

/-- A `ClosedPolygon` is counterclockwise (CCW) if the left collar track of every `StripData`
lies in its bounded interior. -/
def IsCCW {m : ℕ} (P : ClosedPolygon m) : Prop :=
  ∃ D : StripData P, D.sideL ⊆ Schoenflies.inside P.carrier

lemma stripData_sides_dichotomy {m : ℕ} (P : ClosedPolygon m) (D : StripData P) :
    (D.sideL ⊆ Schoenflies.inside P.carrier ∧ D.sideR ⊆ Schoenflies.outside P.carrier) ∨
    (D.sideR ⊆ Schoenflies.inside P.carrier ∧ D.sideL ⊆ Schoenflies.outside P.carrier) := by
  have hsub : ∀ S : Set Plane, S.Nonempty → IsPreconnected S → S ⊆ P.carrierᶜ →
      S ⊆ Schoenflies.inside P.carrier ∨ S ⊆ Schoenflies.outside P.carrier := by
    intro S ⟨z, hz⟩ hconn hcompl
    have hcomp := hconn.subset_connectedComponentIn hz hcompl
    rcases P.connectedComponentIn_eq_inside_or_outside (hcompl hz) with hin | hout
    · exact Or.inl (hin ▸ hcomp)
    · exact Or.inr (hout ▸ hcomp)
  have hL := hsub D.sideL D.isConnected_sideL.nonempty D.isConnected_sideL.isPreconnected
    (ClosedPolygon.sideL_subset_compl D)
  have hR := hsub D.sideR D.isConnected_sideR.nonempty D.isConnected_sideR.isPreconnected
    (ClosedPolygon.sideR_subset_compl D)
  obtain ⟨zL, hzL⟩ := D.isConnected_sideL.nonempty
  obtain ⟨zR, hzR⟩ := D.isConnected_sideR.nonempty
  have hne := P.connectedComponentIn_ne_of_mem_sides D hzL hzR
  rcases hL with hLin | hLout <;> rcases hR with hRin | hRout
  · exfalso
    have h1 := P.isSeparating_carrier.connectedComponentIn_eq_inside (hLin hzL)
    have h2 := P.isSeparating_carrier.connectedComponentIn_eq_inside (hRin hzR)
    exact hne (h1.trans h2.symm)
  · exact Or.inl ⟨hLin, hRout⟩
  · exact Or.inr ⟨hRin, hLout⟩
  · exfalso
    have h1 := P.isSeparating_carrier.connectedComponentIn_eq_outside (hLout hzL)
    have h2 := P.isSeparating_carrier.connectedComponentIn_eq_outside (hRout hzR)
    exact hne (h1.trans h2.symm)

/-- Along any open edge of a `ClosedPolygon`, the interior side (left vs. right of `tang e`)
is consistent with `D.sideL` at every interior parameter `0 < c < P.len e`. -/
lemma local_half_balls_of_sideL {m : ℕ} (P : ClosedPolygon m) (D : StripData P)
    (e : ZMod (m + 3)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < P.len e) :
    ∃ r > 0,
      let x := P.pt e c
      let u := P.tang e
      let a := P.vertex e
      let Hpos := ball x r ∩ {y | 0 < coordAcross a u y}
      let Hneg := ball x r ∩ {y | coordAcross a u y < 0}
      (ball x r ∩ P.carrier ⊆ P.edge e) ∧
      (∀ y ∈ ball x r, coordAcross a u y = 0 → y ∈ P.edge e) ∧
      ((D.sideL ⊆ Schoenflies.inside P.carrier →
          Hpos ⊆ Schoenflies.inside P.carrier ∧ Hneg ⊆ Schoenflies.outside P.carrier) ∧
       (D.sideL ⊆ Schoenflies.outside P.carrier →
          Hneg ⊆ Schoenflies.inside P.carrier ∧ Hpos ⊆ Schoenflies.outside P.carrier)) := by
  obtain ⟨r, hr, hcar, hzero, hside⟩ := ClosedPolygon.local_half_balls P e hc0 hc1
  refine ⟨r, hr, hcar, hzero, ?_⟩
  -- Connect `(c, ε)` to `(P.len e / 2, ε)` by a thin open rectangle on the `coordAcross > 0` side
  let cmid : ℝ := P.len e / 2
  have hlen : 0 < P.len e := ClosedPolygon.len_pos
  have hcmid0 : 0 < cmid := by dsimp only [cmid]; positivity
  have hcmid1 : cmid < P.len e := by dsimp only [cmid]; linarith
  let lo : ℝ := min c cmid
  let hi : ℝ := max c cmid
  have hlo0 : 0 < lo := lt_min hc0 hcmid0
  have hhi1 : hi < P.len e := max_lt hc1 hcmid1
  let Kseg : Set Plane := segment ℝ (P.pt e lo) (P.pt e hi)
  let Kother : Set Plane := ⋃ e' ∈ ({e' : ZMod (m + 3) | e' ≠ e} : Set _), P.edge e'
  have hKseg_comp : IsCompact Kseg := isCompact_segment _ _
  have hKother_comp : IsCompact Kother :=
    (Set.toFinite _).isCompact_biUnion fun e' _ => isCompact_segment _ _
  have hdisj_K : Disjoint Kseg Kother := by
    rw [Set.disjoint_left]
    intro z hzseg hzoth
    dsimp only [Kseg] at hzseg
    rw [segment_eq_image' ℝ] at hzseg
    obtain ⟨t, ht, rfl⟩ := hzseg
    have hze : P.pt e lo + t • (P.pt e hi - P.pt e lo) = P.pt e (lo + t * (hi - lo)) := by
      simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
      module
    have hparam_pos : 0 < lo + t * (hi - lo) := by
      have : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
      nlinarith [ht.1]
    have hparam_lt : lo + t * (hi - lo) < P.len e := by
      have : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
      nlinarith [ht.2]
    have hmem_e : P.pt e (lo + t * (hi - lo)) ∈ P.edge e :=
      ClosedPolygon.pt_mem_edge ⟨hparam_pos.le, hparam_lt.le⟩
    dsimp only at hzoth
    rw [hze] at hzoth
    simp only [Kother, Set.mem_iUnion, Set.mem_setOf_eq] at hzoth
    obtain ⟨e', he', hze'⟩ := hzoth
    rcases P.edges_meet e e' he'.symm ⟨hmem_e, hze'⟩ with h | h
    · have := congrArg (coordAlong (P.vertex e) (P.tang e)) h
      simp only [ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at this
      have ha0 : coordAlong (P.vertex e) (P.tang e) (P.vertex e) = 0 := by simp [coordAlong]
      linarith
    · have := congrArg (coordAlong (P.vertex e) (P.tang e)) h
      rw [← ClosedPolygon.pt_len (P := P) (i := e)] at this
      simp only [ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at this
      linarith
  have hthick : ∃ δ > 0, ∀ z ∈ Kseg, ∀ y ∈ ball z δ, y ∉ Kother := by
    have hopen : IsOpen Kotherᶜ := hKother_comp.isClosed.isOpen_compl
    have hsub : Kseg ⊆ Kotherᶜ := Set.disjoint_left.mp hdisj_K
    obtain ⟨δ, hδ, hth⟩ := hKseg_comp.exists_thickening_subset_open hopen hsub
    refine ⟨δ, hδ, fun z hz y hy => hth ?_⟩
    exact Metric.mem_thickening_iff.mpr ⟨z, hz, hy⟩
  obtain ⟨δ, hδ, hball_other⟩ := hthick
  have hηpos : 0 < min D.lam D.rho := lt_min D.lam_pos D.rho_pos
  have h4 := D.four_lam_lt_len e
  have hlow : 2 * D.lam ≤ cmid := by dsimp only [cmid]; linarith
  have hhigh : cmid ≤ P.len e - 2 * D.lam := by dsimp only [cmid]; linarith
  obtain ⟨-, -, hmidL, -⟩ := D.local_two_sided (i := e) hlow hhigh hηpos le_rfl
  let s : ℝ := min (min (r / 2) (δ / 2)) (min D.lam D.rho / 2)
  have hs : 0 < s := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hs_r : s < r := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hs_δ : s < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hs_η : s ≤ min D.lam D.rho / 2 := min_le_right _ _
  -- The segment from `P.off e c s` to `P.off e cmid s` is disjoint from `P.carrier`
  have hseg_compl : segment ℝ (P.off e c s) (P.off e cmid s) ⊆ P.carrierᶜ := by
    intro y hy hycar
    rw [segment_eq_image' ℝ] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    dsimp only at hycar
    have hyoff : P.off e c s + t • (P.off e cmid s - P.off e c s) = P.off e (c + t * (cmid - c)) s := by
      simp only [ClosedPolygon.off]; module
    rw [hyoff] at hycar
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hycar
    obtain ⟨e', hye'⟩ := hycar
    by_cases he' : e' = e
    · subst he'
      rw [ClosedPolygon.mem_edge_iff] at hye'
      obtain ⟨t', -, hEq⟩ := hye'
      have hca := congrArg (coordAcross (P.vertex e') (P.tang e')) hEq
      simp only [ClosedPolygon.pt, ClosedPolygon.coordAcross_off] at hca
      linarith
    · have hparam_lo : lo ≤ c + t * (cmid - c) := by
        have h1 : lo ≤ c := min_le_left _ _
        have h2 : lo ≤ cmid := min_le_right _ _
        nlinarith [ht.1, ht.2]
      have hparam_hi : c + t * (cmid - c) ≤ hi := by
        have h1 : c ≤ hi := le_max_left _ _
        have h2 : cmid ≤ hi := le_max_right _ _
        nlinarith [ht.1, ht.2]
      have hz_Kseg : P.pt e (c + t * (cmid - c)) ∈ Kseg := by
        have : P.pt e (c + t * (cmid - c)) ∈ segment ℝ (P.pt e lo) (P.pt e hi) := by
          by_cases hlh : lo = hi
          · have heq : c + t * (cmid - c) = lo := by linarith
            rw [heq]; exact left_mem_segment ℝ _ _
          · have hlt : lo < hi := lt_of_le_of_ne (le_trans hparam_lo hparam_hi) hlh
            rw [segment_eq_image' ℝ]
            refine ⟨(c + t * (cmid - c) - lo) / (hi - lo),
              ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
            simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
            have hne : hi - lo ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
            have hscal : lo + (c + t * (cmid - c) - lo) / (hi - lo) * (hi - lo) =
                c + t * (cmid - c) := by field_simp [hne]; ring
            have hmod : P.vertex e + lo • P.tang e +
                ((c + t * (cmid - c) - lo) / (hi - lo)) •
                  (P.vertex e + hi • P.tang e - (P.vertex e + lo • P.tang e)) =
                P.vertex e + (lo + (c + t * (cmid - c) - lo) / (hi - lo) * (hi - lo)) • P.tang e := by
              module
            rw [hmod, hscal]
        exact this
      have hdist : P.off e (c + t * (cmid - c)) s ∈ ball (P.pt e (c + t * (cmid - c))) δ := by
        rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]; exact hs_δ
      exact hball_other _ hz_Kseg _ hdist (Set.mem_biUnion he' hye')
  -- Also `P.off e cmid s ∈ D.sideL` via `local_two_sided`
  have hmid_s_L : P.off e cmid s ∈ D.sideL := by
    obtain ⟨-, hsides, -, -⟩ := D.local_two_sided (i := e) hlow hhigh hηpos le_rfl
    have hball : P.off e cmid s ∈ ball (P.pt e cmid) (min D.lam D.rho) := by
      rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]; linarith
    have hnot : P.off e cmid s ∉ P.carrier := hseg_compl (right_mem_segment ℝ _ _)
    rcases hsides _ hball hnot with ⟨-, hL⟩ | ⟨hneg, -⟩
    · exact hL
    · simp only [ClosedPolygon.coordAcross_off] at hneg; linarith
  -- And `P.off e c s ∈ Hpos`
  have hc_s_Hpos : P.off e c s ∈ ball (P.pt e c) r ∩ {y | 0 < coordAcross (P.vertex e) (P.tang e) y} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]; exact hs_r
    · simp only [Set.mem_setOf_eq, ClosedPolygon.coordAcross_off]; exact hs
  -- Since `P.off e c s` and `P.off e cmid s` lie in the same connected component of `P.carrierᶜ`:
  have hsame : connectedComponentIn P.carrierᶜ (P.off e c s) =
      connectedComponentIn P.carrierᶜ (P.off e cmid s) := by
    have hconv := (convex_segment (P.off e c s) (P.off e cmid s)).isPreconnected
    exact (connectedComponentIn_eq
      (hconv.subset_connectedComponentIn (right_mem_segment ℝ _ _) hseg_compl
        (left_mem_segment ℝ _ _))).symm
  constructor
  · intro hLin
    have hmid_in : P.off e cmid s ∈ Schoenflies.inside P.carrier := hLin hmid_s_L
    have hc_in : P.off e c s ∈ Schoenflies.inside P.carrier := by
      have h1 := P.isSeparating_carrier.connectedComponentIn_eq_inside hmid_in
      rw [← hsame] at h1
      exact h1 ▸ mem_connectedComponentIn (hseg_compl (left_mem_segment ℝ _ _))
    rcases hside with h | ⟨_, hpos_out⟩
    · exact h
    · exfalso
      exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hc_in (hpos_out hc_s_Hpos)
  · intro hLout
    have hmid_out : P.off e cmid s ∈ Schoenflies.outside P.carrier := hLout hmid_s_L
    have hc_out : P.off e c s ∈ Schoenflies.outside P.carrier := by
      have h1 := P.isSeparating_carrier.connectedComponentIn_eq_outside hmid_out
      rw [← hsame] at h1
      exact h1 ▸ mem_connectedComponentIn (hseg_compl (left_mem_segment ℝ _ _))
    rcases hside with ⟨hpos_in, _⟩ | h
    · exfalso
      exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside (hpos_in hc_s_Hpos) hc_out
    · exact h

lemma IsCCW.local_half_balls_left {m : ℕ} {P : ClosedPolygon m} (hccw : IsCCW P)
    (e : ZMod (m + 3)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < P.len e) :
    ∃ r > 0,
      let x := P.pt e c
      let u := P.tang e
      let a := P.vertex e
      let Hpos := ball x r ∩ {y | 0 < coordAcross a u y}
      let Hneg := ball x r ∩ {y | coordAcross a u y < 0}
      (ball x r ∩ P.carrier ⊆ P.edge e) ∧
      (∀ y ∈ ball x r, coordAcross a u y = 0 → y ∈ P.edge e) ∧
      Hpos ⊆ Schoenflies.inside P.carrier ∧
      Hneg ⊆ Schoenflies.outside P.carrier := by
  obtain ⟨D, hD⟩ := hccw
  obtain ⟨r, hr, hcar, hzero, hL, -⟩ := local_half_balls_of_sideL P D e hc0 hc1
  exact ⟨r, hr, hcar, hzero, (hL hD).1, (hL hD).2⟩

/-- Strict lexicographic order on `Plane`. -/
def planeLexLt (p q : Plane) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

/-- Strict lexicographic minimum vertex of a `ClosedPolygon`: every other vertex is strictly
lexicographically larger. -/
lemma exists_lexMin_vertex {m : ℕ} (P : ClosedPolygon m) :
    ∃ k : ZMod (m + 3), ∀ j : ZMod (m + 3), j ≠ k → planeLexLt (P.vertex k) (P.vertex j) := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  let r : ZMod (m + 3) → ZMod (m + 3) → Prop := fun i j => planeLexLt (P.vertex i) (P.vertex j)
  have hirr : ∀ i, ¬ r i i := fun i h => by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have htrans : ∀ i j l, r i j → r j l → r i l := by
    intro i j l hij hjl
    rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjl with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  have htot : ∀ i j, i ≠ j → r i j ∨ r j i := by
    intro i j hij
    have hne : P.vertex i ≠ P.vertex j := fun h => hij (P.vertex_inj h)
    rcases lt_trichotomy (P.vertex i 0) (P.vertex j 0) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (P.vertex i 1) (P.vertex j 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exfalso; apply hne; ext t; fin_cases t <;> [exact h; exact h1]
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    · exact Or.inr (Or.inl h)
  -- Pick minimal element in `Finset.univ` by induction on finite nonempty sets
  have hfin : ∀ (s : Finset (ZMod (m + 3))), s.Nonempty →
      ∃ k ∈ s, ∀ j ∈ s, j ≠ k → r k j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
    | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨k, hk, hmin⟩ := ih hs
        have hak : a ≠ k := fun h => ha (h ▸ hk)
        rcases htot a k hak with hlt | hlt
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj hja => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact absurd rfl hja
          · by_cases hjk : j = k
            · exact hjk ▸ hlt
            · exact htrans a k j hlt (hmin j hjs hjk)
        · refine ⟨k, Finset.mem_insert_of_mem hk, fun j hj hjk => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hlt
          · exact hmin j hjs hjk
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_singleton_self a, fun j hj hja => ?_⟩
        exact absurd (Finset.mem_singleton.mp hj) hja
  obtain ⟨k, -, hmin⟩ := hfin Finset.univ ⟨0, Finset.mem_univ 0⟩
  exact ⟨k, fun j hj => hmin j (Finset.mem_univ j) hj⟩

/-- The open half-plane strictly to the left of the lex-min vertex `v_k` lies in `outside P.carrier`. -/
lemma left_halfPlane_subset_outside {m : ℕ} (P : ClosedPolygon m)
    {k : ZMod (m + 3)} (hk : ∀ j, j ≠ k → planeLexLt (P.vertex k) (P.vertex j)) :
    {y : Plane | y 0 < P.vertex k 0} ⊆ Schoenflies.outside P.carrier := by
  set H : Set Plane := {y : Plane | y 0 < P.vertex k 0}
  have hge_vert : ∀ j : ZMod (m + 3), P.vertex k 0 ≤ P.vertex j 0 := by
    intro j
    by_cases hj : j = k
    · rw [hj]
    · rcases hk j hj with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
  have hge_car : ∀ y ∈ P.carrier, P.vertex k 0 ≤ y 0 := by
    intro y hy
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hy
    obtain ⟨i, hi⟩ := hy
    rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    simp only [Plane.add_apply, Plane.smul_apply]
    have h1 := hge_vert i
    have h2 := hge_vert (i + 1)
    nlinarith [ht.1, ht.2]
  have hH_compl : H ⊆ P.carrierᶜ := fun y hy hyc => by
    have := hge_car y hyc
    simp only [H, Set.mem_setOf_eq] at hy
    linarith
  have hH_conv : Convex ℝ H := by
    have hlin : IsLinearMap ℝ (fun y : Plane => y 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact convex_halfSpace_lt hlin (P.vertex k 0)
  have hH_ne : H.Nonempty := ⟨Plane.mk (P.vertex k 0 - 1) 0, by simp [H]⟩
  have hH_unbdd : ¬ IsBounded H := by
    intro hb
    rw [Metric.isBounded_iff_subset_closedBall 0] at hb
    obtain ⟨R, hR⟩ := hb
    set x : Plane := Plane.mk (min (P.vertex k 0) 0 - max R 0 - 1) 0
    have hx_val : x 0 = min (P.vertex k 0) 0 - max R 0 - 1 := rfl
    have hxH : x ∈ H := by
      simp only [H, Set.mem_setOf_eq, hx_val]
      have := min_le_left (P.vertex k 0) 0
      have := le_max_right R 0
      linarith
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxH
    have hx0 : |x 0| ≤ ‖x‖ := by
      simpa using PiLp.norm_apply_le x (0 : Fin 2)
    have h1 : R < |x 0| := by
      rw [hx_val]
      have hmin : min (P.vertex k 0) 0 ≤ 0 := min_le_right _ _
      have hmax : R ≤ max R 0 := le_max_left _ _
      have hmax0 : 0 ≤ max R 0 := le_max_right _ _
      rw [abs_of_neg (by linarith)]
      linarith
    linarith
  obtain ⟨z, hz⟩ := hH_ne
  have hcomp := hH_conv.isPreconnected.subset_connectedComponentIn hz hH_compl
  rcases P.connectedComponentIn_eq_inside_or_outside (hH_compl hz) with hin | hout
  · exfalso
    exact hH_unbdd (P.isSeparating_carrier.isBounded_inside.subset (hin ▸ hcomp))
  · exact hout ▸ hcomp

/-- Key local geometry at the lex-min vertex `v_k`:
the lower-angle ray `u_low` has strictly positive x-coordinate, and the open half-ball
strictly clockwise from `u_low` lies in `outside P.carrier`. -/
lemma lexMin_lower_ray_outside {m : ℕ} (P : ClosedPolygon m)
    {k : ZMod (m + 3)} (hk : ∀ j, j ≠ k → planeLexLt (P.vertex k) (P.vertex j)) :
    let vk := P.vertex k
    let u1 := P.vertex (k + 1) - vk
    let u2 := P.vertex (k - 1) - vk
    let u_low := if 0 < Plane.det u1 u2 then u1 else u2
    let u_high := if 0 < Plane.det u1 u2 then u2 else u1
    0 < Plane.det u_low u_high ∧
    0 < u_low 0 ∧
    ∃ r > 0,
      (ball vk r ∩ P.carrier ⊆ P.edge k ∪ P.edge (k - 1)) ∧
      (ball vk r ∩ {y : Plane | Plane.det u_low (y - vk) < 0} ⊆ Schoenflies.outside P.carrier) := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  haveI : Fact (1 < m + 3) := ⟨by omega⟩
  set vk := P.vertex k
  set u1 := P.vertex (k + 1) - vk
  set u2 := P.vertex (k - 1) - vk
  have hdet_ne : Plane.det u1 u2 ≠ 0 := by
    have hc := P.corner k
    rw [Plane.det_comm] at hc
    exact neg_ne_zero.mp (by simpa [u1, u2, vk] using hc)
  have hk_ne_p : k + 1 ≠ k := by
    intro h
    have h1 : (1 : ZMod (m + 3)) = 0 := by linear_combination h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hval
    exact absurd hval (by omega)
  have hk_ne_m : k - 1 ≠ k := by
    intro h
    have h1 : (1 : ZMod (m + 3)) = 0 := by linear_combination -h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hval
    exact absurd hval (by omega)
  have hu_lex : ∀ u, (u = u1 ∨ u = u2) → 0 < u 0 ∨ (u 0 = 0 ∧ 0 < u 1) := by
    intro u hu
    rcases hu with rfl | rfl
    · rcases hk (k + 1) hk_ne_p with h | ⟨h0, h1⟩
      · exact Or.inl (by simp [u1, vk]; linarith)
      · exact Or.inr ⟨by simp [u1, vk, h0], by simp [u1, vk]; linarith⟩
    · rcases hk (k - 1) hk_ne_m with h | ⟨h0, h1⟩
      · exact Or.inl (by simp [u2, vk]; linarith)
      · exact Or.inr ⟨by simp [u2, vk, h0], by simp [u2, vk]; linarith⟩
  set u_low := if 0 < Plane.det u1 u2 then u1 else u2
  set u_high := if 0 < Plane.det u1 u2 then u2 else u1
  have hpos_det : 0 < Plane.det u_low u_high := by
    by_cases h : 0 < Plane.det u1 u2
    · simp [u_low, u_high, h]
    · simp only [u_low, u_high, h, ↓reduceIte]
      have hneg : Plane.det u1 u2 < 0 := lt_of_le_of_ne (not_lt.mp h) hdet_ne
      rw [Plane.det_comm]; linarith
  have hlow_mem : u_low = u1 ∨ u_low = u2 := by
    by_cases h : 0 < Plane.det u1 u2 <;> simp [u_low, h]
  have hhigh_mem : u_high = u1 ∨ u_high = u2 := by
    by_cases h : 0 < Plane.det u1 u2 <;> simp [u_high, h]
  have hlow0 : 0 < u_low 0 := by
    rcases hu_lex u_low hlow_mem with h | ⟨h0, h1⟩
    · exact h
    · exfalso
      have hhigh0 : 0 ≤ u_high 0 := by
        rcases hu_lex u_high hhigh_mem with hh | ⟨hh, _⟩ <;> linarith
      have : Plane.det u_low u_high = -u_low 1 * u_high 0 := by
        simp [Plane.det, h0]
      nlinarith
  -- Find `r > 0` so `ball vk r` misses all non-incident edges
  let Kother : Set Plane := ⋃ e' ∈ ({e' : ZMod (m + 3) | e' ≠ k ∧ e' ≠ k - 1} : Set _), P.edge e'
  have hKother_comp : IsCompact Kother :=
    (Set.toFinite _).isCompact_biUnion fun e' _ => isCompact_segment _ _
  have hvk_not : vk ∉ Kother := by
    simp only [Kother, Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
    intro e' ⟨h1, h2⟩
    exact ClosedPolygon.vertex_notMem_edge h2 h1
  obtain ⟨r, hr, hball_other⟩ := Plane.exists_ball_subset_diff isOpen_univ hKother_comp
    ⟨Set.mem_univ vk, hvk_not⟩
  have hball_car : ball vk r ∩ P.carrier ⊆ P.edge k ∪ P.edge (k - 1) := by
    rintro y ⟨hyb, hyc⟩
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hyc
    obtain ⟨e', hye'⟩ := hyc
    by_cases h1 : e' = k
    · exact Or.inl (h1 ▸ hye')
    · by_cases h2 : e' = k - 1
      · exact Or.inr (h2 ▸ hye')
      · exact absurd (Set.mem_biUnion (show e' ∈ ({e' : ZMod (m + 3) | e' ≠ k ∧ e' ≠ k - 1} : Set _)
          from ⟨h1, h2⟩) hye') (hball_other hyb).2
  -- On `P.edge k ∪ P.edge (k - 1)`, `det u_low (y - vk) ≥ 0`
  have hedge_nonneg : ∀ y ∈ P.edge k ∪ P.edge (k - 1), 0 ≤ Plane.det u_low (y - vk) := by
    intro y hy
    rcases hy with hy | hy
    · rw [ClosedPolygon.edge, segment_eq_image' ℝ] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      have hsub : vk + t • (P.vertex (k + 1) - vk) - vk = t • u1 := by
        simp only [u1, vk]; abel
      rw [hsub, Plane.det_smul_right]
      by_cases h : 0 < Plane.det u1 u2
      · simp [u_low, h]
      · simp only [u_low, h, ↓reduceIte]
        have hneg : Plane.det u1 u2 < 0 := lt_of_le_of_ne (not_lt.mp h) hdet_ne
        rw [Plane.det_comm]
        nlinarith [ht.1]
    · rw [ClosedPolygon.edge, segment_symm, segment_eq_image' ℝ] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      have hk1 : k - 1 + 1 = k := by ring
      rw [hk1] at *
      have hsub : vk + t • (P.vertex (k - 1) - vk) - vk = t • u2 := by
        simp only [u2, vk]; abel
      rw [hsub, Plane.det_smul_right]
      by_cases h : 0 < Plane.det u1 u2
      · simp only [u_low, h, ↓reduceIte]
        nlinarith [ht.1]
      · simp [u_low, h]
  set H1 : Set Plane := ball vk r ∩ {y : Plane | Plane.det u_low (y - vk) < 0}
  have hH1_compl : H1 ⊆ P.carrierᶜ := by
    intro y ⟨hyb, hneg⟩ hyc
    have := hedge_nonneg y (hball_car ⟨hyb, hyc⟩)
    simp only [Set.mem_setOf_eq] at hneg
    linarith
  have hH1_conv : Convex ℝ H1 := by
    have hlin : IsLinearMap ℝ (fun y : Plane => Plane.det u_low y) :=
      ⟨fun a b => Plane.det_add_right u_low a b, fun c a => Plane.det_smul_right c u_low a⟩
    have hset : {y : Plane | Plane.det u_low (y - vk) < 0} =
        {y : Plane | Plane.det u_low y < Plane.det u_low vk} := by
      ext y
      have hsub : Plane.det u_low (y - vk) = Plane.det u_low y - Plane.det u_low vk := by
        simp [Plane.det]; ring
      simp only [Set.mem_setOf_eq, hsub, sub_lt_zero]
    rw [show H1 = ball vk r ∩ {y : Plane | Plane.det u_low y < Plane.det u_low vk} by rw [← hset]]
    exact (convex_ball vk r).inter (convex_halfSpace_lt hlin _)
  -- Exhibit a witness `w ∈ H1` with `w 0 < vk 0` (hence `w ∈ outside P.carrier`)
  let δ : ℝ := r / 2
  let ε : ℝ := min (r / 2) (u_low 0 * δ / (2 * (|u_low 1| + 1)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε : 0 < ε := lt_min (by positivity) (div_pos (mul_pos hlow0 hδ) (by positivity))
  set w : Plane := vk + Plane.mk (-ε) (-δ)
  have hw_ball : w ∈ ball vk r := by
    rw [mem_ball, dist_eq_norm, show w - vk = Plane.mk (-ε) (-δ) by simp [w],
      EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖Plane.mk (-ε) (-δ) i‖ ^ 2 = ε ^ 2 + δ ^ 2 := by
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hsum]
    have hε_le : ε ≤ r / 2 := min_le_left _ _
    have hδ_eq : δ = r / 2 := rfl
    have hsq : ε ^ 2 + δ ^ 2 < r ^ 2 := by nlinarith
    calc Real.sqrt (ε ^ 2 + δ ^ 2) < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = r := Real.sqrt_sq hr.le
  have hw_det : Plane.det u_low (w - vk) < 0 := by
    have hsub : w - vk = Plane.mk (-ε) (-δ) := by simp [w]
    rw [hsub, Plane.det, Plane.mk_zero, Plane.mk_one]
    have hε_le : ε ≤ u_low 0 * δ / (2 * (|u_low 1| + 1)) := min_le_right _ _
    have h1 : ε * (|u_low 1| + 1) ≤ u_low 0 * δ / 2 := by
      have hpos : 0 < |u_low 1| + 1 := by positivity
      have := mul_le_mul_of_nonneg_right hε_le hpos.le
      have hne : |u_low 1| + 1 ≠ 0 := ne_of_gt hpos
      have hsimp : u_low 0 * δ / (2 * (|u_low 1| + 1)) * (|u_low 1| + 1) = u_low 0 * δ / 2 := by
        field_simp [hne]
      linarith
    have h2 : u_low 1 * ε ≤ |u_low 1| * ε := by
      nlinarith [le_abs_self (u_low 1)]
    have h3 : 0 < u_low 0 * δ := mul_pos hlow0 hδ
    nlinarith
  have hw_H1 : w ∈ H1 := ⟨hw_ball, hw_det⟩
  have hw_out : w ∈ Schoenflies.outside P.carrier := by
    apply left_halfPlane_subset_outside P hk
    simp [w]; linarith
  have hH1_out : H1 ⊆ Schoenflies.outside P.carrier := by
    have hcomp := hH1_conv.isPreconnected.subset_connectedComponentIn hw_H1 hH1_compl
    rwa [P.isSeparating_carrier.connectedComponentIn_eq_outside hw_out] at hcomp
  exact ⟨hpos_det, hlow0, r, hr, hball_car, hH1_out⟩

/-- **Orientation Theorem**: A `ClosedPolygon` is CCW (`IsCCW P`) if and only if at its
lexicographically minimum vertex `k`, `0 < det (v_{k+1} - v_k) (v_{k-1} - v_k)`. -/
theorem isCCW_iff_lexMin_det {m : ℕ} (P : ClosedPolygon m)
    {k : ZMod (m + 3)} (hk : ∀ j, j ≠ k → planeLexLt (P.vertex k) (P.vertex j)) :
    IsCCW P ↔ 0 < Plane.det (P.vertex (k + 1) - P.vertex k) (P.vertex (k - 1) - P.vertex k) := by
  obtain ⟨D⟩ := Schoenflies.exists_stripData P
  set vk := P.vertex k
  set u1 := P.vertex (k + 1) - vk
  set u2 := P.vertex (k - 1) - vk
  obtain ⟨_, _, r, hr, _, hH1_out⟩ := lexMin_lower_ray_outside P hk
  have hdet_ne : Plane.det u1 u2 ≠ 0 := by
    have hc := P.corner k
    rw [Plane.det_comm] at hc
    exact neg_ne_zero.mp (by simpa [u1, u2, vk] using hc)
  -- Helper: given an edge `e` and small `c`, `Hpos` vs `Hneg`
  by_cases hpos : 0 < Plane.det u1 u2
  · rw [if_pos hpos] at hH1_out
    -- `H1 = ball vk r ∩ {y | det u1 (y - vk) < 0} ⊆ outside`
    set c := min (P.len k / 2) (r / 2)
    have hc0 : 0 < c := lt_min (by have := ClosedPolygon.len_pos (P := P) (i := k); linarith) (by linarith)
    have hc1 : c < P.len k := lt_of_le_of_lt (min_le_left _ _)
      (by have := ClosedPolygon.len_pos (P := P) (i := k); linarith)
    obtain ⟨r', hr', _, _, hL_in, hL_out⟩ := local_half_balls_of_sideL P D k hc0 hc1
    set s := min (r' / 2) (r / 4)
    have hs : 0 < s := lt_min (by linarith) (by linarith)
    set z := P.off k c (-s)
    have hz_ball_r' : z ∈ ball (P.pt k c) r' := by
      rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos hs]
      have := min_le_left (r' / 2) (r / 4); linarith
    have hz_neg : coordAcross (P.vertex k) (P.tang k) z < 0 := by
      simp [z, ClosedPolygon.coordAcross_off]; linarith
    have hz_ball_r : z ∈ ball vk r := by
      rw [mem_ball]
      have hd1 : dist z (P.pt k c) = s := by
        rw [ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos hs]
      have hd2 : dist (P.pt k c) vk = c := by
        rw [dist_eq_norm, ClosedPolygon.pt_sub_vertex, norm_smul, Real.norm_of_nonneg hc0.le,
          ClosedPolygon.isDirection_tang.norm, mul_one]
      have htri := dist_triangle z (P.pt k c) vk
      have : c ≤ r / 2 := min_le_right _ _
      have : s ≤ r / 4 := min_le_right _ _
      linarith
    have hz_det : Plane.det u1 (z - vk) < 0 := by
      have hu1 : u1 = P.len k • P.tang k := (ClosedPolygon.len_smul_tang (P := P) (i := k)).symm
      rw [hu1, Plane.det_smul_left]
      have hlen : 0 < P.len k := ClosedPolygon.len_pos
      exact mul_neg_of_pos_of_neg hlen hz_neg
    have hz_out : z ∈ Schoenflies.outside P.carrier := hH1_out ⟨hz_ball_r, hz_det⟩
    have hD_in : D.sideL ⊆ Schoenflies.inside P.carrier := by
      rcases stripData_sides_dichotomy P D with ⟨hLin, _⟩ | ⟨_, hLout⟩
      · exact hLin
      · exfalso
        have hz_in : z ∈ Schoenflies.inside P.carrier := (hL_out hLout).1 ⟨hz_ball_r', hz_neg⟩
        exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hz_in hz_out
    exact ⟨fun _ => hpos, fun _ => ⟨D, hD_in⟩⟩
  · rw [if_neg hpos] at hH1_out
    -- `H1 = ball vk r ∩ {y | det u2 (y - vk) < 0} ⊆ outside`
    -- Since `P.tang (k - 1)` points from `v_{k-1}` to `v_k`, `u2 = -(P.len (k-1)) • P.tang (k-1)`
    set c := P.len (k - 1) - min (P.len (k - 1) / 2) (r / 2)
    have hlen : 0 < P.len (k - 1) := ClosedPolygon.len_pos
    have hmin_pos : 0 < min (P.len (k - 1) / 2) (r / 2) := lt_min (by linarith) (by linarith)
    have hmin_le : min (P.len (k - 1) / 2) (r / 2) ≤ P.len (k - 1) / 2 := min_le_left _ _
    have hc0 : 0 < c := by linarith
    have hc1 : c < P.len (k - 1) := by linarith
    obtain ⟨r', hr', _, _, hL_in, hL_out⟩ := local_half_balls_of_sideL P D (k - 1) hc0 hc1
    set s := min (r' / 2) (r / 4)
    have hs : 0 < s := lt_min (by linarith) (by linarith)
    set z := P.off (k - 1) c s
    have hz_ball_r' : z ∈ ball (P.pt (k - 1) c) r' := by
      rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]
      have := min_le_left (r' / 2) (r / 4); linarith
    have hz_pos : 0 < coordAcross (P.vertex (k - 1)) (P.tang (k - 1)) z := by
      simp [z, ClosedPolygon.coordAcross_off]; exact hs
    have hk1 : (k - 1 : ZMod (m + 3)) + 1 = k := by ring
    have hvk_eq : vk = P.pt (k - 1) (P.len (k - 1)) := by
      have := ClosedPolygon.pt_len (P := P) (i := k - 1)
      rw [hk1] at this
      exact this.symm
    have hz_ball_r : z ∈ ball vk r := by
      rw [mem_ball]
      have hd1 : dist z (P.pt (k - 1) c) = s := by
        rw [ClosedPolygon.dist_off_pt, abs_of_pos hs]
      have hd2 : dist (P.pt (k - 1) c) vk = P.len (k - 1) - c := by
        rw [hvk_eq, dist_eq_norm]
        have hsub : P.pt (k - 1) c - P.pt (k - 1) (P.len (k - 1)) =
            (c - P.len (k - 1)) • P.tang (k - 1) := by
          simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, ClosedPolygon.isDirection_tang.norm, mul_one,
          abs_of_neg (by linarith)]
        ring
      have htri := dist_triangle z (P.pt (k - 1) c) vk
      have : P.len (k - 1) - c ≤ r / 2 := by
        have := min_le_right (P.len (k - 1) / 2) (r / 2); linarith
      have : s ≤ r / 4 := min_le_right _ _
      linarith
    have hz_det : Plane.det u2 (z - vk) < 0 := by
      have hu2 : u2 = -(P.len (k - 1) • P.tang (k - 1)) := by
        have := ClosedPolygon.len_smul_tang (P := P) (i := k - 1)
        rw [hk1] at this
        simp only [u2, vk]
        rw [this]; abel
      have hsub : z - vk = (z - P.vertex (k - 1)) - P.len (k - 1) • P.tang (k - 1) := by
        have := ClosedPolygon.len_smul_tang (P := P) (i := k - 1)
        rw [hk1] at this
        simp only [vk]
        rw [this]; abel
      have hds : Plane.det (-(P.len (k - 1) • P.tang (k - 1)))
          ((z - P.vertex (k - 1)) - P.len (k - 1) • P.tang (k - 1)) =
          -(P.len (k - 1) * Plane.det (P.tang (k - 1)) (z - P.vertex (k - 1))) := by
        simp [Plane.det]; ring
      rw [hu2, hsub, hds]
      have : Plane.det (P.tang (k - 1)) (z - P.vertex (k - 1)) =
          coordAcross (P.vertex (k - 1)) (P.tang (k - 1)) z := rfl
      rw [this]
      nlinarith
    have hz_out : z ∈ Schoenflies.outside P.carrier := hH1_out ⟨hz_ball_r, hz_det⟩
    have hnot_ccw : ¬ IsCCW P := by
      rintro ⟨D', hD'⟩
      obtain ⟨r'', hr'', _, _, hpos_in, -⟩ :=
        IsCCW.local_half_balls_left ⟨D', hD'⟩ (k - 1) hc0 hc1
      have hD_out : D.sideL ⊆ Schoenflies.outside P.carrier := by
        rcases stripData_sides_dichotomy P D with ⟨hLin, _⟩ | ⟨_, hLout⟩
        · exfalso
          exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside
            ((hL_in hLin).1 ⟨hz_ball_r', hz_pos⟩) hz_out
        · exact hLout
      have hball_min : 0 < min r' r'' := lt_min hr' hr''
      let s' : ℝ := min r' r'' / 2
      have hs' : 0 < s' := by dsimp only [s']; linarith
      set z' := P.off (k - 1) c s'
      have hz'_in : z' ∈ Schoenflies.inside P.carrier := hpos_in ⟨by
        rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs']
        have := min_le_right r' r''; dsimp only [s']; linarith,
        by simp [z', ClosedPolygon.coordAcross_off]; exact hs'⟩
      have hz'_out : z' ∈ Schoenflies.outside P.carrier := (hL_out hD_out).2 ⟨by
        rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs']
        have := min_le_left r' r''; dsimp only [s']; linarith,
        by simp [z', ClosedPolygon.coordAcross_off]; exact hs'⟩
      exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hz'_in hz'_out
    exact ⟨fun h => absurd h hnot_ccw, fun h => absurd h hpos⟩

/-- Reversing a CW polygon produces a CCW polygon. -/
lemma isCCW_reversePolygon_of_not_isCCW {m : ℕ} (P : ClosedPolygon m) (h : ¬ IsCCW P) :
    IsCCW (reversePolygon P) := by
  obtain ⟨k, hk⟩ := exists_lexMin_vertex P
  have hdet_neg : ¬ (0 < Plane.det (P.vertex (k + 1) - P.vertex k) (P.vertex (k - 1) - P.vertex k)) := by
    rwa [← isCCW_iff_lexMin_det P hk]
  have hdet_ne : Plane.det (P.vertex (k + 1) - P.vertex k) (P.vertex (k - 1) - P.vertex k) ≠ 0 := by
    have hc := P.corner k
    rw [Plane.det_comm] at hc
    exact neg_ne_zero.mp hc
  have hlt : Plane.det (P.vertex (k + 1) - P.vertex k) (P.vertex (k - 1) - P.vertex k) < 0 :=
    lt_of_le_of_ne (not_lt.mp hdet_neg) hdet_ne
  have hk_rev : ∀ j : ZMod (m + 3), j ≠ -k →
      planeLexLt ((reversePolygon P).vertex (-k)) ((reversePolygon P).vertex j) := by
    intro j hj
    simp only [reversePolygon, neg_neg]
    exact hk (-j) (fun heq => hj (by linear_combination -heq))
  rw [isCCW_iff_lexMin_det (reversePolygon P) hk_rev]
  simp only [reversePolygon]
  have h1 : -(-k + 1) = k - 1 := by ring
  have h2 : -(-k - 1) = k + 1 := by ring
  rw [neg_neg, h1, h2, Plane.det_comm]
  linarith

/-- Computable lexicographic comparison on `GaussianInt`. -/
def lexLtInt (a b : GaussianInt) : Bool :=
  decide (a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im))

lemma lexLtInt_iff (a b : GaussianInt) :
    lexLtInt a b = true ↔ planeLexLt (gaussianIntToPlane a) (gaussianIntToPlane b) := by
  simp only [lexLtInt, decide_eq_true_eq, planeLexLt, gaussianIntToPlane_zero, gaussianIntToPlane_one]
  exact_mod_cast Iff.rfl

/-- Computable index of the lexicographically minimum vertex in `ZMod (m + 3)`. -/
def lexMinIdx (m : ℕ) (v : ZMod (m + 3) → GaussianInt) : ZMod (m + 3) :=
  ((List.finRange (m + 3)).foldl
    (fun best i =>
      let idx : ZMod (m + 3) := (i.1 : ZMod (m + 3))
      if lexLtInt (v idx) (v best) then idx else best)
    (0 : ZMod (m + 3)))

lemma lexMinIdx_spec (m : ℕ) (v : ZMod (m + 3) → GaussianInt)
    (hinj : Function.Injective v) :
    ∀ j : ZMod (m + 3), j ≠ lexMinIdx m v →
      planeLexLt (gaussianIntToPlane (v (lexMinIdx m v))) (gaussianIntToPlane (v j)) := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  let f : ZMod (m + 3) → Fin (m + 3) → ZMod (m + 3) := fun best i =>
    let idx : ZMod (m + 3) := (i.1 : ZMod (m + 3))
    if lexLtInt (v idx) (v best) then idx else best
  have htot : ∀ a b : ZMod (m + 3), a ≠ b →
      planeLexLt (gaussianIntToPlane (v a)) (gaussianIntToPlane (v b)) ∨
      planeLexLt (gaussianIntToPlane (v b)) (gaussianIntToPlane (v a)) := by
    intro a b hab
    have hne : v a ≠ v b := fun h => hab (hinj h)
    rcases lt_trichotomy (v a).re (v b).re with h | h | h
    · exact Or.inl (Or.inl (by simp only [gaussianIntToPlane_zero]; exact_mod_cast h))
    · rcases lt_trichotomy (v a).im (v b).im with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨by simp only [gaussianIntToPlane_zero]; exact_mod_cast h,
          by simp only [gaussianIntToPlane_one]; exact_mod_cast h1⟩)
      · exact absurd (GaussianInt.ext h h1) hne
      · exact Or.inr (Or.inr ⟨by simp only [gaussianIntToPlane_zero]; exact_mod_cast h.symm,
          by simp only [gaussianIntToPlane_one]; exact_mod_cast h1⟩)
    · exact Or.inr (Or.inl (by simp only [gaussianIntToPlane_zero]; exact_mod_cast h))
  have htrans : ∀ a b c : Plane, planeLexLt a b → planeLexLt b c → planeLexLt a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  have hfold : ∀ (l : List (Fin (m + 3))) (init : ZMod (m + 3)),
      (∀ x ∈ l, (x.1 : ZMod (m + 3)) ≠ l.foldl f init →
        planeLexLt (gaussianIntToPlane (v (l.foldl f init)))
          (gaussianIntToPlane (v (x.1 : ZMod (m + 3))))) ∧
      (init ≠ l.foldl f init →
        planeLexLt (gaussianIntToPlane (v (l.foldl f init))) (gaussianIntToPlane (v init))) := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨fun _ h => by simp at h, fun h => absurd rfl h⟩
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨hih_l, hih_init⟩ := ih (f init a)
      have hstep_le : ∀ z, (z = init ∨ z = (a.1 : ZMod (m + 3))) → z ≠ f init a →
          planeLexLt (gaussianIntToPlane (v (f init a))) (gaussianIntToPlane (v z)) := by
        intro z hz hzne
        dsimp only [f] at hzne ⊢
        split_ifs at hzne ⊢ with hlt
        · rw [lexLtInt_iff] at hlt
          rcases hz with rfl | rfl
          · exact hlt
          · exact absurd rfl hzne
        · rcases hz with rfl | rfl
          · exact absurd rfl hzne
          · rcases htot (a.1 : ZMod (m + 3)) init hzne with h1 | h2
            · exact absurd ((lexLtInt_iff _ _).mpr h1) hlt
            · exact h2
      have hcomb : ∀ z, (z = init ∨ z = (a.1 : ZMod (m + 3))) → z ≠ l.foldl f (f init a) →
          planeLexLt (gaussianIntToPlane (v (l.foldl f (f init a)))) (gaussianIntToPlane (v z)) := by
        intro z hz hzne
        by_cases h1 : f init a = l.foldl f (f init a)
        · rw [← h1] at hzne ⊢
          exact hstep_le z hz hzne
        · by_cases h2 : z = f init a
          · rw [h2]; exact hih_init h1
          · exact htrans _ _ _ (hih_init h1) (hstep_le z hz h2)
      refine ⟨fun x hx hxne => ?_, fun hne => hcomb init (Or.inl rfl) hne⟩
      rcases List.mem_cons.mp hx with hxa | hxl
      · rw [hxa] at hxne ⊢
        exact hcomb (a.1 : ZMod (m + 3)) (Or.inr rfl) hxne
      · exact hih_l x hxl hxne
  intro j hj
  have hmem : (⟨j.val, j.val_lt⟩ : Fin (m + 3)) ∈ List.finRange (m + 3) := List.mem_finRange _
  have hcast : ((⟨j.val, j.val_lt⟩ : Fin (m + 3)).1 : ZMod (m + 3)) = j := ZMod.natCast_zmod_val j
  have hres := (hfold (List.finRange (m + 3)) 0).1 ⟨j.val, j.val_lt⟩ hmem (by rwa [hcast])
  rwa [hcast] at hres

/-- Computable CCW orientation test for an integer-vertex simple polygon. -/
def isCCWInt (m : ℕ) (v : ZMod (m + 3) → GaussianInt) : Bool :=
  let k := lexMinIdx m v
  decide (0 < intCross (v (k + 1) - v k) (v (k - 1) - v k))

lemma isCCWInt_iff {m : ℕ} (P : ClosedPolygon m) (v : ZMod (m + 3) → GaussianInt)
    (hv : ∀ i, P.vertex i = gaussianIntToPlane (v i)) :
    isCCWInt m v = true ↔ IsCCW P := by
  have hinj : Function.Injective v := fun i j hij =>
    P.vertex_inj (by rw [hv i, hv j, hij])
  have hk : ∀ j, j ≠ lexMinIdx m v →
      planeLexLt (P.vertex (lexMinIdx m v)) (P.vertex j) := fun j hj => by
    rw [hv, hv]; exact lexMinIdx_spec m v hinj j hj
  rw [isCCW_iff_lexMin_det P hk]
  simp only [isCCWInt, decide_eq_true_eq, hv, ← gaussianIntToPlane_sub, ← intCross_cast_real]
  exact_mod_cast Iff.rfl

/-! ## Section 4: Diagonal Existence and Subpolygon Splitting -/

/-- Test whether integer point `p` lies in the closed triangle `(a, b, c)` (nondegenerate). -/
def inClosedTriInt (a b c p : GaussianInt) : Bool :=
  let D := intCross (b - a) (c - a)
  let c0 := intCross (c - b) (p - b)
  let c1 := intCross (a - c) (p - c)
  let c2 := intCross (b - a) (p - a)
  if 0 < D then decide (0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2)
  else decide (c0 ≤ 0 ∧ c1 ≤ 0 ∧ c2 ≤ 0)

/-- Signed distance score from line `ac` towards `b` (positive when `p` is on the same side as `b`). -/
def triApexScoreInt (a b c p : GaussianInt) : ℤ :=
  let D := intCross (b - a) (c - a)
  if 0 < D then intCross (a - c) (p - c) else -intCross (a - c) (p - c)

lemma inClosedTriInt_iff {a b c p : GaussianInt}
    (hD : Plane.det (gaussianIntToPlane b - gaussianIntToPlane a)
            (gaussianIntToPlane c - gaussianIntToPlane a) ≠ 0) :
    let pa := gaussianIntToPlane a
    let pb := gaussianIntToPlane b
    let pc := gaussianIntToPlane c
    let pp := gaussianIntToPlane p
    let D := Plane.det (pb - pa) (pc - pa)
    inClosedTriInt a b c p = true ↔
      0 ≤ Plane.det (pc - pb) (pp - pb) / D ∧
      0 ≤ Plane.det (pa - pc) (pp - pc) / D ∧
      0 ≤ Plane.det (pb - pa) (pp - pa) / D := by
  dsimp only [inClosedTriInt]
  set pa := gaussianIntToPlane a
  set pb := gaussianIntToPlane b
  set pc := gaussianIntToPlane c
  set pp := gaussianIntToPlane p
  have hD_cast : (intCross (b - a) (c - a) : ℝ) = Plane.det (pb - pa) (pc - pa) := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  have hc0 : (intCross (c - b) (p - b) : ℝ) = Plane.det (pc - pb) (pp - pb) := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  have hc1 : (intCross (a - c) (p - c) : ℝ) = Plane.det (pa - pc) (pp - pc) := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  have hc2 : (intCross (b - a) (p - a) : ℝ) = Plane.det (pb - pa) (pp - pa) := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  by_cases hpos : 0 < intCross (b - a) (c - a)
  · rw [if_pos hpos, decide_eq_true_eq]
    have hDpos : 0 < Plane.det (pb - pa) (pc - pa) := by rw [← hD_cast]; exact_mod_cast hpos
    rw [div_nonneg_iff, div_nonneg_iff, div_nonneg_iff, ← hc0, ← hc1, ← hc2]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨Or.inl ⟨by exact_mod_cast h0, hDpos.le⟩,
             Or.inl ⟨by exact_mod_cast h1, hDpos.le⟩,
             Or.inl ⟨by exact_mod_cast h2, hDpos.le⟩⟩
    · rintro ⟨h0 | h0, h1 | h1, h2 | h2⟩
      · exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h1.1, by exact_mod_cast h2.1⟩
      all_goals linarith [hDpos]
  · rw [if_neg hpos, decide_eq_true_eq]
    have hDneg : Plane.det (pb - pa) (pc - pa) < 0 := by
      have hle : Plane.det (pb - pa) (pc - pa) ≤ 0 := by
        rw [← hD_cast]; exact_mod_cast not_lt.mp hpos
      exact lt_of_le_of_ne hle hD
    rw [div_nonneg_iff, div_nonneg_iff, div_nonneg_iff, ← hc0, ← hc1, ← hc2]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨Or.inr ⟨by exact_mod_cast h0, hDneg.le⟩,
             Or.inr ⟨by exact_mod_cast h1, hDneg.le⟩,
             Or.inr ⟨by exact_mod_cast h2, hDneg.le⟩⟩
    · rintro ⟨h0 | h0, h1 | h1, h2 | h2⟩
      all_goals try linarith [hDneg]
      exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h1.1, by exact_mod_cast h2.1⟩

lemma triApexScoreInt_cast_real {a b c p : GaussianInt}
    (hD : Plane.det (gaussianIntToPlane b - gaussianIntToPlane a)
            (gaussianIntToPlane c - gaussianIntToPlane a) ≠ 0) :
    let pa := gaussianIntToPlane a
    let pb := gaussianIntToPlane b
    let pc := gaussianIntToPlane c
    let pp := gaussianIntToPlane p
    let D := Plane.det (pb - pa) (pc - pa)
    (triApexScoreInt a b c p : ℝ) = (Plane.det (pa - pc) (pp - pc) / D) * |D| := by
  dsimp only [triApexScoreInt]
  set pa := gaussianIntToPlane a
  set pb := gaussianIntToPlane b
  set pc := gaussianIntToPlane c
  set pp := gaussianIntToPlane p
  set D := Plane.det (pb - pa) (pc - pa)
  have hD_cast : (intCross (b - a) (c - a) : ℝ) = D := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  have hc1 : (intCross (a - c) (p - c) : ℝ) = Plane.det (pa - pc) (pp - pc) := by
    rw [intCross_cast_real, gaussianIntToPlane_sub, gaussianIntToPlane_sub]
  by_cases hpos : 0 < intCross (b - a) (c - a)
  · rw [if_pos hpos, hc1]
    have hDpos : 0 < D := by rw [← hD_cast]; exact_mod_cast hpos
    rw [abs_of_pos hDpos, div_mul_cancel₀ _ hD]
  · rw [if_neg hpos, Int.cast_neg, hc1]
    have hDneg : D < 0 := lt_of_le_of_ne (by rw [← hD_cast]; exact_mod_cast not_lt.mp hpos) hD
    rw [abs_of_neg hDneg, mul_neg, div_mul_cancel₀ _ hD]

/-- Computably find an internal diagonal `(p, step)` of an `(m + 4)`-gon (`2 ≤ step ≤ m + 2`). -/
def findDiagonal (m : ℕ) (v : ZMod (m + 4) → GaussianInt) : ZMod (m + 4) × ℕ :=
  let k := lexMinIdx (m + 1) v
  let a := v (k - 1)
  let b := v k
  let c := v (k + 1)
  let cands : List (ZMod (m + 4)) :=
    (List.finRange (m + 4)).filterMap fun i =>
      let j : ZMod (m + 4) := (i.1 : ZMod (m + 4))
      if j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧ inClosedTriInt a b c (v j) then some j else none
  match cands with
  | [] => (k - 1, 2)
  | j0 :: rest =>
    let best := rest.foldl (fun cur j =>
      if triApexScoreInt a b c (v cur) < triApexScoreInt a b c (v j) then j else cur) j0
    (k, (best - k).val)

set_option maxHeartbeats 400000 in
/-- Unified open-subtriangle lemma: if no vertex `v_j` (`j ≠ k`) lies in the closed triangle
`(v_{k-1}, v_k, v_{k+1})` with barycentric weight at `v_k` strictly greater than `β₀ ∈ [0, 1)`,
then the open subtriangle `{p | l0(p) > 0 ∧ l1(p) > β₀ ∧ l2(p) > 0}` is completely disjoint
from `P.carrier` and lies inside `Schoenflies.inside P.carrier`. -/
lemma open_subtriangle_subset_inside {m : ℕ} (P : ClosedPolygon (m + 1))
    {k : ZMod (m + 4)} (hk : ∀ j, j ≠ k → planeLexLt (P.vertex k) (P.vertex j))
    {β₀ : ℝ} (hβ₀_nonneg : 0 ≤ β₀) (hβ₀_lt : β₀ < 1)
    (hno_vert : ∀ j : ZMod (m + 4), j ≠ k →
      0 ≤ Plane.det (P.vertex (k + 1) - P.vertex k) (P.vertex j - P.vertex k) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) →
      0 ≤ Plane.det (P.vertex (k - 1) - P.vertex (k + 1)) (P.vertex j - P.vertex (k + 1)) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) →
      0 ≤ Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex j - P.vertex (k - 1)) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) →
      Plane.det (P.vertex (k - 1) - P.vertex (k + 1)) (P.vertex j - P.vertex (k + 1)) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) ≤ β₀) :
    {p : Plane |
      0 < Plane.det (P.vertex (k + 1) - P.vertex k) (p - P.vertex k) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) ∧
      β₀ < Plane.det (P.vertex (k - 1) - P.vertex (k + 1)) (p - P.vertex (k + 1)) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1)) ∧
      0 < Plane.det (P.vertex k - P.vertex (k - 1)) (p - P.vertex (k - 1)) /
            Plane.det (P.vertex k - P.vertex (k - 1)) (P.vertex (k + 1) - P.vertex (k - 1))} ⊆
      Schoenflies.inside P.carrier := by
  set a := P.vertex (k - 1)
  set b := P.vertex k
  set c := P.vertex (k + 1)
  set D := Plane.det (b - a) (c - a)
  have hD : D ≠ 0 := by
    have hc := P.corner k
    have heq : Plane.det (b - a) (c - a) = -Plane.det (a - b) (c - b) := by
      simp [Plane.det]; ring
    rw [show D = Plane.det (b - a) (c - a) from rfl, heq]
    exact neg_ne_zero.mpr hc
  let l0 : Plane → ℝ := fun p => Plane.det (c - b) (p - b) / D
  let l1 : Plane → ℝ := fun p => Plane.det (a - c) (p - c) / D
  let l2 : Plane → ℝ := fun p => Plane.det (b - a) (p - a) / D
  have hl_aff : ∀ (s t : ℝ) (p q : Plane), s + t = 1 →
      l0 (s • p + t • q) = s * l0 p + t * l0 q ∧
      l1 (s • p + t • q) = s * l1 p + t * l1 q ∧
      l2 (s • p + t • q) = s * l2 p + t * l2 q := by
    intro s t p q hst
    have hdet_aff : ∀ u v : Plane, Plane.det u ((s • p + t • q) - v) =
        s * Plane.det u (p - v) + t * Plane.det u (q - v) := by
      intro u v
      have hsub : (s • p + t • q) - v = s • (p - v) + t • (q - v) := by
        ext i; simp only [Plane.sub_apply, Plane.add_apply, Plane.smul_apply]
        linear_combination v i * hst
      rw [hsub, Plane.det_add_right, Plane.det_smul_right, Plane.det_smul_right]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [l0, l1, l2, hdet_aff] <;> ring
  have hl_sum : ∀ p : Plane, l0 p + l1 p + l2 p = 1 := fun p => (barycentric_coords hD p).1
  have hl_comb : ∀ p : Plane, l0 p • a + l1 p • b + l2 p • c = p := fun p => (barycentric_coords hD p).2
  have hl_b : l0 b = 0 ∧ l1 b = 1 ∧ l2 b = 0 := by
    refine ⟨by simp [l0, Plane.det], ?_, by simp [l2, Plane.det_self]⟩
    have : Plane.det (a - c) (b - c) = D := by simp [D, Plane.det]; ring
    simp [l1, this, hD]
  have hl_a : l0 a = 1 ∧ l1 a = 0 ∧ l2 a = 0 := by
    refine ⟨?_, by simp [l1, Plane.det_self], by simp [l2, Plane.det]⟩
    have : Plane.det (c - b) (a - b) = D := by simp [D, Plane.det]; ring
    simp [l0, this, hD]
  have hl_c : l0 c = 0 ∧ l1 c = 0 ∧ l2 c = 1 := by
    refine ⟨by simp [l0, Plane.det_self], by simp [l1, Plane.det], ?_⟩
    simp [l2, D, hD]
  set U : Set Plane := {p : Plane | 0 < l0 p ∧ β₀ < l1 p ∧ 0 < l2 p}
  -- Step 1: `U ⊆ P.carrierᶜ`
  have hU_compl : U ⊆ P.carrierᶜ := by
    intro z hz hcar
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hcar
    obtain ⟨i, hi⟩ := hcar
    -- First rule out `i = k` and `i = k - 1`
    have hik : i ≠ k := by
      rintro rfl
      rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
      obtain ⟨t, _, rfl⟩ := hi
      have h0 := (hl_aff (1 - t) t b c (by ring)).1
      rw [hl_b.1, hl_c.1] at h0
      have hz1 : 0 < l0 ((1 - t) • b + t • c) := hz.1
      linarith
    have hikm : i ≠ k - 1 := by
      rintro rfl
      rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
      obtain ⟨t, _, rfl⟩ := hi
      have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
      have h2 := (hl_aff (1 - t) t a b (by ring)).2.2
      rw [hl_a.2.2, hl_b.2.2] at h2
      have hz2 : 0 < l2 ((1 - t) • a + t • b) := by
        simpa only [a, b, hk1] using hz.2.2
      linarith
    have hne_k : ∀ j : ZMod (m + 4), (j = i ∨ j = i + 1) → j ≠ k := by
      intro j hj hjk
      subst hjk
      rcases hj with rfl | h
      · exact hik rfl
      · exact hikm (by linear_combination -h)
    have hvk_not_ei : b ∉ P.edge i := ClosedPolygon.vertex_notMem_edge hikm hik
    -- One of the endpoints `p ∈ {P.vertex i, P.vertex (i + 1)}` has `l1 p > β₀`
    have hex_ep : ∃ p : Plane, p ∈ P.edge i ∧ β₀ < l1 p ∧ (l0 p < 0 ∨ l2 p < 0) := by
      rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
      obtain ⟨t, ht, htz⟩ := hi
      have hl1z : l1 z = (1 - t) * l1 (P.vertex i) + t * l1 (P.vertex (i + 1)) := by
        rw [← htz]; exact (hl_aff (1 - t) t _ _ (by ring)).2.1
      have hcase : β₀ < l1 (P.vertex i) ∨ β₀ < l1 (P.vertex (i + 1)) := by
        by_contra h
        push Not at h
        have : (1 - t) * l1 (P.vertex i) + t * l1 (P.vertex (i + 1)) ≤ (1 - t) * β₀ + t * β₀ := by
          nlinarith [ht.1, ht.2, h.1, h.2]
        linarith [hz.2.1]
      rcases hcase with hp | hp
      · refine ⟨P.vertex i, left_mem_segment ℝ _ _, hp, ?_⟩
        by_contra h
        push Not at h
        have := hno_vert i (hne_k i (Or.inl rfl)) h.1 (by linarith) h.2
        linarith
      · refine ⟨P.vertex (i + 1), right_mem_segment ℝ _ _, hp, ?_⟩
        by_contra h
        push Not at h
        have := hno_vert (i + 1) (hne_k (i + 1) (Or.inr rfl)) h.1 (by linarith) h.2
        linarith
    obtain ⟨p, hp_ei, hp1, hp_neg⟩ := hex_ep
    have hseg_sub : segment ℝ p z ⊆ P.edge i :=
      (convex_segment _ _).segment_subset hp_ei hi
    rcases hp_neg with hp0 | hp2
    · -- `l0 p < 0 < l0 z`: cross `l0 = 0` at `w`
      let s := -l0 p / (l0 z - l0 p)
      have hdenom : 0 < l0 z - l0 p := by linarith [hz.1]
      have hs0 : 0 < s := div_pos (by linarith) hdenom
      have hs1 : s < 1 := (div_lt_one hdenom).mpr (by linarith [hz.1])
      set w := (1 - s) • p + s • z
      have hw_ei : w ∈ P.edge i := hseg_sub ⟨1 - s, s, by linarith, hs0.le, by ring, rfl⟩
      have hw0 : l0 w = 0 := by
        rw [(hl_aff (1 - s) s p z (by ring)).1]
        dsimp only [s]; field_simp [ne_of_gt hdenom]; ring
      have hw1 : β₀ < l1 w := by
        rw [(hl_aff (1 - s) s p z (by ring)).2.1]
        nlinarith [hz.2.1, hp1, hs0, hs1]
      by_cases hw2 : 0 ≤ l2 w
      · -- `w ∈ P.edge k` and `w ∉ {b, c}`, contradicting `P.edges_meet i k`
        have hw_ek : w ∈ P.edge k := by
          rw [ClosedPolygon.edge]
          refine ⟨l1 w, l2 w, by linarith, hw2, by linarith [hl_sum w], ?_⟩
          have := hl_comb w
          simpa [hw0] using this
        rcases P.edges_meet k i hik.symm ⟨hw_ek, hw_ei⟩ with hwb | hwc
        · rw [hwb] at hw_ei; exact hvk_not_ei hw_ei
        · have : l1 w = 0 := by rw [hwc]; exact hl_c.2.1
          linarith
      · -- `l2 w < 0 < l2 z`: cross `l2 = 0` at `w' ∈ segment w z ⊆ P.edge i`
        push Not at hw2
        let s' := -l2 w / (l2 z - l2 w)
        have hdenom' : 0 < l2 z - l2 w := by linarith [hz.2.2]
        have hs'0 : 0 < s' := div_pos (by linarith) hdenom'
        have hs'1 : s' < 1 := (div_lt_one hdenom').mpr (by linarith [hz.2.2])
        set w' := (1 - s') • w + s' • z
        have hw'_ei : w' ∈ P.edge i :=
          (convex_segment _ _).segment_subset hw_ei hi ⟨1 - s', s', by linarith, hs'0.le, by ring, rfl⟩
        have hw'0 : 0 < l0 w' := by
          rw [(hl_aff (1 - s') s' w z (by ring)).1, hw0]; nlinarith [hz.1, hs'0]
        have hw'1 : β₀ < l1 w' := by
          rw [(hl_aff (1 - s') s' w z (by ring)).2.1]; nlinarith [hz.2.1, hw1, hs'0, hs'1]
        have hw'2 : l2 w' = 0 := by
          rw [(hl_aff (1 - s') s' w z (by ring)).2.2]
          dsimp only [s']; field_simp [ne_of_gt hdenom']; ring
        have hw'_ekm : w' ∈ P.edge (k - 1) := by
          rw [ClosedPolygon.edge]
          have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
          rw [hk1]
          refine ⟨l0 w', l1 w', hw'0.le, by linarith, by linarith [hl_sum w'], ?_⟩
          have := hl_comb w'
          simpa [hw'2] using this
        rcases P.edges_meet (k - 1) i hikm.symm ⟨hw'_ekm, hw'_ei⟩ with hwa | hwb
        · have : l1 w' = 0 := by rw [hwa]; exact hl_a.2.1
          linarith
        · have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
          rw [hk1] at hwb
          rw [hwb] at hw'_ei; exact hvk_not_ei hw'_ei
    · -- Symmetric case `l2 p < 0 < l2 z`: cross `l2 = 0` at `w`
      let s := -l2 p / (l2 z - l2 p)
      have hdenom : 0 < l2 z - l2 p := by linarith [hz.2.2]
      have hs0 : 0 < s := div_pos (by linarith) hdenom
      have hs1 : s < 1 := (div_lt_one hdenom).mpr (by linarith [hz.2.2])
      set w := (1 - s) • p + s • z
      have hw_ei : w ∈ P.edge i := hseg_sub ⟨1 - s, s, by linarith, hs0.le, by ring, rfl⟩
      have hw2 : l2 w = 0 := by
        rw [(hl_aff (1 - s) s p z (by ring)).2.2]
        dsimp only [s]; field_simp [ne_of_gt hdenom]; ring
      have hw1 : β₀ < l1 w := by
        rw [(hl_aff (1 - s) s p z (by ring)).2.1]
        nlinarith [hz.2.1, hp1, hs0, hs1]
      by_cases hw0 : 0 ≤ l0 w
      · have hw_ekm : w ∈ P.edge (k - 1) := by
          rw [ClosedPolygon.edge]
          have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
          rw [hk1]
          refine ⟨l0 w, l1 w, hw0, by linarith, by linarith [hl_sum w], ?_⟩
          have := hl_comb w
          simpa [hw2] using this
        rcases P.edges_meet (k - 1) i hikm.symm ⟨hw_ekm, hw_ei⟩ with hwa | hwb
        · have : l1 w = 0 := by rw [hwa]; exact hl_a.2.1
          linarith
        · have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
          rw [hk1] at hwb
          rw [hwb] at hw_ei; exact hvk_not_ei hw_ei
      · push Not at hw0
        let s' := -l0 w / (l0 z - l0 w)
        have hdenom' : 0 < l0 z - l0 w := by linarith [hz.1]
        have hs'0 : 0 < s' := div_pos (by linarith) hdenom'
        have hs'1 : s' < 1 := (div_lt_one hdenom').mpr (by linarith [hz.1])
        set w' := (1 - s') • w + s' • z
        have hw'_ei : w' ∈ P.edge i :=
          (convex_segment _ _).segment_subset hw_ei hi ⟨1 - s', s', by linarith, hs'0.le, by ring, rfl⟩
        have hw'2 : 0 < l2 w' := by
          rw [(hl_aff (1 - s') s' w z (by ring)).2.2, hw2]; nlinarith [hz.2.2, hs'0]
        have hw'1 : β₀ < l1 w' := by
          rw [(hl_aff (1 - s') s' w z (by ring)).2.1]; nlinarith [hz.2.1, hw1, hs'0, hs'1]
        have hw'0 : l0 w' = 0 := by
          rw [(hl_aff (1 - s') s' w z (by ring)).1]
          dsimp only [s']; field_simp [ne_of_gt hdenom']; ring
        have hw'_ek : w' ∈ P.edge k := by
          rw [ClosedPolygon.edge]
          refine ⟨l1 w', l2 w', by linarith, hw'2.le, by linarith [hl_sum w'], ?_⟩
          have := hl_comb w'
          simpa [hw'0] using this
        rcases P.edges_meet k i hik.symm ⟨hw'_ek, hw'_ei⟩ with hwb | hwc
        · rw [hwb] at hw'_ei; exact hvk_not_ei hw'_ei
        · have : l1 w' = 0 := by rw [hwc]; exact hl_c.2.1
          linarith
  -- Step 2: `U` is convex, hence preconnected
  have hU_conv : Convex ℝ U := by
    intro x hx y hy s t hs ht hst
    have hcomb_gt : ∀ {c0 A B : ℝ}, c0 < A → c0 < B → c0 < s * A + t * B := by
      intro c0 A B hA hB
      have h1 : s * c0 + t * c0 = c0 := by linear_combination c0 * hst
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        rw [zero_mul, zero_add, ht1, one_mul]; exact hB
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith only [hspos, ht, h1, hA, hB]
    obtain ⟨h0, h1, h2⟩ := hl_aff s t x y hst
    exact ⟨h0.symm ▸ hcomb_gt hx.1 hy.1,
           h1.symm ▸ hcomb_gt hx.2.1 hy.2.1,
           h2.symm ▸ hcomb_gt hx.2.2 hy.2.2⟩
  -- Step 3: `U` meets `inside P.carrier` near `b = P.vertex k`
  obtain ⟨D_strip⟩ := Schoenflies.exists_stripData P
  have hU_meets : ∃ z ∈ U, z ∈ Schoenflies.inside P.carrier := by
    -- Pick a point `x` on `P.edge k` near `b` with `l1 x > β₀`
    have hlen : 0 < P.len k := ClosedPolygon.len_pos
    let t_param : ℝ := (1 - β₀) / 2
    have ht0 : 0 < t_param := by dsimp only [t_param]; linarith
    have ht1 : t_param < 1 := by dsimp only [t_param]; linarith
    let c_param : ℝ := t_param * P.len k
    have hc0 : 0 < c_param := mul_pos ht0 hlen
    have hc1 : c_param < P.len k := by dsimp only [c_param]; nlinarith
    obtain ⟨r, hr, _, _, hL_in, hL_out⟩ := local_half_balls_of_sideL P D_strip k hc0 hc1
    -- At `x = P.pt k c_param = (1 - t_param) • b + t_param • c`:
    have hx_eq : P.pt k c_param = (1 - t_param) • b + t_param • c := by
      have h1 : P.pt k c_param = b + t_param • (P.len k • P.tang k) := by
        simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero, c_param, b]
        rw [smul_smul]
      rw [h1, ClosedPolygon.len_smul_tang]
      simp only [b, c]; module
    have hD_sign : 0 < D ↔ IsCCW P := by
      rw [isCCW_iff_lexMin_det P hk]
      have : Plane.det (c - b) (a - b) = D := by simp [D, Plane.det]; ring
      rw [this]
    -- `l0 (P.off k c_param s) = s * P.len k / D`!
    have hl0_off : ∀ s : ℝ, l0 (P.off k c_param s) = s * P.len k / D := by
      intro s
      have hcb : c - b = P.len k • P.tang k := (ClosedPolygon.len_smul_tang (P := P) (i := k)).symm
      have hca : Plane.det (P.tang k) (P.off k c_param s - P.vertex k) = s := by
        change coordAcross (P.vertex k) (P.tang k) (P.off k c_param s) = s
        exact ClosedPolygon.coordAcross_off
      rw [show l0 (P.off k c_param s) = Plane.det (c - b) (P.off k c_param s - b) / D from rfl,
        hcb, Plane.det_smul_left, show b = P.vertex k from rfl, hca]
      ring
    -- Continuity of `l1` and `l2` at `x = P.pt k c_param` where `l1 x = 1 - t_param > β₀` and `l2 x = t_param > 0`
    have hl1_x : β₀ < l1 (P.pt k c_param) := by
      rw [hx_eq, (hl_aff (1 - t_param) t_param b c (by ring)).2.1, hl_b.2.1, hl_c.2.1]
      dsimp only [t_param]; linarith
    have hl2_x : 0 < l2 (P.pt k c_param) := by
      rw [hx_eq, (hl_aff (1 - t_param) t_param b c (by ring)).2.2, hl_b.2.2, hl_c.2.2]
      linarith
    have hcont_l : ∀ u q : Plane, Continuous (fun p : Plane => Plane.det u (p - q) / D) := fun u q => by
      have hfun : (fun p : Plane => Plane.det u (p - q) / D) =
          (fun p : Plane => (u 0 * (p 1 - q 1) - u 1 * (p 0 - q 0)) / D) := by
        funext p; simp [Plane.det]
      rw [hfun]; fun_prop
    have hopen_12 : IsOpen {p : Plane | β₀ < l1 p ∧ 0 < l2 p} :=
      (isOpen_lt continuous_const (hcont_l (a - c) c)).inter
        (isOpen_lt continuous_const (hcont_l (b - a) a))
    obtain ⟨r1, hr1, hball12⟩ := Metric.isOpen_iff.mp hopen_12 (P.pt k c_param) ⟨hl1_x, hl2_x⟩
    let s : ℝ := min r r1 / 2
    have hs : 0 < s := by dsimp only [s]; linarith [lt_min hr hr1]
    have hs_r : s < r := by dsimp only [s]; linarith [min_le_left r r1, lt_min hr hr1]
    have hs_r1 : s < r1 := by dsimp only [s]; linarith [min_le_right r r1, lt_min hr hr1]
    rcases stripData_sides_dichotomy P D_strip with ⟨hLin, _⟩ | ⟨_, hLout⟩
    · -- CCW: `D > 0`, pick `P.off k c_param s`
      have hDpos : 0 < D := hD_sign.mpr ⟨D_strip, hLin⟩
      refine ⟨P.off k c_param s, ?_, ?_⟩
      · have h12 := hball12 (by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]; exact hs_r1)
        refine ⟨?_, h12.1, h12.2⟩
        rw [hl0_off s]
        exact div_pos (mul_pos hs hlen) hDpos
      · exact (hL_in hLin).1 ⟨by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs]; exact hs_r,
          by simp [ClosedPolygon.coordAcross_off]; exact hs⟩
    · -- CW: `D < 0`, pick `P.off k c_param (-s)`
      have hnot_ccw : ¬ IsCCW P := by
        intro hccw
        have hDpos : 0 < D := hD_sign.mpr hccw
        have hpos_in := (IsCCW.local_half_balls_left hccw k hc0 hc1)
        obtain ⟨r2, hr2, _, _, h2in, _⟩ := hpos_in
        let s2 := min r r2 / 2
        have hs2 : 0 < s2 := by dsimp only [s2]; linarith [lt_min hr hr2]
        have zin : P.off k c_param s2 ∈ Schoenflies.inside P.carrier :=
          h2in ⟨by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs2]; dsimp only [s2]; linarith [min_le_right r r2, lt_min hr hr2],
                by simp [ClosedPolygon.coordAcross_off]; exact hs2⟩
        have zout : P.off k c_param s2 ∈ Schoenflies.outside P.carrier :=
          (hL_out hLout).2 ⟨by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hs2]; dsimp only [s2]; linarith [min_le_left r r2, lt_min hr hr2],
                by simp [ClosedPolygon.coordAcross_off]; exact hs2⟩
        exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside zin zout
      have hDneg : D < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hnot_ccw (hD_sign.mp h))) hD
      refine ⟨P.off k c_param (-s), ?_, ?_⟩
      · have h12 := hball12 (by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos hs]; exact hs_r1)
        refine ⟨?_, h12.1, h12.2⟩
        rw [hl0_off (-s)]
        exact div_pos_of_neg_of_neg (by nlinarith) hDneg
      · exact (hL_out hLout).1 ⟨by rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos hs]; exact hs_r,
          by simp [ClosedPolygon.coordAcross_off]; linarith⟩
  -- Step 4: Since `U` is connected, disjoint from `P.carrier`, and meets `inside P.carrier`, `U ⊆ inside P.carrier`!
  obtain ⟨z0, hz0U, hz0in⟩ := hU_meets
  have hcomp := hU_conv.isPreconnected.subset_connectedComponentIn hz0U hU_compl
  rwa [P.isSeparating_carrier.connectedComponentIn_eq_inside hz0in] at hcomp

set_option maxHeartbeats 400000 in
/-- Correctness of `findDiagonal`: it returns `(p, step)` with `2 ≤ step ≤ m + 2`,
`openSegment ℝ (P.vertex p) (P.vertex (p + step)) ⊆ inside P.carrier`, and
`segment ℝ (P.vertex p) (P.vertex (p + step)) ∩ P.carrier ⊆ {P.vertex p, P.vertex (p + step)}`. -/
theorem findDiagonal_spec {m : ℕ} (P : ClosedPolygon (m + 1))
    (v : ZMod (m + 4) → GaussianInt) (hv : ∀ i, P.vertex i = gaussianIntToPlane (v i)) :
    let res := findDiagonal m v
    2 ≤ res.2 ∧ res.2 ≤ m + 2 ∧
    openSegment ℝ (P.vertex res.1) (P.vertex (res.1 + (res.2 : ZMod (m + 4)))) ⊆
      Schoenflies.inside P.carrier ∧
    segment ℝ (P.vertex res.1) (P.vertex (res.1 + (res.2 : ZMod (m + 4)))) ∩ P.carrier ⊆
      {P.vertex res.1, P.vertex (res.1 + (res.2 : ZMod (m + 4)))} := by
  haveI : NeZero (m + 4) := ⟨Nat.succ_ne_zero _⟩
  have hinj : Function.Injective v := fun i j hij => P.vertex_inj (by rw [hv i, hv j, hij])
  set k := lexMinIdx (m + 1) v
  have hk : ∀ j : ZMod (m + 4), j ≠ k → planeLexLt (P.vertex k) (P.vertex j) := fun j hj => by
    rw [hv, hv]; exact lexMinIdx_spec (m + 1) v hinj j hj
  set a := P.vertex (k - 1)
  set b := P.vertex k
  set c := P.vertex (k + 1)
  set D := Plane.det (b - a) (c - a)
  have hD : D ≠ 0 := by
    have hc := P.corner k
    have heq : Plane.det (b - a) (c - a) = -Plane.det (a - b) (c - b) := by
      simp [Plane.det]; ring
    rw [show D = Plane.det (b - a) (c - a) from rfl, heq]
    exact neg_ne_zero.mpr hc
  have hD_int : Plane.det (gaussianIntToPlane (v k) - gaussianIntToPlane (v (k - 1)))
      (gaussianIntToPlane (v (k + 1)) - gaussianIntToPlane (v (k - 1))) ≠ 0 := by
    simpa [a, b, c, D, hv] using hD
  let l0 : Plane → ℝ := fun p => Plane.det (c - b) (p - b) / D
  let l1 : Plane → ℝ := fun p => Plane.det (a - c) (p - c) / D
  let l2 : Plane → ℝ := fun p => Plane.det (b - a) (p - a) / D
  have hl_aff : ∀ (s t : ℝ) (p q : Plane), s + t = 1 →
      l0 (s • p + t • q) = s * l0 p + t * l0 q ∧
      l1 (s • p + t • q) = s * l1 p + t * l1 q ∧
      l2 (s • p + t • q) = s * l2 p + t * l2 q := by
    intro s t p q hst
    have hdet_aff : ∀ u q0 : Plane, Plane.det u ((s • p + t • q) - q0) =
        s * Plane.det u (p - q0) + t * Plane.det u (q - q0) := by
      intro u q0
      have hsub : (s • p + t • q) - q0 = s • (p - q0) + t • (q - q0) := by
        ext i; simp only [Plane.sub_apply, Plane.add_apply, Plane.smul_apply]
        linear_combination q0 i * hst
      rw [hsub, Plane.det_add_right, Plane.det_smul_right, Plane.det_smul_right]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [l0, l1, l2, hdet_aff] <;> ring
  have hl_sum : ∀ p : Plane, l0 p + l1 p + l2 p = 1 := fun p => (barycentric_coords hD p).1
  have hl_comb : ∀ p : Plane, l0 p • a + l1 p • b + l2 p • c = p := fun p => (barycentric_coords hD p).2
  have hl_a : l0 a = 1 ∧ l1 a = 0 ∧ l2 a = 0 := by
    refine ⟨?_, by simp [l1, Plane.det_self], by simp [l2, Plane.det]⟩
    have : Plane.det (c - b) (a - b) = D := by simp [D, Plane.det]; ring
    simp [l0, this, hD]
  have hl_b : l0 b = 0 ∧ l1 b = 1 ∧ l2 b = 0 := by
    refine ⟨by simp [l0, Plane.det], ?_, by simp [l2, Plane.det_self]⟩
    have : Plane.det (a - c) (b - c) = D := by simp [D, Plane.det]; ring
    simp [l1, this, hD]
  have hl_c : l0 c = 0 ∧ l1 c = 0 ∧ l2 c = 1 := by
    refine ⟨by simp [l0, Plane.det_self], by simp [l1, Plane.det], ?_⟩
    simp [l2, D, hD]
  have hseg_of_open : ∀ {x y : Plane},
      openSegment ℝ x y ⊆ Schoenflies.inside P.carrier →
      segment ℝ x y ∩ P.carrier ⊆ {x, y} := by
    intro x y hopen z ⟨hzs, hzc⟩
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hz_open : z ∈ openSegment ℝ x y := by
      rw [segment_eq_image ℝ] at hzs
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hzs
      have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => hnot.1 (by simp [← h]))
      have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => hnot.2 (by simp [h]))
      exact ⟨1 - t, t, by linarith, ht0', by ring, rfl⟩
    exact (hopen hz_open).1 hzc
  -- Unfold `findDiagonal` and split on `cands`
  dsimp only [findDiagonal]
  set cands : List (ZMod (m + 4)) :=
    (List.finRange (m + 4)).filterMap fun i =>
      let j : ZMod (m + 4) := (i.1 : ZMod (m + 4))
      if j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧ inClosedTriInt (v (k - 1)) (v k) (v (k + 1)) (v j)
      then some j else none
  have hcands_mem : ∀ j : ZMod (m + 4), j ∈ cands ↔
      j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧
      0 ≤ l0 (P.vertex j) ∧ 0 ≤ l1 (P.vertex j) ∧ 0 ≤ l2 (P.vertex j) := by
    intro j
    simp only [cands, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hcond
      injection hi with hij
      subst hij
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      have htri := (inClosedTriInt_iff hD_int).mp h4
      refine ⟨h1, h2, h3, ?_⟩
      simpa only [l0, l1, l2, a, b, c, D, hv] using htri
    · rintro ⟨h1, h2, h3, h0, h1', h2'⟩
      refine ⟨⟨j.val, j.val_lt⟩, ?_⟩
      have hcast : ((j.val : ℕ) : ZMod (m + 4)) = j := ZMod.natCast_zmod_val j
      simp only [hcast]
      have htri : inClosedTriInt (v (k - 1)) (v k) (v (k + 1)) (v j) = true :=
        (inClosedTriInt_iff hD_int).mpr (by
          simpa only [l0, l1, l2, a, b, c, D, hv] using And.intro h0 (And.intro h1' h2'))
      rw [if_pos ⟨h1, h2, h3, htri⟩]
  cases hc : cands with
  | nil =>
    -- Case 1: No other vertex lies in closed triangle `(a, b, c)` → ear diagonal `(k - 1, k + 1)`
    dsimp only
    have hstep2 : 2 ≤ m + 2 := by omega
    have hkp : (k - 1 : ZMod (m + 4)) + ((2 : ℕ) : ZMod (m + 4)) = k + 1 := by push_cast; ring
    rw [hkp]
    have hno_vert : ∀ j : ZMod (m + 4), j ≠ k →
        0 ≤ l0 (P.vertex j) → 0 ≤ l1 (P.vertex j) → 0 ≤ l2 (P.vertex j) → l1 (P.vertex j) ≤ 0 := by
      intro j hjk h0 h1 h2
      by_cases hja : j = k - 1
      · rw [hja]; exact le_of_eq hl_a.2.1
      · by_cases hjc : j = k + 1
        · rw [hjc]; exact le_of_eq hl_c.2.1
        · exfalso
          have hm : j ∈ cands := (hcands_mem j).mpr ⟨hja, hjk, hjc, h0, h1, h2⟩
          rw [hc] at hm; exact List.not_mem_nil hm
    have hU_in : {p : Plane | 0 < l0 p ∧ 0 < l1 p ∧ 0 < l2 p} ⊆ Schoenflies.inside P.carrier :=
      open_subtriangle_subset_inside P hk le_rfl one_pos hno_vert
    -- Prove `openSegment ℝ a c` is disjoint from `P.carrier`
    have hopen_compl : openSegment ℝ a c ⊆ P.carrierᶜ := by
      intro z hz hcar
      obtain ⟨r1, r2, hr1, hr2, hr12, hrz⟩ := hz
      have hz0 : 0 < l0 z := by
        rw [← hrz, (hl_aff r1 r2 a c hr12).1, hl_a.1, hl_c.1]; linarith
      have hz1 : l1 z = 0 := by
        rw [← hrz, (hl_aff r1 r2 a c hr12).2.1, hl_a.2.1, hl_c.2.1]; ring
      have hz2 : 0 < l2 z := by
        rw [← hrz, (hl_aff r1 r2 a c hr12).2.2, hl_a.2.2, hl_c.2.2]; linarith
      rw [ClosedPolygon.carrier, Set.mem_iUnion] at hcar
      obtain ⟨i, hi⟩ := hcar
      -- `i ≠ k` and `i ≠ k - 1`
      have hik : i ≠ k := by
        rintro rfl
        rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
        obtain ⟨t, _, rfl⟩ := hi
        have h0 := (hl_aff (1 - t) t b c (by ring)).1
        rw [hl_b.1, hl_c.1] at h0; linarith
      have hikm : i ≠ k - 1 := by
        rintro rfl
        rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
        obtain ⟨t, _, rfl⟩ := hi
        dsimp only at hz2
        have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
        have h2 := (hl_aff (1 - t) t a b (by ring)).2.2
        rw [hl_a.2.2, hl_b.2.2] at h2
        rw [hk1] at hz2
        change 0 < l2 ((1 - t) • a + t • b) at hz2
        linarith
      -- Neither endpoint of `edge i` can have `l1 > 0` (otherwise `openSegment` enters `U ⊆ inside`)
      have hle_zero : ∀ p ∈ P.edge i, l1 p ≤ 0 := by
        intro p hp
        by_contra hpos
        push Not at hpos
        -- For tiny `t > 0`, `(1 - t) • z + t • p ∈ U ∩ P.edge i`, contradicting `U ⊆ inside`
        have hpos_t : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            0 < (1 - t) * l0 z + t * l0 p ∧ 0 < (1 - t) * l2 z + t * l2 p := by
          let M := max (|l0 p - l0 z| + 1) (|l2 p - l2 z| + 1)
          have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
          let t := min (1 / 2) (min (l0 z) (l2 z) / (2 * M))
          have ht0 : 0 < t := lt_min (by norm_num) (div_pos (lt_min hz0 hz2) (by positivity))
          have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have ht_le : t ≤ min (l0 z) (l2 z) / (2 * M) := min_le_right _ _
          have h1 : t * (l0 z - l0 p) < l0 z := by
            have hle1 : l0 z - l0 p ≤ |l0 p - l0 z| + 1 := by
              have := neg_le_abs (l0 p - l0 z); linarith
            have hle2 : |l0 p - l0 z| + 1 ≤ M := le_max_left _ _
            have hmul : t * M ≤ min (l0 z) (l2 z) / 2 := by
              have := mul_le_mul_of_nonneg_right ht_le hM.le
              have hne : M ≠ 0 := ne_of_gt hM
              have hsimp : min (l0 z) (l2 z) / (2 * M) * M = min (l0 z) (l2 z) / 2 := by
                field_simp [hne]
              linarith
            have := min_le_left (l0 z) (l2 z)
            nlinarith
          have h2 : t * (l2 z - l2 p) < l2 z := by
            have hle1 : l2 z - l2 p ≤ |l2 p - l2 z| + 1 := by
              have := neg_le_abs (l2 p - l2 z); linarith
            have hle2 : |l2 p - l2 z| + 1 ≤ M := le_max_right _ _
            have hmul : t * M ≤ min (l0 z) (l2 z) / 2 := by
              have := mul_le_mul_of_nonneg_right ht_le hM.le
              have hne : M ≠ 0 := ne_of_gt hM
              have hsimp : min (l0 z) (l2 z) / (2 * M) * M = min (l0 z) (l2 z) / 2 := by
                field_simp [hne]
              linarith
            have := min_le_right (l0 z) (l2 z)
            nlinarith
          exact ⟨t, ht0, ht1, by linarith, by linarith⟩
        obtain ⟨t, ht0, ht1, h0t, h2t⟩ := hpos_t
        set w := (1 - t) • z + t • p
        have hw_ei : w ∈ P.edge i :=
          (convex_segment _ _).segment_subset hi hp ⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩
        have hw_U : w ∈ {q : Plane | 0 < l0 q ∧ 0 < l1 q ∧ 0 < l2 q} := by
          obtain ⟨e0, e1, e2⟩ := hl_aff (1 - t) t z p (by ring)
          exact ⟨e0.symm ▸ h0t, by rw [e1, hz1]; nlinarith, e2.symm ▸ h2t⟩
        exact (hU_in hw_U).1 (ClosedPolygon.edge_subset_carrier hw_ei)
      -- Thus both endpoints of `edge i` have `l1 ≤ 0`, and since `z ∈ edge i` has `l1 z = 0`
      -- and neither endpoint can be `z` (no other vertex in closed triangle `(a,b,c)`), both have `l1 = 0`!
      have hne_z : ∀ j : ZMod (m + 4), P.vertex j ≠ z := by
        intro j hjz
        by_cases hjk : j = k
        · rw [hjk] at hjz; rw [← hjz] at hz1; change l1 b = 0 at hz1; linarith [hl_b.2.1]
        · by_cases hja : j = k - 1
          · rw [hja] at hjz; rw [← hjz] at hz2; change 0 < l2 a at hz2; linarith [hl_a.2.2]
          · by_cases hjc : j = k + 1
            · rw [hjc] at hjz; rw [← hjz] at hz0; change 0 < l0 c at hz0; linarith [hl_c.1]
            · have hm : j ∈ cands := (hcands_mem j).mpr
                ⟨hja, hjk, hjc, by rw [hjz]; exact hz0.le, by rw [hjz, hz1], by rw [hjz]; exact hz2.le⟩
              rw [hc] at hm; exact List.not_mem_nil hm
      rw [ClosedPolygon.edge, segment_eq_image ℝ] at hi
      obtain ⟨t, ht, htz⟩ := hi
      dsimp only at htz
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hne_z i (by simpa [← h] using htz))
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => hne_z (i + 1) (by simpa [h] using htz))
      have h1i : l1 (P.vertex i) ≤ 0 := hle_zero _ (left_mem_segment ℝ _ _)
      have h1i1 : l1 (P.vertex (i + 1)) ≤ 0 := hle_zero _ (right_mem_segment ℝ _ _)
      have hl1z : (1 - t) * l1 (P.vertex i) + t * l1 (P.vertex (i + 1)) = 0 := by
        rw [← (hl_aff (1 - t) t _ _ (by ring)).2.1, htz, hz1]
      have h1i_eq : l1 (P.vertex i) = 0 := by nlinarith only [ht0, ht1, h1i, h1i1, hl1z]
      have h1i1_eq : l1 (P.vertex (i + 1)) = 0 := by nlinarith only [ht0, ht1, h1i, h1i1, hl1z]
      -- Both `v_i` and `v_{i+1}` lie on the line `l1 = 0`, and neither has `l0 ∈ (0, 1)` (i.e. `l0 > 0 ∧ l2 > 0`)
      have hnot_mid : ∀ j : ZMod (m + 4), l1 (P.vertex j) = 0 →
          l0 (P.vertex j) ≤ 0 ∨ 1 ≤ l0 (P.vertex j) := by
        intro j hj1
        by_contra h
        push Not at h
        have hj2 : 0 < l2 (P.vertex j) := by linarith [hl_sum (P.vertex j)]
        have hjk : j ≠ k := by rintro rfl; linarith [hl_b.2.1]
        have hja : j ≠ k - 1 := by rintro rfl; linarith [hl_a.1]
        have hjc : j ≠ k + 1 := by rintro rfl; linarith [hl_c.1]
        have hm : j ∈ cands := (hcands_mem j).mpr ⟨hja, hjk, hjc, h.1.le, hj1.ge, hj2.le⟩
        rw [hc] at hm; exact List.not_mem_nil hm
      -- Since `l0 z ∈ (0, 1)` is a convex combination of `l0 (v_i)` and `l0 (v_{i+1})`, one is `≤ 0` and the other `≥ 1`
      have hl0z : l0 z = (1 - t) * l0 (P.vertex i) + t * l0 (P.vertex (i + 1)) := by
        rw [← htz]; exact (hl_aff (1 - t) t _ _ (by ring)).1
      have hl0z_lt : l0 z < 1 := by linarith [hl_sum z]
      have hspan : (l0 (P.vertex i) ≤ 0 ∧ 1 ≤ l0 (P.vertex (i + 1))) ∨
                   (1 ≤ l0 (P.vertex i) ∧ l0 (P.vertex (i + 1)) ≤ 0) := by
        rcases hnot_mid i h1i_eq with h1 | h1 <;> rcases hnot_mid (i + 1) h1i1_eq with h2 | h2
        · exfalso; nlinarith only [ht0, ht1, hz0, hl0z, h1, h2]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; nlinarith only [ht0, ht1, hl0z_lt, hl0z, h1, h2]
      -- Therefore BOTH `a` (at `l0 = 1, l1 = 0`) and `c` (at `l0 = 0, l1 = 0`) lie in `P.edge i`!
      have hac_mem : a ∈ P.edge i ∧ c ∈ P.edge i := by
        have hline_pt : ∀ (p q : Plane) (r : ℝ), l1 p = 0 → l1 q = 0 →
            l0 p ≤ r → r ≤ l0 q → l0 p < l0 q →
            r • a + (1 - r) • c ∈ segment ℝ p q := by
          intro p q r hp1 hq1 hpr hrq hpq
          let u := (r - l0 p) / (l0 q - l0 p)
          have hden : 0 < l0 q - l0 p := by linarith
          refine ⟨1 - u, u, by dsimp only [u]; rw [sub_nonneg, div_le_one hden]; linarith,
            div_nonneg (by linarith) hden.le, by ring, ?_⟩
          have hp_eq : p = l0 p • a + (1 - l0 p) • c := by
            have h2 : l2 p = 1 - l0 p := by linarith [hl_sum p]
            have := hl_comb p; simpa [hp1, h2] using this.symm
          have hq_eq : q = l0 q • a + (1 - l0 q) • c := by
            have h2 : l2 q = 1 - l0 q := by linarith [hl_sum q]
            have := hl_comb q; simpa [hq1, h2] using this.symm
          rw [hp_eq, hq_eq]
          have hcoeff : (1 - u) * l0 p + u * l0 q = r := by
            dsimp only [u]; field_simp [ne_of_gt hden]; ring
          have hcoeff2 : (1 - u) * (1 - l0 p) + u * (1 - l0 q) = 1 - r := by linarith
          calc (1 - u) • (l0 p • a + (1 - l0 p) • c) + u • (l0 q • a + (1 - l0 q) • c)
              = ((1 - u) * l0 p + u * l0 q) • a + ((1 - u) * (1 - l0 p) + u * (1 - l0 q)) • c := by module
            _ = r • a + (1 - r) • c := by rw [hcoeff, hcoeff2]
        have h1a : (1 : ℝ) • a + (1 - 1 : ℝ) • c = a := by simp
        have h0c : (0 : ℝ) • a + (1 - 0 : ℝ) • c = c := by simp
        rcases hspan with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩
        · exact ⟨h1a ▸ hline_pt (P.vertex i) (P.vertex (i + 1)) 1 h1i_eq h1i1_eq (by linarith) hi1 (by linarith),
                 h0c ▸ hline_pt (P.vertex i) (P.vertex (i + 1)) 0 h1i_eq h1i1_eq hi0 (by linarith) (by linarith)⟩
        · rw [ClosedPolygon.edge, segment_symm]
          exact ⟨h1a ▸ hline_pt (P.vertex (i + 1)) (P.vertex i) 1 h1i1_eq h1i_eq (by linarith) hi0 (by linarith),
                 h0c ▸ hline_pt (P.vertex (i + 1)) (P.vertex i) 0 h1i1_eq h1i_eq hi1 (by linarith) (by linarith)⟩
      -- Since `a ∈ P.edge i ∩ P.edge (k - 1)` and `c ∈ P.edge i ∩ P.edge k`, both `a` and `c` must be endpoints of `edge i`!
      have ha_ep : a = P.vertex i ∨ a = P.vertex (i + 1) :=
        P.edges_meet i (k - 1) hikm ⟨hac_mem.1, left_mem_segment ℝ _ _⟩
      have hc_ep : c = P.vertex i ∨ c = P.vertex (i + 1) :=
        P.edges_meet i k hik ⟨hac_mem.2, right_mem_segment ℝ _ _⟩
      -- So `{i, i + 1} = {k - 1, k + 1}`, impossible in `ZMod (m + 4)` since `(k + 1) - (k - 1) = 2 ≠ ±1`!
      have hcard_contra : ∀ (x y : ZMod (m + 4)), y = x + 1 → (x = k - 1 ∧ y = k + 1) ∨ (x = k + 1 ∧ y = k - 1) → False := by
        intro x y hxy hpair
        haveI : Fact (1 < m + 4) := ⟨by omega⟩
        rcases hpair with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · have h1 : (1 : ZMod (m + 4)) = 0 := by linear_combination hxy - hy
          have := ZMod.val_one (m + 4); rw [h1, ZMod.val_zero] at this; omega
        · have h3 : (3 : ZMod (m + 4)) = 0 := by linear_combination hy - hxy
          have hval : ((3 : ℕ) : ZMod (m + 4)).val = 3 := ZMod.val_natCast_of_lt (by omega)
          rw [show ((3 : ℕ) : ZMod (m + 4)) = 3 from rfl, h3, ZMod.val_zero] at hval
          omega
      have ha_ne_c : a ≠ c := by
        intro hac
        have h2 : (2 : ZMod (m + 4)) = 0 := by
          have := P.vertex_inj hac; linear_combination -this
        have hval : ((2 : ℕ) : ZMod (m + 4)).val = 2 := ZMod.val_natCast_of_lt (by omega)
        rw [show ((2 : ℕ) : ZMod (m + 4)) = 2 from rfl, h2, ZMod.val_zero] at hval; omega
      rcases ha_ep with ha1 | ha2 <;> rcases hc_ep with hc1 | hc2
      · exact ha_ne_c (ha1.trans hc1.symm)
      · exact hcard_contra i (i + 1) rfl (Or.inl ⟨(P.vertex_inj ha1).symm, (P.vertex_inj hc2).symm⟩)
      · exact hcard_contra i (i + 1) rfl (Or.inr ⟨(P.vertex_inj hc1).symm, (P.vertex_inj ha2).symm⟩)
      · exact ha_ne_c (ha2.trans hc2.symm)
    -- Now `U ∪ openSegment ℝ a c` is convex, disjoint from `P.carrier`, and meets `inside` via `U`!
    have hopen_in : openSegment ℝ a c ⊆ Schoenflies.inside P.carrier := by
      let W := {p : Plane | 0 < l0 p ∧ 0 < l1 p ∧ 0 < l2 p} ∪ openSegment ℝ a c
      have hW_compl : W ⊆ P.carrierᶜ := Set.union_subset (fun z hz => (hU_in hz).1) hopen_compl
      have hW_conv : Convex ℝ W := by
        -- `W = {p | 0 < l0 p ∧ 0 ≤ l1 p ∧ 0 < l2 p}`!
        have hW_eq : W = {p : Plane | 0 < l0 p ∧ 0 ≤ l1 p ∧ 0 < l2 p} := by
          ext p; constructor
          · rintro (⟨h0, h1, h2⟩ | ⟨r1, r2, hr1, hr2, hr12, rfl⟩)
            · exact ⟨h0, h1.le, h2⟩
            · simp only [Set.mem_setOf_eq]
              obtain ⟨e0, e1, e2⟩ := hl_aff r1 r2 a c hr12
              rw [e0, e1, e2, hl_a.1, hl_a.2.1, hl_a.2.2, hl_c.1, hl_c.2.1, hl_c.2.2]
              exact ⟨by linarith, by linarith, by linarith⟩
          · rintro ⟨h0, h1, h2⟩
            rcases lt_or_eq_of_le h1 with h1pos | h1zero
            · exact Or.inl ⟨h0, h1pos, h2⟩
            · right
              refine ⟨l0 p, l2 p, h0, h2, by linarith [hl_sum p], ?_⟩
              have := hl_comb p; simpa [← h1zero] using this
        rw [hW_eq]
        intro x hx y hy s t hs ht hst
        have hcomb_pos : ∀ {A B : ℝ}, 0 < A → 0 < B → 0 < s * A + t * B := by
          intro A B hA hB
          by_cases hs0 : s = 0
          · subst hs0; simp only [zero_mul, zero_add]; nlinarith only [hst, hB]
          · nlinarith only [hs, ht, hst, hA, hB, lt_of_le_of_ne hs (Ne.symm hs0)]
        obtain ⟨e0, e1, e2⟩ := hl_aff s t x y hst
        exact ⟨e0.symm ▸ hcomb_pos hx.1 hy.1, e1.symm ▸ by nlinarith only [hs, ht, hx.2.1, hy.2.1],
               e2.symm ▸ hcomb_pos hx.2.2 hy.2.2⟩
      have hcent : ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ∈ W := by
        left
        have hpt : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c =
            (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c := by module
        rw [hpt]
        simp only [Set.mem_setOf_eq]
        obtain ⟨e0, e1, e2⟩ := hl_aff (2 / 3) (1 / 3) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) c (by ring)
        obtain ⟨f0, f1, f2⟩ := hl_aff (1 / 2) (1 / 2) a b (by ring)
        rw [e0, e1, e2, f0, f1, f2, hl_a.1, hl_a.2.1, hl_a.2.2, hl_b.1, hl_b.2.1, hl_b.2.2,
          hl_c.1, hl_c.2.1, hl_c.2.2]
        norm_num
      have hcent_in : ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ∈ Schoenflies.inside P.carrier := by
        apply hU_in
        rcases hcent with h | h
        · exact h
        · exfalso
          obtain ⟨r1, r2, _, _, hr12, heq⟩ := h
          have h1 := congrArg l1 heq
          have hpt : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c =
              (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c := by module
          rw [hpt, (hl_aff (2 / 3) (1 / 3) _ _ (by ring)).2.1,
            (hl_aff (1 / 2) (1 / 2) _ _ (by ring)).2.1,
            (hl_aff r1 r2 a c hr12).2.1, hl_a.2.1, hl_b.2.1, hl_c.2.1] at h1
          linarith
      have hcomp := hW_conv.isPreconnected.subset_connectedComponentIn hcent hW_compl
      rw [P.isSeparating_carrier.connectedComponentIn_eq_inside hcent_in] at hcomp
      exact Set.subset_union_right.trans hcomp
    exact ⟨le_rfl, hstep2, hopen_in, hseg_of_open hopen_in⟩
  | cons j0 rest =>
    -- Case 2: Some vertices lie in closed triangle `(a, b, c)` → diagonal `(k, best)`
    dsimp only
    let score : ZMod (m + 4) → ℤ := fun j => triApexScoreInt (v (k - 1)) (v k) (v (k + 1)) (v j)
    let stepFn : ZMod (m + 4) → ZMod (m + 4) → ZMod (m + 4) := fun cur j =>
      if score cur < score j then j else cur
    set best := rest.foldl stepFn j0
    have hfold_spec : ∀ (l : List (ZMod (m + 4))) (init : ZMod (m + 4)),
        (l.foldl stepFn init = init ∨ l.foldl stepFn init ∈ l) ∧
        score init ≤ score (l.foldl stepFn init) ∧
        ∀ x ∈ l, score x ≤ score (l.foldl stepFn init) := by
      intro l
      induction l with
      | nil =>
        intro init
        exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨hmem, hge_init, hge_xs⟩ := ih (stepFn init x)
        have hstep_mem : stepFn init x = init ∨ stepFn init x = x := by
          dsimp only [stepFn]; split_ifs <;> simp
        have hstep_ge1 : score init ≤ score (stepFn init x) := by
          dsimp only [stepFn]; split_ifs with h <;> omega
        have hstep_ge2 : score x ≤ score (stepFn init x) := by
          dsimp only [stepFn]; split_ifs with h <;> omega
        refine ⟨?_, le_trans hstep_ge1 hge_init, fun y hy => ?_⟩
        · rcases hmem with heq | hxs
          · rcases hstep_mem with h1 | h2
            · exact Or.inl (heq.trans h1)
            · right; rw [heq.trans h2]; exact List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ hxs)
        · rcases List.mem_cons.mp hy with rfl | hys
          · exact le_trans hstep_ge2 hge_init
          · exact hge_xs y hys
    have hbest_mem : best ∈ cands := by
      rw [hc]
      rcases (hfold_spec rest j0).1 with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    have hbest_max : ∀ j ∈ cands, score j ≤ score best := by
      intro j hj
      rw [hc] at hj
      rcases List.mem_cons.mp hj with hjj0 | hrest
      · rw [hjj0]; exact (hfold_spec rest j0).2.1
      · exact (hfold_spec rest j0).2.2 j hrest
    obtain ⟨hb_ne_a, hb_ne_b, hb_ne_c, hb0, hb1, hb2⟩ := (hcands_mem best).mp hbest_mem
    have hstep_cast : k + ((best - k).val : ZMod (m + 4)) = best := by
      rw [ZMod.natCast_zmod_val]; ring
    have hstep_ge : 2 ≤ (best - k).val := by
      by_contra hlt
      push Not at hlt
      have hcases : (best - k).val = 0 ∨ (best - k).val = 1 := by omega
      rcases hcases with h0 | h1
      · apply hb_ne_b
        have : best - k = 0 := by rw [← ZMod.natCast_zmod_val (best - k), h0]; simp
        linear_combination this
      · apply hb_ne_c
        have : best - k = 1 := by rw [← ZMod.natCast_zmod_val (best - k), h1]; simp
        linear_combination this
    have hstep_le : (best - k).val ≤ m + 2 := by
      have hlt : (best - k).val < m + 4 := (best - k).val_lt
      by_contra hgt
      push Not at hgt
      have hval : (best - k).val = m + 3 := by omega
      apply hb_ne_a
      have hcast : best - k = ((m + 3 : ℕ) : ZMod (m + 4)) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have hneg1 : ((m + 3 : ℕ) : ZMod (m + 4)) = -1 := by
        have h0 : ((m + 4 : ℕ) : ZMod (m + 4)) = 0 := ZMod.natCast_self _
        have h1 : ((m + 4 : ℕ) : ZMod (m + 4)) = ((m + 3 : ℕ) : ZMod (m + 4)) + 1 := by
          push_cast; ring
        linear_combination h0 - h1
      linear_combination hcast + hneg1
    -- `l0 (v best) > 0`, `l2 (v best) > 0`, `l1 (v best) < 1`
    have hb0_pos : 0 < l0 (P.vertex best) := by
      refine lt_of_le_of_ne hb0 (fun h0 => ?_)
      have hmem_ek : P.vertex best ∈ P.edge k := by
        rw [ClosedPolygon.edge]
        refine ⟨l1 (P.vertex best), l2 (P.vertex best), hb1, hb2, by linarith [hl_sum (P.vertex best)], ?_⟩
        have := hl_comb (P.vertex best); simpa [← h0] using this
      exact ClosedPolygon.vertex_notMem_edge (i := best) (j := k)
        (fun h => hb_ne_c (by linear_combination -h)) (fun h => hb_ne_b h.symm) hmem_ek
    have hb2_pos : 0 < l2 (P.vertex best) := by
      refine lt_of_le_of_ne hb2 (fun h2 => ?_)
      have hmem_ekm : P.vertex best ∈ P.edge (k - 1) := by
        rw [ClosedPolygon.edge]
        have hk1 : (k - 1 : ZMod (m + 4)) + 1 = k := by ring
        rw [hk1]
        refine ⟨l0 (P.vertex best), l1 (P.vertex best), hb0, hb1, by linarith [hl_sum (P.vertex best)], ?_⟩
        have := hl_comb (P.vertex best); simpa [← h2] using this
      exact ClosedPolygon.vertex_notMem_edge (i := best) (j := k - 1)
        (fun h => hb_ne_b (by linear_combination -h)) (fun h => hb_ne_a h.symm) hmem_ekm
    have hb1_lt : l1 (P.vertex best) < 1 := by linarith [hl_sum (P.vertex best)]
    -- Apply `open_subtriangle_subset_inside` with `β₀ = l1 (P.vertex best)`
    have hno_vert : ∀ j : ZMod (m + 4), j ≠ k →
        0 ≤ l0 (P.vertex j) → 0 ≤ l1 (P.vertex j) → 0 ≤ l2 (P.vertex j) →
        l1 (P.vertex j) ≤ l1 (P.vertex best) := by
      intro j hjk h0 h1 h2
      by_cases hja : j = k - 1
      · rw [hja, hl_a.2.1]; exact hb1
      · by_cases hjc : j = k + 1
        · rw [hjc, hl_c.2.1]; exact hb1
        · have hj_mem : j ∈ cands := (hcands_mem j).mpr ⟨hja, hjk, hjc, h0, h1, h2⟩
          have hsc : (score j : ℝ) ≤ (score best : ℝ) := by exact_mod_cast hbest_max j hj_mem
          have hcast_j : (score j : ℝ) = l1 (P.vertex j) * |D| := by
            simpa only [score, l1, a, b, c, D, hv] using triApexScoreInt_cast_real (p := v j) hD_int
          have hcast_b : (score best : ℝ) = l1 (P.vertex best) * |D| := by
            simpa only [score, l1, a, b, c, D, hv] using triApexScoreInt_cast_real (p := v best) hD_int
          rw [hcast_j, hcast_b] at hsc
          exact le_of_mul_le_mul_right hsc (abs_pos.mpr hD)
    have hU_in := open_subtriangle_subset_inside P hk hb1 hb1_lt hno_vert
    have hopen_in : openSegment ℝ b (P.vertex best) ⊆ Schoenflies.inside P.carrier := by
      intro z ⟨r1, r2, hr1, hr2, hr12, hrz⟩
      apply hU_in
      rw [← hrz]
      change 0 < l0 (r1 • b + r2 • P.vertex best) ∧
             l1 (P.vertex best) < l1 (r1 • b + r2 • P.vertex best) ∧
             0 < l2 (r1 • b + r2 • P.vertex best)
      obtain ⟨e0, e1, e2⟩ := hl_aff r1 r2 b (P.vertex best) hr12
      rw [e0, e1, e2, hl_b.1, hl_b.2.1, hl_b.2.2]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    rw [hstep_cast]
    exact ⟨hstep_ge, hstep_le, hopen_in, hseg_of_open hopen_in⟩

/-! ### Subpolygon splitting with collinear-endpoint merging -/

/-- If `det (p - q) (r - q) = 0`, `p ≠ q`, `r ≠ q`, and `openSegment ℝ p q` is disjoint from
`segment ℝ q r`, then `q ∈ openSegment ℝ p r`, and `p - q` is a negative multiple of `r - q`. -/
lemma collinear_mem_openSegment_of_disjoint {p q r : Plane}
    (hdet : Plane.det (p - q) (r - q) = 0) (hpq : p ≠ q) (hrq : r ≠ q)
    (hdisj : Disjoint (openSegment ℝ p q) (segment ℝ q r)) :
    q ∈ openSegment ℝ p r ∧
    segment ℝ p r = segment ℝ p q ∪ segment ℝ q r ∧
    ∃ c : ℝ, 0 < c ∧ p - q = c • (q - r) := by
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hrq' : r - q ≠ 0 := sub_ne_zero.mpr hrq
  -- Express `r - q = s • (p - q)` for some `s ≠ 0`
  have hcol : ∃ s : ℝ, r - q = s • (p - q) := by
    by_cases h0 : (p - q) 0 ≠ 0
    · refine ⟨(r - q) 0 / (p - q) 0, ?_⟩
      ext i; fin_cases i
      · change (r - q) 0 = (r - q) 0 / (p - q) 0 * (p - q) 0
        field_simp [h0]
      · change (r - q) 1 = (r - q) 0 / (p - q) 0 * (p - q) 1
        have hdet' : (p - q) 0 * (r - q) 1 - (p - q) 1 * (r - q) 0 = 0 := hdet
        field_simp [h0]; linarith
    · push Not at h0
      have h1 : (p - q) 1 ≠ 0 := by
        intro h1; apply hpq'; ext i; fin_cases i <;> [exact h0; exact h1]
      refine ⟨(r - q) 1 / (p - q) 1, ?_⟩
      ext i; fin_cases i
      · change (r - q) 0 = (r - q) 1 / (p - q) 1 * (p - q) 0
        have hdet' : (p - q) 0 * (r - q) 1 - (p - q) 1 * (r - q) 0 = 0 := hdet
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet'
        have hr0 : (r - q) 0 = 0 := (mul_eq_zero.mp hdet').resolve_left h1
        rw [h0, hr0, mul_zero]
      · change (r - q) 1 = (r - q) 1 / (p - q) 1 * (p - q) 1
        field_simp [h1]
  obtain ⟨s, hs⟩ := hcol
  have hs_ne : s ≠ 0 := by
    rintro rfl; rw [zero_smul] at hs; exact hrq' hs
  have hs_neg : s < 0 := by
    by_contra h
    push Not at h
    have hs_pos : 0 < s := lt_of_le_of_ne h (Ne.symm hs_ne)
    let t := min (1 / 2) (s / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hts : t / s ≤ 1 := (div_le_one hs_pos).mpr (by have := min_le_right (1 / 2) (s / 2); linarith)
    set z := q + t • (p - q)
    have hz_open : z ∈ openSegment ℝ p q :=
      ⟨t, 1 - t, ht0, by linarith, by ring, by simp only [z]; module⟩
    have hz_seg : z ∈ segment ℝ q r := by
      refine ⟨1 - t / s, t / s, by linarith, div_nonneg ht0.le hs_pos.le, by ring, ?_⟩
      have hts_mul : (t / s) * s = t := div_mul_cancel₀ t hs_ne
      calc (1 - t / s) • q + (t / s) • r
          = q + (t / s) • (r - q) := by module
        _ = q + (t / s) • (s • (p - q)) := by rw [hs]
        _ = q + ((t / s) * s) • (p - q) := by rw [smul_smul]
        _ = z := by rw [hts_mul]
    exact Set.disjoint_left.1 hdisj hz_open hz_seg
  have hden : 0 < 1 - s := by linarith
  have hq_open : q ∈ openSegment ℝ p r := by
    refine ⟨-s / (1 - s), 1 / (1 - s), div_pos (by linarith) hden, div_pos one_pos hden,
      by field_simp [ne_of_gt hden]; ring, ?_⟩
    have hr_eq : r = q + s • (p - q) := by rw [← hs]; abel
    rw [hr_eq]
    have h2 : (-s / (1 - s)) + (1 / (1 - s)) * s = 0 := by field_simp [ne_of_gt hden]; ring
    calc (-s / (1 - s)) • p + (1 / (1 - s)) • (q + s • (p - q))
        = ((-s / (1 - s)) + (1 / (1 - s)) * s) • p + ((1 / (1 - s)) * (1 - s)) • q := by module
      _ = q := by
        have h3 : (1 / (1 - s)) * (1 - s) = 1 := by field_simp [ne_of_gt hden]
        rw [h2, h3, zero_smul, one_smul, zero_add]
  have hseg_eq : segment ℝ p r = segment ℝ p q ∪ segment ℝ q r := by
    have hq_seg : q ∈ segment ℝ p r := openSegment_subset_segment ℝ p r hq_open
    refine Set.Subset.antisymm ?_ (Set.union_subset
      ((convex_segment p r).segment_subset (left_mem_segment ℝ p r) hq_seg)
      ((convex_segment p r).segment_subset hq_seg (right_mem_segment ℝ p r)))
    intro x hx
    rw [segment_eq_image ℝ] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    -- `q = (1 - u₀) • p + u₀ • r` where `u₀ = 1 / (1 - s) ∈ (0, 1)`
    let u₀ : ℝ := 1 / (1 - s)
    have hu₀0 : 0 < u₀ := div_pos one_pos hden
    have hu₀1 : u₀ < 1 := (div_lt_one hden).mpr (by linarith)
    have hq_u : q = (1 - u₀) • p + u₀ • r := by
      have hr_eq : r = q + s • (p - q) := by rw [← hs]; abel
      rw [hr_eq]
      have h1 : (1 - u₀) + u₀ * s = 0 := by dsimp only [u₀]; field_simp [ne_of_gt hden]; ring
      have h2 : u₀ * (1 - s) = 1 := by dsimp only [u₀]; field_simp [ne_of_gt hden]
      calc q = (0 : ℝ) • p + (1 : ℝ) • q := by simp
        _ = ((1 - u₀) + u₀ * s) • p + (u₀ * (1 - s)) • q := by rw [h1, h2]
        _ = (1 - u₀) • p + u₀ • (q + s • (p - q)) := by module
    by_cases htu : t ≤ u₀
    · left
      refine ⟨1 - t / u₀, t / u₀, by rw [sub_nonneg, div_le_one hu₀0]; exact htu,
        div_nonneg ht.1 hu₀0.le, by ring, ?_⟩
      rw [hq_u]
      have htu_mul : (t / u₀) * u₀ = t := div_mul_cancel₀ t (ne_of_gt hu₀0)
      calc (1 - t / u₀) • p + (t / u₀) • ((1 - u₀) • p + u₀ • r)
          = (1 - (t / u₀) * u₀) • p + ((t / u₀) * u₀) • r := by module
        _ = (1 - t) • p + t • r := by rw [htu_mul]
    · right
      push Not at htu
      have h1u : 0 < 1 - u₀ := by linarith
      let w := (t - u₀) / (1 - u₀)
      refine ⟨1 - w, w, by dsimp only [w]; rw [sub_nonneg, div_le_one h1u]; linarith [ht.2],
        div_nonneg (by linarith) h1u.le, by ring, ?_⟩
      rw [hq_u]
      have hw_mul : (1 - w) * (1 - u₀) = 1 - t := by
        dsimp only [w]; field_simp [ne_of_gt h1u]; ring
      have hw_r : (1 - w) * u₀ + w = t := by
        dsimp only [w]; field_simp [ne_of_gt h1u]; ring
      calc (1 - w) • ((1 - u₀) • p + u₀ • r) + w • r
          = ((1 - w) * (1 - u₀)) • p + ((1 - w) * u₀ + w) • r := by module
        _ = (1 - t) • p + t • r := by rw [hw_mul, hw_r]
  refine ⟨hq_open, hseg_eq, -s⁻¹, by exact neg_pos.mpr (inv_neg''.mpr hs_neg), ?_⟩
  have hqr : q - r = (-s) • (p - q) := by
    have : r - q = s • (p - q) := hs
    calc q - r = -(r - q) := by abel
      _ = -(s • (p - q)) := by rw [this]
      _ = (-s) • (p - q) := by module
  rw [hqr, smul_smul]
  have h1 : (-s⁻¹) * (-s) = 1 := by field_simp [hs_ne]
  rw [h1, one_smul]

/-- Flags for merging collinear endpoints when splitting along diagonal `(a, a + k)`. -/
def dropStartFlag {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) : Bool :=
  decide (intCross (v (a + (k : ZMod (m + 3))) - v a) (v (a + 1) - v a) = 0)

def dropEndFlag {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) : Bool :=
  decide (intCross (v (a + ((k - 1 : ℕ) : ZMod (m + 3))) - v (a + (k : ZMod (m + 3))))
                   (v a - v (a + (k : ZMod (m + 3)))) = 0)

def subPolyLo {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) : ℕ :=
  if dropStartFlag v a k then 1 else 0

def subPolyHi {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) : ℕ :=
  if dropEndFlag v a k then k - 1 else k

def subPolyLen {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) : ℕ :=
  subPolyHi v a k - subPolyLo v a k + 1

def subPolyVerts {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ) :
    ZMod (subPolyLen v a k - 3 + 3) → GaussianInt :=
  fun i => v (a + ((subPolyLo v a k + i.val : ℕ) : ZMod (m + 3)))

/-- Edge list of the forward arc of `P` from vertex `a` through `k` edges. -/
noncomputable def arcEdgeList {m : ℕ} (P : ClosedPolygon m) (a : ZMod (m + 3)) (k : ℕ) :
    List Piece :=
  (List.range k).map fun (t : ℕ) =>
    (P.vertex (a + (t : ZMod (m + 3))), P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3))))

lemma parity_arcEdgeList_split {m : ℕ} (P : ClosedPolygon m) (u : Plane)
    (a : ZMod (m + 3)) {k : ℕ} (hk : k ≤ m + 3) (q : Plane) :
    parity u (arcEdgeList P a k) q + parity u (arcEdgeList P (a + (k : ZMod (m + 3))) (m + 3 - k)) q =
      parity u P.pieces q := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  have hlen_range : ∀ (b : ZMod (m + 3)) (n : ℕ),
      parity u (arcEdgeList P b n) q =
        ((List.range n).map fun (t : ℕ) =>
          mark u (P.vertex (b + (t : ZMod (m + 3))), P.vertex (b + ((t + 1 : ℕ) : ZMod (m + 3)))) q).sum := by
    intro b n; simp [parity, arcEdgeList, List.map_map, Function.comp_def]
  rw [hlen_range a k, hlen_range (a + (k : ZMod (m + 3))) (m + 3 - k)]
  have hcat :
      ((List.range k).map fun (t : ℕ) =>
        mark u (P.vertex (a + (t : ZMod (m + 3))), P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q) ++
      ((List.range (m + 3 - k)).map fun (t : ℕ) =>
        mark u (P.vertex (a + (k : ZMod (m + 3)) + (t : ZMod (m + 3))),
                P.vertex (a + (k : ZMod (m + 3)) + ((t + 1 : ℕ) : ZMod (m + 3)))) q) =
      (List.range (m + 3)).map fun (t : ℕ) =>
        mark u (P.vertex (a + (t : ZMod (m + 3))), P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q := by
    have hrange : List.range (m + 3) = List.range k ++ (List.range (m + 3 - k)).map (k + ·) := by
      conv_lhs => rw [show m + 3 = k + (m + 3 - k) by omega, List.range_add]
    rw [hrange, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro (t : ℕ) _
    simp only [Function.comp_apply, Nat.cast_add, add_assoc]
  rw [← List.sum_append, hcat]
  let g : ZMod (m + 3) → ZMod 2 := fun i => mark u (P.vertex i, P.vertex (i + 1)) q
  have hrange_sum : ∀ f : ZMod (m + 3) → ZMod 2,
      ((List.range (m + 3)).map fun (t : ℕ) => f (t : ZMod (m + 3))).sum =
      ∑ i : ZMod (m + 3), f i := by
    intro f
    have hmap : ((List.range (m + 3)).map fun (t : ℕ) => f (t : ZMod (m + 3))) =
        (List.finRange (m + 3)).map fun i : Fin (m + 3) => f (i.1 : ZMod (m + 3)) := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast]
    rw [hmap, ← Fin.sum_univ_def]
    exact Fintype.sum_equiv (ZMod.finEquiv (m + 3)).toEquiv _ _ fun i => by
      congr 1
      have hcast : ((i.val : ℕ) : ZMod (m + 3)) = ZMod.finEquiv (m + 3) i := by
        rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 3) i)]
        rfl
      exact hcast
  have h1 : ((List.range (m + 3)).map fun (t : ℕ) =>
      mark u (P.vertex (a + (t : ZMod (m + 3))), P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q).sum =
      ∑ i : ZMod (m + 3), g (a + i) := by
    have heq : ((List.range (m + 3)).map fun (t : ℕ) =>
        mark u (P.vertex (a + (t : ZMod (m + 3))), P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q) =
        (List.range (m + 3)).map fun (t : ℕ) => g (a + (t : ZMod (m + 3))) := by
      apply List.map_congr_left; intro (t : ℕ) _
      simp only [g, Nat.cast_add, Nat.cast_one, add_assoc]
    rw [heq]
    exact hrange_sum (fun i => g (a + i))
  have h2 : parity u P.pieces q = ∑ i : ZMod (m + 3), g i := by
    unfold parity ClosedPolygon.pieces
    rw [List.map_map]
    exact hrange_sum g
  rw [h1, h2]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl

/-- Single-edge parity subdivision: if `c ∈ openSegment ℝ a b` and `hgt u a ≠ hgt u b`,
then `mark u (a, c) q + mark u (c, b) q = mark u (a, b) q`. -/
lemma mark_split_eq {u a b c : Plane} (hab : hgt u a ≠ hgt u b) (hc : c ∈ openSegment ℝ a b)
    (q : Plane) :
    mark u (a, c) q + mark u (c, b) q = mark u (a, b) q := by
  have h := Schoenflies.crossings_splitAt (u := u) (P := (a, b)) hab c q
  unfold Schoenflies.splitAt at h
  have hmem : c ∈ Piece.interior (a, b) := hc
  rw [if_pos hmem] at h
  simp only [Schoenflies.crossings_cons, Schoenflies.crossings_nil, add_zero] at h
  have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) h
  push_cast at hcast
  simpa only [Schoenflies.mark] using hcast

lemma zmod_cast_sub_one_add_one {n k : ℕ} (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ZMod n) + 1 = (k : ZMod n) := by
  conv_rhs => rw [show k = (k - 1) + 1 by omega]
  push_cast; rfl

lemma notMem_openSegment_right {x y : Plane} (hxy : x ≠ y) : y ∉ openSegment ℝ x y := by
  rintro ⟨r1, r2, hr1, _, hr12, hreq⟩
  have h0 : r1 • (x - y) = 0 := by
    have h1 : (r1 + r2) • y = y := by rw [hr12, one_smul]
    calc r1 • (x - y) = (r1 • x + r2 • y) - (r1 + r2) • y := by module
      _ = y - y := by rw [hreq, h1]
      _ = 0 := sub_self y
  rcases smul_eq_zero.mp h0 with hr | hsub
  · linarith
  · exact hxy (sub_eq_zero.mp hsub)

set_option maxHeartbeats 600000 in
/-- Building a valid subpolygon `J` from an internal diagonal `(a, a + k)` of `P`,
merging collinear endpoints at `a` and/or `a + k`. -/
lemma buildSubClosedPolygon {m : ℕ} (P : ClosedPolygon m)
    (v : ZMod (m + 3) → GaussianInt) (hv : ∀ i, P.vertex i = gaussianIntToPlane (v i))
    (a : ZMod (m + 3)) {k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m + 1)
    (hopen : openSegment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) ⊆ Schoenflies.inside P.carrier)
    (hmeet : segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) ∩ P.carrier ⊆
      {P.vertex a, P.vertex (a + (k : ZMod (m + 3)))}) :
    let len := subPolyLen v a k
    3 ≤ len ∧ len ≤ k + 1 ∧
    ∃ J : ClosedPolygon (len - 3),
      (∀ i, J.vertex i = gaussianIntToPlane (subPolyVerts v a k i)) ∧
      J.carrier = (⋃ t ∈ Finset.range k, P.edge (a + (t : ZMod (m + 3)))) ∪
        segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) ∧
      (∀ u : Plane, (∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) →
        hgt u (P.vertex a) ≠ hgt u (P.vertex (a + (k : ZMod (m + 3)))) →
        ∀ q : Plane,
          parity u J.pieces q =
            parity u (arcEdgeList P a k) q +
            mark u (P.vertex (a + (k : ZMod (m + 3))), P.vertex a) q) := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  set ds := dropStartFlag v a k
  set de := dropEndFlag v a k
  set lo := subPolyLo v a k
  set hi := subPolyHi v a k
  set len := subPolyLen v a k
  have hlen_def : len = hi - lo + 1 := rfl
  have hlo_le : lo ≤ 1 := by dsimp only [lo, subPolyLo]; split_ifs <;> omega
  have hhi_le : hi ≤ k := by dsimp only [hi, subPolyHi]; split_ifs <;> omega
  have hhi_ge : k - 1 ≤ hi := by dsimp only [hi, subPolyHi]; split_ifs <;> omega
  -- Helper: injectivity of `t ↦ a + (t : ZMod (m + 3))` on `[0, m + 2]`
  have hidx_inj : ∀ t1 t2 : ℕ, t1 < m + 3 → t2 < m + 3 →
      a + (t1 : ZMod (m + 3)) = a + (t2 : ZMod (m + 3)) → t1 = t2 := by
    intro t1 t2 h1 h2 heq
    have hcast : (t1 : ZMod (m + 3)) = (t2 : ZMod (m + 3)) := add_left_cancel heq
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  have hds_iff : ds = true ↔
      Plane.det (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) (P.vertex (a + 1) - P.vertex a) = 0 := by
    simp only [ds, dropStartFlag, decide_eq_true_eq, hv, ← gaussianIntToPlane_sub, ← intCross_cast_real]
    exact_mod_cast Iff.rfl
  have hde_iff : de = true ↔
      Plane.det (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + (k : ZMod (m + 3))))
                (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) = 0 := by
    simp only [de, dropEndFlag, decide_eq_true_eq, hv, ← gaussianIntToPlane_sub, ← intCross_cast_real]
    exact_mod_cast Iff.rfl
  -- Step 1: `3 ≤ len ∧ len ≤ k + 1`
  have hlen_le : len ≤ k + 1 := by dsimp only [len, subPolyLen]; omega
  have hlen_ge : 3 ≤ len := by
    by_cases hk4 : 4 ≤ k
    · dsimp only [len, subPolyLen]; omega
    · have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl
      · -- `k = 2`: neither `ds` nor `de` can be true by `P.corner (a + 1)`
        have hcor := P.corner (a + 1)
        have ha0 : a + 1 - 1 = a := by ring
        have ha2 : a + 1 + 1 = a + ((2 : ℕ) : ZMod (m + 3)) := by push_cast; ring
        rw [ha0, ha2] at hcor
        have hds_f : ds = false := by
          rw [Bool.eq_false_iff]; intro h
          have hdet := hds_iff.mp h
          have hrel : Plane.det (P.vertex (a + ((2 : ℕ) : ZMod (m + 3))) - P.vertex a)
              (P.vertex (a + 1) - P.vertex a) =
              Plane.det (P.vertex a - P.vertex (a + 1))
                (P.vertex (a + ((2 : ℕ) : ZMod (m + 3))) - P.vertex (a + 1)) := by
            simp [Plane.det]; ring
          exact hcor (hrel.symm.trans hdet)
        have hde_f : de = false := by
          rw [Bool.eq_false_iff]; intro h
          have hdet := hde_iff.mp h
          have h1 : ((2 - 1 : ℕ) : ZMod (m + 3)) = 1 := by norm_num
          rw [h1] at hdet
          have hrel : Plane.det (P.vertex (a + 1) - P.vertex (a + ((2 : ℕ) : ZMod (m + 3))))
              (P.vertex a - P.vertex (a + ((2 : ℕ) : ZMod (m + 3)))) =
              Plane.det (P.vertex a - P.vertex (a + 1))
                (P.vertex (a + ((2 : ℕ) : ZMod (m + 3))) - P.vertex (a + 1)) := by
            simp [Plane.det]; ring
          exact hcor (hrel.symm.trans hdet)
        dsimp only [len, subPolyLen, lo, hi, subPolyLo, subPolyHi]
        rw [show dropStartFlag v a 2 = false from hds_f, show dropEndFlag v a 2 = false from hde_f]
        simp
      · -- `k = 3`: not both `ds` and `de` can be true
        have hnot_both : ¬ (ds = true ∧ de = true) := by
          rintro ⟨h1, h2⟩
          have hd1 := hds_iff.mp h1
          have hd2 := hde_iff.mp h2
          have hcor := P.corner (a + 1)
          have ha0 : a + 1 - 1 = a := by ring
          have ha2 : a + 1 + 1 = a + ((3 - 1 : ℕ) : ZMod (m + 3)) := by norm_num; ring
          rw [ha0, ha2] at hcor
          -- Since `v a ≠ v (a + 3)`, `hd1` says `v(a+1) - v a` is parallel to `v(a+3) - v a`,
          -- and `hd2` says `v(a+2) - v(a+3)` is parallel to `v a - v(a+3)` — hence `v a, v(a+1), v(a+2)` are collinear!
          have hne03 : P.vertex a ≠ P.vertex (a + ((3 : ℕ) : ZMod (m + 3))) := fun h => by
            have := hidx_inj 0 3 (by omega) (by omega) (by simpa using P.vertex_inj h); omega
          have hne_sub : P.vertex (a + ((3 : ℕ) : ZMod (m + 3))) - P.vertex a ≠ 0 :=
            sub_ne_zero.mpr hne03.symm
          -- Direct determinant algebra: if `det u w1 = 0` and `det u w2 = 0` with `u ≠ 0`, then `det w1 w2 = 0`!
          have hdet_zero : ∀ {u w1 w2 : Plane}, u ≠ 0 → Plane.det u w1 = 0 → Plane.det u w2 = 0 →
              Plane.det w1 w2 = 0 := by
            intro u w1 w2 hu h1 h2
            simp only [Plane.det] at h1 h2 ⊢
            by_cases hu0 : u 0 ≠ 0
            · apply mul_left_cancel₀ hu0; linear_combination w1 0 * h2 - w2 0 * h1
            · push Not at hu0
              have hu1 : u 1 ≠ 0 := fun h => hu (by ext i; fin_cases i <;> [exact hu0; exact h])
              apply mul_left_cancel₀ hu1; linear_combination w1 1 * h2 - w2 1 * h1
          have hd2' : Plane.det (P.vertex (a + ((3 : ℕ) : ZMod (m + 3))) - P.vertex a)
              (P.vertex (a + ((3 - 1 : ℕ) : ZMod (m + 3))) - P.vertex a) = 0 := by
            simp only [Plane.det, Plane.sub_apply] at hd2 ⊢; linarith
          have hcol12 := hdet_zero hne_sub hd1 hd2'
          have hrel : Plane.det (P.vertex a - P.vertex (a + 1))
              (P.vertex (a + ((3 - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + 1)) =
              -Plane.det (P.vertex (a + 1) - P.vertex a)
                (P.vertex (a + ((3 - 1 : ℕ) : ZMod (m + 3))) - P.vertex a) := by
            simp [Plane.det]; ring
          exact hcor (by rw [hrel, hcol12, neg_zero])
        dsimp only [len, subPolyLen, lo, hi, subPolyLo, subPolyHi]
        cases hds' : dropStartFlag v a 3 <;> cases hde' : dropEndFlag v a 3
        · simp
        · simp
        · simp
        · exfalso; exact hnot_both ⟨hds', hde'⟩
  -- Step 2: Geometric consequences of `ds = true` and `de = true`
  have hdiag_disj_edge : ∀ e : ZMod (m + 3),
      Disjoint (openSegment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3))))) (P.edge e) := by
    intro e
    rw [Set.disjoint_left]
    intro z hz hze
    exact (hopen hz).1 (ClosedPolygon.edge_subset_carrier hze)
  have hne_ak : P.vertex (a + (k : ZMod (m + 3))) ≠ P.vertex a := fun h => by
    have := hidx_inj k 0 (by omega) (by omega) (by simpa using P.vertex_inj h); omega
  have hne_a1 : P.vertex (a + 1) ≠ P.vertex a := fun h => by
    have := hidx_inj 1 0 (by omega) (by omega) (by simpa using P.vertex_inj h); omega
  have hne_km1_k : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) ≠ P.vertex (a + (k : ZMod (m + 3))) := fun h => by
    have := hidx_inj (k - 1) k (by omega) (by omega) (P.vertex_inj h); omega
  have hds_geom : ds = true →
      P.vertex a ∈ openSegment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex (a + 1)) ∧
      segment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex (a + 1)) =
        segment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex a) ∪ P.edge a ∧
      ∃ c : ℝ, 0 < c ∧ P.vertex (a + (k : ZMod (m + 3))) - P.vertex a = c • (P.vertex a - P.vertex (a + 1)) := by
    intro hds
    have hdisj : Disjoint (openSegment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex a)) (P.edge a) := by
      rw [openSegment_symm]; exact hdiag_disj_edge a
    exact collinear_mem_openSegment_of_disjoint (hds_iff.mp hds) hne_ak hne_a1 hdisj
  have hde_geom : de = true →
      P.vertex (a + (k : ZMod (m + 3))) ∈
        openSegment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex a) ∧
      segment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex a) =
        P.edge (a + ((k - 1 : ℕ) : ZMod (m + 3))) ∪
        segment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex a) ∧
      ∃ c : ℝ, 0 < c ∧ P.vertex a - P.vertex (a + (k : ZMod (m + 3))) =
        c • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by
    intro hde
    have hkm1_next : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
      rw [add_assoc, zmod_cast_sub_one_add_one (by omega)]
    have hedge_km1 : P.edge (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
        segment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex (a + (k : ZMod (m + 3)))) := by
      rw [ClosedPolygon.edge, hkm1_next]
    have hdisj : Disjoint (openSegment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))))
        (segment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))))) := by
      rw [segment_symm, ← hedge_km1]; exact hdiag_disj_edge _
    have hdet' : Plane.det (P.vertex a - P.vertex (a + (k : ZMod (m + 3))))
        (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + (k : ZMod (m + 3)))) = 0 := by
      rw [Plane.det_comm]; exact neg_eq_zero.mpr (hde_iff.mp hde)
    obtain ⟨hopen', hseg', c, hc, hvec⟩ :=
      collinear_mem_openSegment_of_disjoint hdet' hne_ak.symm hne_km1_k hdisj
    refine ⟨by rwa [openSegment_symm], ?_, c, hc, hvec⟩
    rw [segment_symm, hseg', segment_symm ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))),
      ← hedge_km1, segment_symm ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))), Set.union_comm]
  -- Step 3: Describe the closing segment `segment ℝ (P.vertex (a + hi)) (P.vertex (a + lo))`
  have hclosing_seg :
      segment ℝ (P.vertex (a + (hi : ZMod (m + 3)))) (P.vertex (a + (lo : ZMod (m + 3)))) =
        segment ℝ (P.vertex (a + (k : ZMod (m + 3)))) (P.vertex a) ∪
        (if ds = true then P.edge a else ∅) ∪
        (if de = true then P.edge (a + ((k - 1 : ℕ) : ZMod (m + 3))) else ∅) := by
    have hkm1_next : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
      rw [add_assoc, zmod_cast_sub_one_add_one (by omega)]
    cases hds' : ds <;> cases hde' : de
    · simp [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = false from hds',
        show dropEndFlag v a k = false from hde']
    · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = false from hds',
        show dropEndFlag v a k = true from hde', ↓reduceIte, Bool.false_eq_true, Nat.cast_zero,
        add_zero, Set.union_empty]
      rw [(hde_geom hde').2.1, Set.union_comm]
    · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = true from hds',
        show dropEndFlag v a k = false from hde', ↓reduceIte, Bool.false_eq_true, Nat.cast_one,
        Set.union_empty]
      exact (hds_geom hds').2.1
    · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = true from hds',
        show dropEndFlag v a k = true from hde', ↓reduceIte, Nat.cast_one]
      obtain ⟨hopen_s, hseg_s, cs, hcs, hvecs⟩ := hds_geom hds'
      obtain ⟨hopen_e, hseg_e, ce, hce, hvece⟩ := hde_geom hde'
      have hvec_km1_a : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a =
          (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by
        have h1 : P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
            ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
          rw [hvece, smul_smul, inv_mul_cancel₀ (ne_of_gt hce), one_smul]
        calc P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a
            = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
          _ = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by rw [h1]
          _ = (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by module
      have hdet_km1_a_1 : Plane.det (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a)
          (P.vertex (a + 1) - P.vertex a) = 0 := by
        rw [hvec_km1_a, Plane.det_smul_left, hds_iff.mp hds', mul_zero]
      have hne_km1_a : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) ≠ P.vertex a := fun h => by
        have := hidx_inj (k - 1) 0 (by omega) (by omega) (by simpa using P.vertex_inj h); omega
      have hdisj_km1_ea : Disjoint (openSegment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex a))
          (P.edge a) := by
        rw [Set.disjoint_left]
        intro z hz hzea
        have hz_seg : z ∈ segment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex a) :=
          openSegment_subset_segment ℝ _ _ hz
        rw [hseg_e] at hz_seg
        rcases hz_seg with hzekm1 | hzdiag
        · have hk_ne_a : a + ((k - 1 : ℕ) : ZMod (m + 3)) ≠ a := fun h => by
            have := hidx_inj (k - 1) 0 (by omega) (by omega) (by simpa using h); omega
          rcases P.edges_meet a (a + ((k - 1 : ℕ) : ZMod (m + 3))) hk_ne_a.symm ⟨hzea, hzekm1⟩ with rfl | hza1
          · exact notMem_openSegment_right hne_km1_a hz
          · have h3le : 3 ≤ len := hlen_ge
            have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds']; rfl
            have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde']; rfl
            have hk4 : 4 ≤ k := by omega
            have hnot := ClosedPolygon.vertex_notMem_edge (P := P) (i := a + 1) (j := a + ((k - 1 : ℕ) : ZMod (m + 3)))
              (fun h => by
                have hcast : a + ((k - 1 : ℕ) : ZMod (m + 3)) = a + ((0 : ℕ) : ZMod (m + 3)) := by
                  simpa using h
                have := hidx_inj (k - 1) 0 (by omega) (by omega) hcast; omega)
              (fun h => by
                have := hidx_inj (k - 1) 1 (by omega) (by omega) (by simpa using h); omega)
            exact hnot (hza1 ▸ hzekm1)
        · have hz_car : z ∈ P.carrier := ClosedPolygon.edge_subset_carrier hzea
          rw [segment_symm] at hzdiag
          rcases hmeet ⟨hzdiag, hz_car⟩ with hza | hzak
          · exact notMem_openSegment_right hne_km1_a (hza ▸ hz)
          · have hnot := ClosedPolygon.vertex_notMem_edge (P := P) (i := a + (k : ZMod (m + 3))) (j := a)
              (fun h => by
                have h1 : a + (k : ZMod (m + 3)) = a + (1 : ZMod (m + 3)) := by linear_combination -h
                have := hidx_inj k 1 (by omega) (by omega) (by simpa using h1); omega)
              (fun h => by
                have := hidx_inj k 0 (by omega) (by omega) (by simpa using h.symm); omega)
            exact hnot (hzak ▸ hzea)
      have hcol_full := (collinear_mem_openSegment_of_disjoint hdet_km1_a_1 hne_km1_a hne_a1 hdisj_km1_ea).2.1
      rw [hcol_full, hseg_e]
      ext x; simp only [Set.mem_union]; tauto
  -- Step 4: Construct `J : ClosedPolygon (len - 3)`
  have hlen_eq : len - 3 + 3 = len := by omega
  haveI : NeZero (len - 3 + 3) := ⟨Nat.succ_ne_zero _⟩
  haveI : Fact (1 < len - 3 + 3) := ⟨by omega⟩
  let Jv : ZMod (len - 3 + 3) → Plane := fun i => gaussianIntToPlane (subPolyVerts v a k i)
  have hJv_eq : ∀ i : ZMod (len - 3 + 3), Jv i = P.vertex (a + ((lo + i.val : ℕ) : ZMod (m + 3))) := by
    intro i; simp [Jv, subPolyVerts, hv, lo]
  have hJv_inj : Function.Injective Jv := by
    intro i j hij
    rw [hJv_eq i, hJv_eq j] at hij
    have hi_lt : lo + i.val < m + 3 := by have := i.val_lt; omega
    have hj_lt : lo + j.val < m + 3 := by have := j.val_lt; omega
    have hval := hidx_inj (lo + i.val) (lo + j.val) hi_lt hj_lt (P.vertex_inj hij)
    have hval' : i.val = j.val := by omega
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, hval']
  -- Edge description of `J`
  have hJedge_mid : ∀ i : ZMod (len - 3 + 3), i.val < len - 1 →
      segment ℝ (Jv i) (Jv (i + 1)) = P.edge (a + ((lo + i.val : ℕ) : ZMod (m + 3))) := by
    intro i hi_lt
    have hnext : (i + 1).val = i.val + 1 := by
      have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
        rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hJv_eq i, hJv_eq (i + 1), hnext, ClosedPolygon.edge]
    congr 2; push_cast; ring
  have hJedge_last : ∀ i : ZMod (len - 3 + 3), i.val = len - 1 →
      segment ℝ (Jv i) (Jv (i + 1)) =
        segment ℝ (P.vertex (a + (hi : ZMod (m + 3)))) (P.vertex (a + (lo : ZMod (m + 3)))) := by
    intro i hi_eq
    have hnext : (i + 1).val = 0 := by
      have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
        rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
      rw [h1, show i.val + 1 = len - 3 + 3 by omega, Nat.mod_self]
    rw [hJv_eq i, hJv_eq (i + 1), hnext]
    have hhi_eq : lo + i.val = hi := by omega
    rw [hhi_eq, add_zero]
  -- Helper for `edges_meet` between a middle edge `i` (`i.val < len - 1`) and the closing edge `j` (`j.val = len - 1`)
  have hmeet_mid_last : ∀ (i j : ZMod (len - 3 + 3)), i.val < len - 1 → j.val = len - 1 →
      segment ℝ (Jv i) (Jv (i + 1)) ∩ segment ℝ (Jv j) (Jv (j + 1)) ⊆ {Jv i, Jv (i + 1)} := by
    intro i j hi_lt hj_eq x ⟨hxi, hxj⟩
    rw [hJedge_mid i hi_lt] at hxi
    rw [hJedge_last j hj_eq, hclosing_seg] at hxj
    have hxi_car : x ∈ P.carrier := ClosedPolygon.edge_subset_carrier hxi
    have hnext_i : (i + 1).val = i.val + 1 := by
      have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
        rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hvi : Jv i = P.vertex (a + ((lo + i.val : ℕ) : ZMod (m + 3))) := hJv_eq i
    have hvi1 : Jv (i + 1) = P.vertex (a + ((lo + i.val : ℕ) : ZMod (m + 3)) + 1) := by
      rw [hJv_eq (i + 1), hnext_i]; congr 1; push_cast; ring
    rcases hxj with (hxdiag | hxds) | hxde
    · rw [segment_symm] at hxdiag
      rcases hmeet ⟨hxdiag, hxi_car⟩ with rfl | rfl
      · by_cases h0 : lo + i.val = 0
        · left; rw [hvi, h0, Nat.cast_zero, add_zero]
        · exfalso
          have hnot := ClosedPolygon.vertex_notMem_edge (P := P) (i := a) (j := a + ((lo + i.val : ℕ) : ZMod (m + 3)))
            (fun h => by
              have h1 : a + ((lo + i.val + 1 : ℕ) : ZMod (m + 3)) = a + ((0 : ℕ) : ZMod (m + 3)) := by
                push_cast at h ⊢; linear_combination h
              have := hidx_inj (lo + i.val + 1) 0 (by omega) (by omega) h1
              omega)
            (fun h => by
              have := hidx_inj (lo + i.val) 0 (by omega) (by omega) (by simpa using h)
              omega)
          exact hnot hxi
      · by_cases hk1 : lo + i.val + 1 = k
        · right; rw [hvi1]; congr 1; rw [← hk1]; push_cast; ring
        · exfalso
          have hnot := ClosedPolygon.vertex_notMem_edge (P := P) (i := a + (k : ZMod (m + 3)))
            (j := a + ((lo + i.val : ℕ) : ZMod (m + 3)))
            (fun h => by
              have h1 : a + ((lo + i.val + 1 : ℕ) : ZMod (m + 3)) = a + (k : ZMod (m + 3)) := by
                push_cast at h ⊢; linear_combination h
              have := hidx_inj (lo + i.val + 1) k (by omega) (by omega) h1
              omega)
            (fun h => by
              have := hidx_inj (lo + i.val) k (by omega) (by omega) h
              omega)
          exact hnot hxi
    · split_ifs at hxds with hds_t
      · have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds_t]; rfl
        have hne : a + ((lo + i.val : ℕ) : ZMod (m + 3)) ≠ a := fun h => by
          have := hidx_inj (lo + i.val) 0 (by omega) (by omega) (by simpa using h)
          omega
        rcases P.edges_meet (a + ((lo + i.val : ℕ) : ZMod (m + 3))) a hne ⟨hxi, hxds⟩ with h1 | h2
        · left; rw [hvi]; exact h1
        · right; rw [hvi1]; exact h2
      · exact absurd hxds (Set.notMem_empty x)
    · split_ifs at hxde with hde_t
      · have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde_t]; rfl
        have hne : a + ((lo + i.val : ℕ) : ZMod (m + 3)) ≠ a + ((k - 1 : ℕ) : ZMod (m + 3)) := fun h => by
          have := hidx_inj (lo + i.val) (k - 1) (by omega) (by omega) h
          omega
        rcases P.edges_meet (a + ((lo + i.val : ℕ) : ZMod (m + 3))) (a + ((k - 1 : ℕ) : ZMod (m + 3))) hne ⟨hxi, hxde⟩ with h1 | h2
        · left; rw [hvi]; exact h1
        · right; rw [hvi1]; exact h2
      · exact absurd hxde (Set.notMem_empty x)
  have hmeet_last_mid : ∀ (i j : ZMod (len - 3 + 3)), i.val = len - 1 → j.val < len - 1 →
      segment ℝ (Jv i) (Jv (i + 1)) ∩ segment ℝ (Jv j) (Jv (j + 1)) ⊆ {Jv i, Jv (i + 1)} := by
    intro i j hi_eq hj_lt x ⟨hxi, hxj⟩
    have hx_sub := hmeet_mid_last j i hj_lt hi_eq ⟨hxj, hxi⟩
    have hvi : Jv i = P.vertex (a + (hi : ZMod (m + 3))) := by
      rw [hJv_eq i]; congr 1; rw [show lo + i.val = hi by omega]
    have hvi1 : Jv (i + 1) = P.vertex (a + (lo : ZMod (m + 3))) := by
      have hnext : (i + 1).val = 0 := by
        have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
          rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
        rw [h1, show i.val + 1 = len - 3 + 3 by omega, Nat.mod_self]
      rw [hJv_eq (i + 1), hnext, add_zero]
    have hvert_on_closing : ∀ t : ℕ, lo ≤ t → t ≤ hi →
        P.vertex (a + (t : ZMod (m + 3))) ∈ segment ℝ (Jv i) (Jv (i + 1)) →
        t = hi ∨ t = lo := by
      intro t htl hth hmem
      rw [hJedge_last i hi_eq, hclosing_seg] at hmem
      rcases hmem with (hdiag | hds_m) | hde_m
      · rw [segment_symm] at hdiag
        rcases hmeet ⟨hdiag, ClosedPolygon.vertex_mem_carrier⟩ with h1 | h2
        · have ht0 := hidx_inj t 0 (by omega) (by omega) (by simpa using P.vertex_inj h1)
          right; omega
        · have htk := hidx_inj t k (by omega) (by omega) (P.vertex_inj h2)
          left; omega
      · split_ifs at hds_m with hds_t
        · have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds_t]; rfl
          by_cases ht1 : t = 1
          · right; omega
          · exfalso
            exact ClosedPolygon.vertex_notMem_edge (P := P) (i := a + (t : ZMod (m + 3))) (j := a)
              (fun h => by
                have h1 : a + (t : ZMod (m + 3)) = a + ((1 : ℕ) : ZMod (m + 3)) := by push_cast; linear_combination -h
                have := hidx_inj t 1 (by omega) (by omega) h1; omega)
              (fun h => by
                have := hidx_inj t 0 (by omega) (by omega) (by simpa using h.symm); omega) hds_m
        · exact absurd hds_m (Set.notMem_empty _)
      · split_ifs at hde_m with hde_t
        · have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde_t]; rfl
          by_cases htkm1 : t = k - 1
          · left; omega
          · exfalso
            exact ClosedPolygon.vertex_notMem_edge (P := P) (i := a + (t : ZMod (m + 3)))
              (j := a + ((k - 1 : ℕ) : ZMod (m + 3)))
              (fun h => by
                have h1 : a + (t : ZMod (m + 3)) = a + (k : ZMod (m + 3)) := by
                  have hkm := zmod_cast_sub_one_add_one (n := m + 3) (k := k) (by omega)
                  linear_combination -h + hkm
                have := hidx_inj t k (by omega) (by omega) h1; omega)
              (fun h => by
                have := hidx_inj t (k - 1) (by omega) (by omega) h.symm; omega) hde_m
        · exact absurd hde_m (Set.notMem_empty _)
    have hnext_j : (j + 1).val = j.val + 1 := by
      have h1 : (j + 1).val = (j.val + 1) % (len - 3 + 3) := by
        rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rcases hx_sub with rfl | rfl
    · rw [hJv_eq j] at hxi ⊢
      rcases hvert_on_closing (lo + j.val) (by omega) (by omega) hxi with h1 | h2
      · left; rw [h1, hvi]
      · right; rw [h2, hvi1]; rfl
    · rw [hJv_eq (j + 1), hnext_j] at hxi ⊢
      rcases hvert_on_closing (lo + (j.val + 1)) (by omega) (by omega) hxi with h1 | h2
      · left; rw [h1, hvi]
      · right; rw [h2, hvi1]; rfl
  -- Corner condition for `J`
  have hJcorner : ∀ i : ZMod (len - 3 + 3),
      Plane.det (Jv (i - 1) - Jv i) (Jv (i + 1) - Jv i) ≠ 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have him1 : (i - 1).val = len - 1 := by
        have hi_z : i = 0 := by rw [← ZMod.natCast_zmod_val i, hi0]; simp
        rw [hi_z, zero_sub]
        have h1 : (-1 : ZMod (len - 3 + 3)) = ((len - 1 : ℕ) : ZMod (len - 3 + 3)) := by
          have h0 : ((len - 3 + 3 : ℕ) : ZMod (len - 3 + 3)) = 0 := ZMod.natCast_self _
          have h2 : ((len - 1 : ℕ) : ZMod (len - 3 + 3)) + 1 = ((len - 3 + 3 : ℕ) : ZMod (len - 3 + 3)) := by
            rw [show len - 1 = (len - 3 + 3) - 1 by omega]
            exact zmod_cast_sub_one_add_one (by omega)
          have h3 : ((len - 1 : ℕ) : ZMod (len - 3 + 3)) + 1 = 0 := h2.trans h0
          linear_combination -h3
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      have hip1 : (i + 1).val = 1 := by
        have hi_z : i = 0 := by rw [← ZMod.natCast_zmod_val i, hi0]; simp
        rw [hi_z, zero_add, ZMod.val_one (len - 3 + 3)]
      rw [hJv_eq (i - 1), hJv_eq i, hJv_eq (i + 1), him1, hi0, hip1, add_zero]
      have hhi_eq : lo + (len - 1) = hi := by dsimp only [len, subPolyLen]; omega
      rw [hhi_eq]
      cases hds' : ds
      · -- `ds = false`, `lo = 0`
        have hlo0 : lo = 0 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = false from hds']; rfl
        have hnd : Plane.det (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a)
            (P.vertex (a + 1) - P.vertex a) ≠ 0 := by
          intro h; have := hds_iff.mpr h; rw [hds'] at this; contradiction
        rw [hlo0, Nat.cast_zero, add_zero, zero_add, Nat.cast_one]
        cases hde' : de
        · have hhik : hi = k := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = false from hde']; rfl
          rw [hhik]; exact hnd
        · have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde']; rfl
          rw [hhi1]
          obtain ⟨_, _, ce, hce, hvece⟩ := hde_geom hde'
          have hvec : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a =
              (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by
            have h1 : P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
                ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
              rw [hvece, smul_smul, inv_mul_cancel₀ (ne_of_gt hce), one_smul]
            calc P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a
                = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                    (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
              _ = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                    ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by rw [h1]
              _ = (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by module
          rw [hvec, Plane.det_smul_left]
          exact mul_ne_zero (ne_of_gt (by positivity)) hnd
      · -- `ds = true`, `lo = 1`: `v(a + hi) - v(a + 1)` is a positive multiple of `v a - v(a + 1)`
        have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds']; rfl
        rw [hlo1, Nat.cast_one]
        obtain ⟨_, _, cs, hcs, hvecs⟩ := hds_geom hds'
        have hcor := P.corner (a + 1)
        have ha0 : a + 1 - 1 = a := by ring
        have ha2 : a + 1 + 1 = a + ((1 + 1 : ℕ) : ZMod (m + 3)) := by push_cast; ring
        rw [ha0, ha2] at hcor
        cases hde' : de
        · have hhik : hi = k := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = false from hde']; rfl
          rw [hhik]
          have hvec : P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + 1) =
              (1 + cs) • (P.vertex a - P.vertex (a + 1)) := by
            calc P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + 1)
                = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) + (P.vertex a - P.vertex (a + 1)) := by abel
              _ = cs • (P.vertex a - P.vertex (a + 1)) + (P.vertex a - P.vertex (a + 1)) := by rw [hvecs]
              _ = (1 + cs) • (P.vertex a - P.vertex (a + 1)) := by module
          rw [hvec, Plane.det_smul_left]
          exact mul_ne_zero (ne_of_gt (by linarith)) hcor
        · have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde']; rfl
          rw [hhi1]
          obtain ⟨_, _, ce, hce, hvece⟩ := hde_geom hde'
          have hvec : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + 1) =
              (1 + (1 + ce⁻¹) * cs) • (P.vertex a - P.vertex (a + 1)) := by
            have h1 : P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
                ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
              rw [hvece, smul_smul, inv_mul_cancel₀ (ne_of_gt hce), one_smul]
            have h2 : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a =
                (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by
              calc P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a
                  = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
                _ = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                      ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by rw [h1]
                _ = (1 + ce⁻¹) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by module
            calc P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + 1)
                = (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a) + (P.vertex a - P.vertex (a + 1)) := by abel
              _ = (1 + ce⁻¹) • (cs • (P.vertex a - P.vertex (a + 1))) + (P.vertex a - P.vertex (a + 1)) := by rw [h2, hvecs]
              _ = (1 + (1 + ce⁻¹) * cs) • (P.vertex a - P.vertex (a + 1)) := by module
          rw [hvec, Plane.det_smul_left]
          exact mul_ne_zero (ne_of_gt (by positivity)) hcor
    · by_cases hilast : i.val = len - 1
      · -- `i = len - 1`: `Jv (i - 1) = v(a + hi - 1)`, `Jv i = v(a + hi)`, `Jv (i + 1) = v(a + lo)`
        have him1 : (i - 1).val = len - 2 := by
          have h1 : i = ((len - 1 : ℕ) : ZMod (len - 3 + 3)) := by
            rw [← hilast, ZMod.natCast_zmod_val]
          have h2 : i - 1 = ((len - 2 : ℕ) : ZMod (len - 3 + 3)) := by
            rw [h1]
            have : ((len - 2 : ℕ) : ZMod (len - 3 + 3)) + 1 = ((len - 1 : ℕ) : ZMod (len - 3 + 3)) := by
              rw [show len - 2 = (len - 1) - 1 by omega]
              exact zmod_cast_sub_one_add_one (by omega)
            linear_combination -this
          rw [h2, ZMod.val_natCast_of_lt (by omega)]
        have hip1 : (i + 1).val = 0 := by
          have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
            rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
          rw [h1, show i.val + 1 = len - 3 + 3 by omega, Nat.mod_self]
        rw [hJv_eq (i - 1), hJv_eq i, hJv_eq (i + 1), him1, hilast, hip1, add_zero]
        have hhi_eq : lo + (len - 1) = hi := by dsimp only [len, subPolyLen]; omega
        have hhi_m1 : lo + (len - 2) = hi - 1 := by dsimp only [len, subPolyLen]; omega
        rw [hhi_eq, hhi_m1]
        cases hde' : de
        · -- `de = false`, `hi = k`
          have hhik : hi = k := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = false from hde']; rfl
          have hnd : Plane.det (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex (a + (k : ZMod (m + 3))))
              (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) ≠ 0 := by
            intro h; have := hde_iff.mpr h; rw [hde'] at this; contradiction
          rw [hhik]
          cases hds' : ds
          · have hlo0 : lo = 0 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = false from hds']; rfl
            rw [hlo0, Nat.cast_zero, add_zero]; exact hnd
          · have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds']; rfl
            rw [hlo1, Nat.cast_one]
            obtain ⟨_, _, cs, hcs, hvecs⟩ := hds_geom hds'
            have hvec : P.vertex (a + 1) - P.vertex (a + (k : ZMod (m + 3))) =
                (1 + cs⁻¹) • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
              have h1 : P.vertex a - P.vertex (a + 1) =
                  cs⁻¹ • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by
                rw [hvecs, smul_smul, inv_mul_cancel₀ (ne_of_gt hcs), one_smul]
              calc P.vertex (a + 1) - P.vertex (a + (k : ZMod (m + 3)))
                  = (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) - (P.vertex a - P.vertex (a + 1)) := by abel
                _ = (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) -
                      cs⁻¹ • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by rw [h1]
                _ = (1 + cs⁻¹) • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by module
            rw [hvec, Plane.det_smul_right]
            exact mul_ne_zero (ne_of_gt (by positivity)) hnd
        · -- `de = true`, `hi = k - 1`: `v(a + lo) - v(a + k - 1)` is a positive multiple of `v(a + k) - v(a + k - 1)`
          have hhi1 : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde']; rfl
          rw [hhi1]
          obtain ⟨_, _, ce, hce, hvece⟩ := hde_geom hde'
          have hcor := P.corner (a + ((k - 1 : ℕ) : ZMod (m + 3)))
          have hm1 : a + ((k - 1 : ℕ) : ZMod (m + 3)) - 1 = a + ((k - 1 - 1 : ℕ) : ZMod (m + 3)) := by
            have := zmod_cast_sub_one_add_one (n := m + 3) (k := k - 1) (by omega)
            linear_combination -this
          have hp1 : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
            rw [add_assoc, zmod_cast_sub_one_add_one (by omega)]
          rw [hm1, hp1] at hcor
          cases hds' : ds
          · have hlo0 : lo = 0 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = false from hds']; rfl
            rw [hlo0, Nat.cast_zero, add_zero]
            have hvec : P.vertex a - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
                (1 + ce) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by
              calc P.vertex a - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))
                  = (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) +
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
                _ = ce • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) +
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by rw [hvece]
                _ = (1 + ce) • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by module
            rw [hvec, Plane.det_smul_right]
            exact mul_ne_zero (ne_of_gt (by linarith)) hcor
          · have hlo1 : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds']; rfl
            rw [hlo1, Nat.cast_one]
            obtain ⟨_, _, cs, hcs, hvecs⟩ := hds_geom hds'
            have hvec : P.vertex (a + 1) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
                (1 + (1 + cs⁻¹) * ce) •
                  (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by
              have h1 : P.vertex a - P.vertex (a + 1) =
                  cs⁻¹ • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by
                rw [hvecs, smul_smul, inv_mul_cancel₀ (ne_of_gt hcs), one_smul]
              have h2 : P.vertex (a + 1) - P.vertex (a + (k : ZMod (m + 3))) =
                  (1 + cs⁻¹) • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
                calc P.vertex (a + 1) - P.vertex (a + (k : ZMod (m + 3)))
                    = (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) - (P.vertex a - P.vertex (a + 1)) := by abel
                  _ = (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) -
                        cs⁻¹ • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) := by rw [h1]
                  _ = (1 + cs⁻¹) • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by module
              calc P.vertex (a + 1) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))
                  = (P.vertex (a + 1) - P.vertex (a + (k : ZMod (m + 3)))) +
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
                _ = (1 + cs⁻¹) • (ce • (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))))) +
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by rw [h2, hvece]
                _ = (1 + (1 + cs⁻¹) * ce) •
                      (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by module
            rw [hvec, Plane.det_smul_right]
            exact mul_ne_zero (ne_of_gt (by positivity)) hcor
      · -- Interior vertex `0 < i.val < len - 1`: directly from `P.corner`!
        have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hi_lt : i.val < len - 1 := by have := i.val_lt; omega
        have him1 : (i - 1).val = i.val - 1 := by
          have h1 : i = ((i.val : ℕ) : ZMod (len - 3 + 3)) := (ZMod.natCast_zmod_val i).symm
          have h2 : i - 1 = ((i.val - 1 : ℕ) : ZMod (len - 3 + 3)) := by
            have := zmod_cast_sub_one_add_one (n := len - 3 + 3) (k := i.val) (by omega)
            rw [ZMod.natCast_zmod_val] at this
            linear_combination -this
          rw [h2, ZMod.val_natCast_of_lt (by omega)]
        have hip1 : (i + 1).val = i.val + 1 := by
          have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
            rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [hJv_eq (i - 1), hJv_eq i, hJv_eq (i + 1), him1, hip1]
        have hm1 : a + ((lo + (i.val - 1) : ℕ) : ZMod (m + 3)) = a + ((lo + i.val : ℕ) : ZMod (m + 3)) - 1 := by
          have h := zmod_cast_sub_one_add_one (n := m + 3) (k := lo + i.val) (by omega)
          rw [show lo + i.val - 1 = lo + (i.val - 1) by omega] at h
          linear_combination h
        have hp1 : a + ((lo + (i.val + 1) : ℕ) : ZMod (m + 3)) = a + ((lo + i.val : ℕ) : ZMod (m + 3)) + 1 := by
          push_cast; ring
        rw [hm1, hp1]
        exact P.corner _
  let J : ClosedPolygon (len - 3) :=
    { vertex := Jv
      vertex_inj := hJv_inj
      edges_meet := fun i j hij => by
        have hi_le : i.val ≤ len - 1 := by have := i.val_lt; omega
        have hj_le : j.val ≤ len - 1 := by have := j.val_lt; omega
        by_cases hi_last : i.val = len - 1
        · have hj_lt : j.val < len - 1 := by
            refine lt_of_le_of_ne hj_le fun h => hij ?_
            rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, hi_last, h]
          exact hmeet_last_mid i j hi_last hj_lt
        · have hi_lt : i.val < len - 1 := lt_of_le_of_ne hi_le hi_last
          by_cases hj_last : j.val = len - 1
          · exact hmeet_mid_last i j hi_lt hj_last
          · have hj_lt : j.val < len - 1 := lt_of_le_of_ne hj_le hj_last
            rw [hJedge_mid i hi_lt, hJedge_mid j hj_lt]
            have hne : a + ((lo + i.val : ℕ) : ZMod (m + 3)) ≠ a + ((lo + j.val : ℕ) : ZMod (m + 3)) := fun h => by
              have hv := hidx_inj (lo + i.val) (lo + j.val) (by omega) (by omega) h
              apply hij
              rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, show i.val = j.val by omega]
            intro x hx
            have hnext_i : (i + 1).val = i.val + 1 := by
              have h1 : (i + 1).val = (i.val + 1) % (len - 3 + 3) := by
                rw [ZMod.val_add, ZMod.val_one (len - 3 + 3)]
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rcases P.edges_meet _ _ hne hx with h1 | h2
            · left; rw [hJv_eq i]; exact h1
            · right; rw [hJv_eq (i + 1), hnext_i]; convert h2 using 2; push_cast; ring
      corner := hJcorner }
  -- Step 5: Carrier and parity of `J`
  refine ⟨hlen_ge, hlen_le, J, fun _ => rfl, ?_, ?_⟩
  · -- Carrier of `J`
    ext x
    simp only [ClosedPolygon.carrier, Set.mem_iUnion, Set.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨i, hi_edge⟩
      by_cases hi_last : i.val = len - 1
      · have he : J.edge i = segment ℝ (Jv i) (Jv (i + 1)) := rfl
        rw [he, hJedge_last i hi_last, hclosing_seg] at hi_edge
        rcases hi_edge with (hdiag | hds_m) | hde_m
        · right; rwa [segment_symm]
        · split_ifs at hds_m with hds_t
          · left; exact ⟨0, by omega, by simpa using hds_m⟩
          · exact absurd hds_m (Set.notMem_empty x)
        · split_ifs at hde_m with hde_t
          · left; exact ⟨k - 1, by omega, hde_m⟩
          · exact absurd hde_m (Set.notMem_empty x)
      · have hi_lt : i.val < len - 1 := by have := i.val_lt; omega
        have he : J.edge i = segment ℝ (Jv i) (Jv (i + 1)) := rfl
        rw [he, hJedge_mid i hi_lt] at hi_edge
        left; exact ⟨lo + i.val, by omega, hi_edge⟩
    · rintro (⟨t, htk, hxt⟩ | hxdiag)
      · by_cases htl : t < lo
        · have hds_t : ds = true := by
            by_contra h; have hlo0 : lo = 0 := by
              dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = false from Bool.eq_false_iff.mpr h]; rfl
            omega
          have ht0 : t = 0 := by omega
          subst ht0
          refine ⟨((len - 1 : ℕ) : ZMod (len - 3 + 3)), ?_⟩
          have he : J.edge ((len - 1 : ℕ) : ZMod (len - 3 + 3)) =
              segment ℝ (Jv ((len - 1 : ℕ) : ZMod (len - 3 + 3)))
                (Jv (((len - 1 : ℕ) : ZMod (len - 3 + 3)) + 1)) := rfl
          rw [he, hJedge_last _ (ZMod.val_natCast_of_lt (by omega)), hclosing_seg]
          left; right; rw [if_pos hds_t]; simpa using hxt
        · by_cases hth : hi ≤ t
          · have hde_t : de = true := by
              by_contra h; have hhik : hi = k := by
                dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = false from Bool.eq_false_iff.mpr h]; rfl
              omega
            have htkm1 : t = k - 1 := by omega
            subst htkm1
            refine ⟨((len - 1 : ℕ) : ZMod (len - 3 + 3)), ?_⟩
            have he : J.edge ((len - 1 : ℕ) : ZMod (len - 3 + 3)) =
                segment ℝ (Jv ((len - 1 : ℕ) : ZMod (len - 3 + 3)))
                  (Jv (((len - 1 : ℕ) : ZMod (len - 3 + 3)) + 1)) := rfl
            rw [he, hJedge_last _ (ZMod.val_natCast_of_lt (by omega)), hclosing_seg]
            right; rw [if_pos hde_t]; exact hxt
          · refine ⟨((t - lo : ℕ) : ZMod (len - 3 + 3)), ?_⟩
            have hv_lt : (((t - lo : ℕ) : ZMod (len - 3 + 3))).val < len - 1 := by
              rw [ZMod.val_natCast_of_lt (by dsimp only [len, subPolyLen]; omega)]
              dsimp only [len, subPolyLen]; omega
            have he : J.edge ((t - lo : ℕ) : ZMod (len - 3 + 3)) =
                segment ℝ (Jv ((t - lo : ℕ) : ZMod (len - 3 + 3)))
                  (Jv (((t - lo : ℕ) : ZMod (len - 3 + 3)) + 1)) := rfl
            rw [he, hJedge_mid _ hv_lt, ZMod.val_natCast_of_lt (by dsimp only [len, subPolyLen]; omega),
              show lo + (t - lo) = t by omega]
            exact hxt
      · refine ⟨((len - 1 : ℕ) : ZMod (len - 3 + 3)), ?_⟩
        have he : J.edge ((len - 1 : ℕ) : ZMod (len - 3 + 3)) =
            segment ℝ (Jv ((len - 1 : ℕ) : ZMod (len - 3 + 3)))
              (Jv (((len - 1 : ℕ) : ZMod (len - 3 + 3)) + 1)) := rfl
        rw [he, hJedge_last _ (ZMod.val_natCast_of_lt (by omega)), hclosing_seg]
        left; left; rwa [segment_symm]
  · -- Parity of `J`
    intro u hlevP hlevD q
    -- Split `J.pieces` into its first `len - 1` middle pieces plus its closing piece `(v(a+hi), v(a+lo))`
    have hJpar : parity u J.pieces q =
        ((List.range (hi - lo)).map fun (t : ℕ) =>
          mark u (P.vertex (a + ((lo + t : ℕ) : ZMod (m + 3))),
                  P.vertex (a + ((lo + t + 1 : ℕ) : ZMod (m + 3)))) q).sum +
        mark u (P.vertex (a + (hi : ZMod (m + 3))), P.vertex (a + (lo : ZMod (m + 3)))) q := by
      unfold parity ClosedPolygon.pieces
      have hrange : List.range (len - 3 + 3) = List.range (hi - lo) ++ [hi - lo] := by
        rw [show len - 3 + 3 = (hi - lo) + 1 by omega, List.range_succ]
      rw [hrange, List.map_append, List.map_append, List.sum_append,
        List.map_singleton, List.map_singleton, List.sum_singleton]
      congr 1
      · congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro (t : ℕ) ht
        have ht_lt : t < hi - lo := List.mem_range.mp ht
        simp only [Function.comp_apply, J, hJv_eq]
        have hval_t : ((t : ℕ) : ZMod (len - 3 + 3)).val = t :=
          ZMod.val_natCast_of_lt (by omega)
        have hval_t1 : (((t : ℕ) : ZMod (len - 3 + 3)) + 1).val = t + 1 := by
          have h1 : (((t : ℕ) : ZMod (len - 3 + 3)) + 1).val = (t + 1) % (len - 3 + 3) := by
            rw [ZMod.val_add, hval_t, ZMod.val_one (len - 3 + 3)]
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [hval_t, hval_t1, show lo + (t + 1) = lo + t + 1 by omega]
      · simp only [J, hJv_eq]
        have hval_last : (((hi - lo : ℕ) : ZMod (len - 3 + 3))).val = hi - lo :=
          ZMod.val_natCast_of_lt (by omega)
        have hval_next : ((((hi - lo : ℕ) : ZMod (len - 3 + 3))) + 1).val = 0 := by
          have h1 : ((((hi - lo : ℕ) : ZMod (len - 3 + 3))) + 1).val = ((hi - lo) + 1) % (len - 3 + 3) := by
            rw [ZMod.val_add, hval_last, ZMod.val_one (len - 3 + 3)]
          rw [h1, show hi - lo + 1 = len - 3 + 3 by omega, Nat.mod_self]
        rw [hval_last, hval_next, show lo + (hi - lo) = hi by omega, add_zero]
    -- Similarly express `parity u (arcEdgeList P a k) q` by peeling off `t = 0` (if `ds`) and `t = k - 1` (if `de`)
    have harc_sum : parity u (arcEdgeList P a k) q =
        ((List.range (hi - lo)).map fun t =>
          mark u (P.vertex (a + ((lo + t : ℕ) : ZMod (m + 3))),
                  P.vertex (a + ((lo + t + 1 : ℕ) : ZMod (m + 3)))) q).sum +
        (if ds = true then mark u (P.vertex a, P.vertex (a + 1)) q else 0) +
        (if de = true then mark u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))),
                                   P.vertex (a + (k : ZMod (m + 3)))) q else 0) := by
      unfold parity arcEdgeList
      rw [List.map_map]
      -- Split `List.range k` at `hi` and then at `lo`
      have hsplit_hi : List.range k = List.range hi ++ (if de = true then [k - 1] else []) := by
        cases hde' : de
        · have : hi = k := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = false from hde']; rfl
          simp [this]
        · have : hi = k - 1 := by dsimp only [hi, subPolyHi]; rw [show dropEndFlag v a k = true from hde']; rfl
          simp only [↓reduceIte, this]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, List.range_succ]
      have hsplit_lo : List.range hi = (if ds = true then [0] else []) ++ (List.range (hi - lo)).map (lo + ·) := by
        cases hds' : ds
        · have : lo = 0 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = false from hds']; rfl
          simp [this]
        · have : lo = 1 := by dsimp only [lo, subPolyLo]; rw [show dropStartFlag v a k = true from hds']; rfl
          simp only [↓reduceIte, this]
          have hhi_pos : 1 ≤ hi := by dsimp only [len, subPolyLen] at hlen_ge; omega
          conv_lhs => rw [show hi = 1 + (hi - 1) by omega, List.range_add]
          simp [List.range_one]
      rw [hsplit_hi, List.map_append, List.sum_append, hsplit_lo, List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def]
      have hmid_eq : ((List.range (hi - lo)).map fun (t : ℕ) =>
            mark u (P.vertex (a + ((lo + t : ℕ) : ZMod (m + 3))),
                    P.vertex (a + ((lo + t + 1 : ℕ) : ZMod (m + 3)))) q) =
          (List.range (hi - lo)).map fun (t : ℕ) =>
            mark u (P.vertex (a + ((lo + t : ℕ) : ZMod (m + 3))),
                    P.vertex (a + ((lo + t + 1 : ℕ) : ZMod (m + 3)))) q := rfl
      have hds_term : ((if ds = true then [0] else []).map fun (t : ℕ) =>
          mark u (P.vertex (a + (t : ZMod (m + 3))),
                  P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q).sum =
          if ds = true then mark u (P.vertex a, P.vertex (a + 1)) q else 0 := by
        cases ds <;> simp
      have hde_term : ((if de = true then [k - 1] else []).map fun (t : ℕ) =>
          mark u (P.vertex (a + (t : ZMod (m + 3))),
                  P.vertex (a + ((t + 1 : ℕ) : ZMod (m + 3)))) q).sum =
          if de = true then mark u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))),
                                    P.vertex (a + (k : ZMod (m + 3)))) q else 0 := by
        cases de
        · simp
        · simp only [↓reduceIte, List.map_singleton, List.sum_singleton,
            show k - 1 + 1 = k by omega]
      rw [hds_term, hde_term]; ring
    -- Finally, compare the closing mark with the diagonal mark + dropped edge marks via `mark_split_eq`!
    rw [hJpar, harc_sum]
    have hlev_edge : ∀ i : ZMod (m + 3), hgt u (P.vertex i) ≠ hgt u (P.vertex (i + 1)) := fun i =>
      hlevP (P.vertex i, P.vertex (i + 1)) (P.mem_pieces i)
    -- Helper: if `c ∈ openSegment ℝ x y` and `hgt u x ≠ hgt u c`, then `hgt u x ≠ hgt u y`!
    have hgt_ne_of_open_left : ∀ {x y c : Plane}, c ∈ openSegment ℝ x y → hgt u x ≠ hgt u c → hgt u x ≠ hgt u y := by
      intro x y c ⟨r1, r2, hr1, hr2, hr12, hrc⟩ hne heq
      apply hne
      have hc_hgt : hgt u c = r1 * hgt u x + r2 * hgt u y := by
        rw [← hrc]; simp only [Schoenflies.hgt, Plane.det_add_right, Plane.det_smul_right]
      rw [hc_hgt, ← heq]; linear_combination -hgt u x * hr12
    have hclosing_mark :
        mark u (P.vertex (a + (hi : ZMod (m + 3))), P.vertex (a + (lo : ZMod (m + 3)))) q =
          (if ds = true then mark u (P.vertex a, P.vertex (a + 1)) q else 0) +
          (if de = true then mark u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))),
                                     P.vertex (a + (k : ZMod (m + 3)))) q else 0) +
          mark u (P.vertex (a + (k : ZMod (m + 3))), P.vertex a) q := by
      cases hds' : ds <;> cases hde' : de
      · simp [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = false from hds',
          show dropEndFlag v a k = false from hde']
      · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = false from hds',
          show dropEndFlag v a k = true from hde', ↓reduceIte, Bool.false_eq_true, Nat.cast_zero,
          add_zero, zero_add]
        have hopen_e := (hde_geom hde').1
        have hkm1_next : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
          rw [add_assoc, zmod_cast_sub_one_add_one (by omega)]
        have hlev_km1 : hgt u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) ≠
            hgt u (P.vertex (a + (k : ZMod (m + 3)))) := by
          have := hlev_edge (a + ((k - 1 : ℕ) : ZMod (m + 3))); rwa [hkm1_next] at this
        exact (mark_split_eq (hgt_ne_of_open_left hopen_e hlev_km1) hopen_e q).symm
      · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = true from hds',
          show dropEndFlag v a k = false from hde', ↓reduceIte, Bool.false_eq_true, Nat.cast_one,
          add_zero]
        have hopen_s := (hds_geom hds').1
        have hlev_ak : hgt u (P.vertex (a + (k : ZMod (m + 3)))) ≠ hgt u (P.vertex a) := hlevD.symm
        conv_rhs => rw [add_comm]
        exact (mark_split_eq (hgt_ne_of_open_left hopen_s hlev_ak) hopen_s q).symm
      · simp only [lo, hi, subPolyLo, subPolyHi, show dropStartFlag v a k = true from hds',
          show dropEndFlag v a k = true from hde', ↓reduceIte, Nat.cast_one]
        obtain ⟨hopen_s, _, cs, hcs, hvecs⟩ := hds_geom hds'
        obtain ⟨hopen_e, _, ce, hce, hvece⟩ := hde_geom hde'
        have hkm1_next : a + ((k - 1 : ℕ) : ZMod (m + 3)) + 1 = a + (k : ZMod (m + 3)) := by
          rw [add_assoc, zmod_cast_sub_one_add_one (by omega)]
        have hlev_km1 : hgt u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) ≠
            hgt u (P.vertex (a + (k : ZMod (m + 3)))) := by
          have := hlev_edge (a + ((k - 1 : ℕ) : ZMod (m + 3))); rwa [hkm1_next] at this
        have hlev_km1_a : hgt u (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) ≠ hgt u (P.vertex a) :=
          hgt_ne_of_open_left hopen_e hlev_km1
        -- `v a ∈ openSegment (v(a+k-1)) (v(a+1))`
        have hopen_a : P.vertex a ∈
            openSegment ℝ (P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) (P.vertex (a + 1)) := by
          have h1 : P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
              ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by
            rw [hvece, smul_smul, inv_mul_cancel₀ (ne_of_gt hce), one_smul]
          have h2 : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a =
              ((1 + ce⁻¹) * cs) • (P.vertex a - P.vertex (a + 1)) := by
            calc P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) - P.vertex a
                = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                    (P.vertex (a + (k : ZMod (m + 3))) - P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3)))) := by abel
              _ = (P.vertex (a + (k : ZMod (m + 3))) - P.vertex a) -
                    ce⁻¹ • (P.vertex a - P.vertex (a + (k : ZMod (m + 3)))) := by rw [h1]
              _ = (1 + ce⁻¹) • (cs • (P.vertex a - P.vertex (a + 1))) := by rw [← hvecs]; module
              _ = ((1 + ce⁻¹) * cs) • (P.vertex a - P.vertex (a + 1)) := by rw [smul_smul]
          let c := (1 + ce⁻¹) * cs
          have hc : 0 < c := by positivity
          refine ⟨1 / (1 + c), c / (1 + c), div_pos one_pos (by linarith), div_pos hc (by linarith),
            by field_simp [show 1 + c ≠ 0 by linarith], ?_⟩
          have h3 : P.vertex (a + ((k - 1 : ℕ) : ZMod (m + 3))) =
              P.vertex a + c • (P.vertex a - P.vertex (a + 1)) := by rw [← h2]; abel
          rw [h3]
          have h4 : (1 / (1 + c)) * (1 + c) = 1 := by field_simp [show 1 + c ≠ 0 by linarith]
          have h5 : (1 / (1 + c)) * (-c) + (c / (1 + c)) = 0 := by field_simp [show 1 + c ≠ 0 by linarith]; ring
          calc (1 / (1 + c)) • (P.vertex a + c • (P.vertex a - P.vertex (a + 1))) + (c / (1 + c)) • P.vertex (a + 1)
              = ((1 / (1 + c)) * (1 + c)) • P.vertex a + ((1 / (1 + c)) * (-c) + (c / (1 + c))) • P.vertex (a + 1) := by module
            _ = P.vertex a := by rw [h4, h5, one_smul, zero_smul, add_zero]
        have hlev_km1_1 := hgt_ne_of_open_left hopen_a hlev_km1_a
        rw [← mark_split_eq hlev_km1_1 hopen_a q, ← mark_split_eq hlev_km1_a hopen_e q]
        ring
    rw [hclosing_mark]; ring

/-- **Two-piece interior decomposition** for a diagonal split of `P` into `J₁` and `J₂`:
`inside J₁ ⊆ inside P`, `inside J₂ ⊆ inside P`, `Disjoint (inside J₁) (inside J₂)`,
and `inside P \ diag = inside J₁ ∪ inside J₂`. -/
lemma split_inside_decomp {m m1 m2 : ℕ} (P : ClosedPolygon m)
    (J1 : ClosedPolygon m1) (J2 : ClosedPolygon m2)
    (a : ZMod (m + 3)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2)
    (hopen : openSegment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) ⊆ Schoenflies.inside P.carrier)
    (hcar1 : J1.carrier = (⋃ t ∈ Finset.range k, P.edge (a + (t : ZMod (m + 3)))) ∪
        segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))))
    (hcar2 : J2.carrier = (⋃ t ∈ Finset.range (m + 3 - k),
        P.edge (a + (k : ZMod (m + 3)) + (t : ZMod (m + 3)))) ∪
        segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))))
    (hpar1 : ∀ u : Plane, (∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) →
        hgt u (P.vertex a) ≠ hgt u (P.vertex (a + (k : ZMod (m + 3)))) →
        ∀ q : Plane,
          parity u J1.pieces q =
            parity u (arcEdgeList P a k) q +
            mark u (P.vertex (a + (k : ZMod (m + 3))), P.vertex a) q)
    (hpar2 : ∀ u : Plane, (∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) →
        hgt u (P.vertex a) ≠ hgt u (P.vertex (a + (k : ZMod (m + 3)))) →
        ∀ q : Plane,
          parity u J2.pieces q =
            parity u (arcEdgeList P (a + (k : ZMod (m + 3))) (m + 3 - k)) q +
            mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q) :
    Schoenflies.inside J1.carrier ⊆ Schoenflies.inside P.carrier ∧
    Schoenflies.inside J2.carrier ⊆ Schoenflies.inside P.carrier ∧
    Disjoint (Schoenflies.inside J1.carrier) (Schoenflies.inside J2.carrier) ∧
    Schoenflies.inside P.carrier \ segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3)))) =
      Schoenflies.inside J1.carrier ∪ Schoenflies.inside J2.carrier := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  set S := segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m + 3))))
  have hS_disj_out : Disjoint S (Schoenflies.outside P.carrier) := by
    rw [Set.disjoint_left]
    intro z hzS hzout
    by_cases h1 : z = P.vertex a
    · exact hzout.1 (h1 ▸ ClosedPolygon.vertex_mem_carrier)
    · by_cases h2 : z = P.vertex (a + (k : ZMod (m + 3)))
      · exact hzout.1 (h2 ▸ ClosedPolygon.vertex_mem_carrier)
      · dsimp only [S] at hzS
        rw [segment_eq_image ℝ] at hzS
        obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hzS
        dsimp only at hteq
        have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => h1 (by simpa [← h] using hteq.symm))
        have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => h2 (by simpa [h] using hteq.symm))
        have hzin : z ∈ Schoenflies.inside P.carrier :=
          hopen ⟨1 - t, t, by linarith, ht0', by ring, hteq⟩
        exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hzin hzout
  have hsub_of_car : ∀ {m' : ℕ} (J : ClosedPolygon m'), J.carrier ⊆ P.carrier ∪ S →
      Schoenflies.inside J.carrier ⊆ Schoenflies.inside P.carrier := by
    intro m' J hJsub
    have hout_compl : Schoenflies.outside P.carrier ⊆ J.carrierᶜ := by
      intro z hz hzJ
      rcases hJsub hzJ with hzP | hzS
      · exact hz.1 hzP
      · exact Set.disjoint_left.1 hS_disj_out hzS hz
    obtain ⟨y, hy⟩ := P.isSeparating_carrier.isConnected_outside.nonempty
    have hcomp := P.isSeparating_carrier.isConnected_outside.isPreconnected.subset_connectedComponentIn
      hy hout_compl
    have hout_sub : Schoenflies.outside P.carrier ⊆ Schoenflies.outside J.carrier := by
      rcases J.connectedComponentIn_eq_inside_or_outside (hout_compl hy) with hin | hout
      · exfalso
        exact P.isSeparating_carrier.not_isBounded_outside
          (J.isSeparating_carrier.isBounded_inside.subset (hin ▸ hcomp))
      · exact hout ▸ hcomp
    intro z hzJ
    by_contra hz_not_in
    have hz_not_out : z ∉ Schoenflies.outside P.carrier := fun hout =>
      Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hzJ (hout_sub hout)
    have hz_car : z ∈ P.carrier := by
      by_contra hnc
      have hcov : z ∈ Schoenflies.inside P.carrier ∪ Schoenflies.outside P.carrier := by
        rw [Schoenflies.inside_union_outside]; exact hnc
      exact hcov.elim hz_not_in hz_not_out
    have hz_cl : z ∈ closure (Schoenflies.outside P.carrier) :=
      (P.isSeparating_carrier.frontier_outside ▸ hz_car).1
    obtain ⟨w, hwJ, hwout⟩ := _root_.mem_closure_iff.mp hz_cl _ J.isSeparating_carrier.isOpen_inside hzJ
    exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hwJ (hout_sub hwout)
  have hcar1_sub : J1.carrier ⊆ P.carrier ∪ S := by
    rw [hcar1]; refine Set.union_subset_union_left S ?_
    intro x hx; simp only [Set.mem_iUnion, Finset.mem_range] at hx
    obtain ⟨t, _, hxt⟩ := hx; exact ClosedPolygon.edge_subset_carrier hxt
  have hcar2_sub : J2.carrier ⊆ P.carrier ∪ S := by
    rw [hcar2]; refine Set.union_subset_union_left S ?_
    intro x hx; simp only [Set.mem_iUnion, Finset.mem_range] at hx
    obtain ⟨t, _, hxt⟩ := hx; exact ClosedPolygon.edge_subset_carrier hxt
  have hin1 : Schoenflies.inside J1.carrier ⊆ Schoenflies.inside P.carrier := hsub_of_car J1 hcar1_sub
  have hin2 : Schoenflies.inside J2.carrier ⊆ Schoenflies.inside P.carrier := hsub_of_car J2 hcar2_sub
  have hin1_diff : Schoenflies.inside J1.carrier ⊆ Schoenflies.inside P.carrier \ S := fun z hz =>
    ⟨hin1 hz, fun hzS => hz.1 (hcar1 ▸ Or.inr hzS)⟩
  have hin2_diff : Schoenflies.inside J2.carrier ⊆ Schoenflies.inside P.carrier \ S := fun z hz =>
    ⟨hin2 hz, fun hzS => hz.1 (hcar2 ▸ Or.inr hzS)⟩
  -- Pick a single admissible direction `u` for `P`, `J1`, `J2`, and the diagonal `(v a, v (a + k))`
  have hne_diag : P.vertex a ≠ P.vertex (a + (k : ZMod (m + 3))) := by
    intro h
    have h0 : (k : ZMod (m + 3)) = 0 := by linear_combination -(P.vertex_inj h)
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  obtain ⟨u, hu, hlevAll⟩ := Schoenflies.exists_direction_hgt_ne
    (P.pieces ++ J1.pieces ++ J2.pieces ++ [(P.vertex a, P.vertex (a + (k : ZMod (m + 3))))])
    (by
      intro Q hQ
      simp only [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with ((hQ | hQ) | hQ) | rfl
      · exact P.pieces_nondeg Q hQ
      · exact J1.pieces_nondeg Q hQ
      · exact J2.pieces_nondeg Q hQ
      · exact hne_diag)
  have hlevP : ∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2 := fun Q hQ =>
    hlevAll Q (by simp [hQ])
  have hlev1 : ∀ Q ∈ J1.pieces, hgt u Q.1 ≠ hgt u Q.2 := fun Q hQ =>
    hlevAll Q (by simp [hQ])
  have hlev2 : ∀ Q ∈ J2.pieces, hgt u Q.1 ≠ hgt u Q.2 := fun Q hQ =>
    hlevAll Q (by simp [hQ])
  have hlevD : hgt u (P.vertex a) ≠ hgt u (P.vertex (a + (k : ZMod (m + 3)))) :=
    hlevAll (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) (by simp)
  have hpar_sum : ∀ q : Plane, parity u J1.pieces q + parity u J2.pieces q = parity u P.pieces q := by
    intro q
    rw [hpar1 u hlevP hlevD q, hpar2 u hlevP hlevD q]
    have hswap : mark u (P.vertex (a + (k : ZMod (m + 3))), P.vertex a) q =
        mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q :=
      Schoenflies.mark_swap hlevD q
    have hadd := parity_arcEdgeList_split P u a (show k ≤ m + 3 by omega) q
    rw [hswap]
    have h2 := Schoenflies.add_self_zmod_two (mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q)
    rw [show parity u (arcEdgeList P a k) q + mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q +
        (parity u (arcEdgeList P (a + (k : ZMod (m + 3))) (m + 3 - k)) q +
          mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q) =
        (parity u (arcEdgeList P a k) q + parity u (arcEdgeList P (a + (k : ZMod (m + 3))) (m + 3 - k)) q) +
        (mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q +
          mark u (P.vertex a, P.vertex (a + (k : ZMod (m + 3)))) q) by ring, hadd, h2, add_zero]
  refine ⟨hin1, hin2, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    have hzp : z ∈ Schoenflies.inside P.carrier := hin1 hz1
    have hpP : parity u P.pieces z = 1 := P.parity_eq_one_of_mem_inside hu hlevP hzp
    have hp1 : parity u J1.pieces z = 1 := J1.parity_eq_one_of_mem_inside hu hlev1 hz1
    have hp2 : parity u J2.pieces z = 1 := J2.parity_eq_one_of_mem_inside hu hlev2 hz2
    have hsum := hpar_sum z
    rw [hp1, hp2, hpP] at hsum
    exact absurd hsum (by decide)
  · refine Set.Subset.antisymm ?_ (Set.union_subset hin1_diff hin2_diff)
    intro z ⟨hzP, hzS⟩
    have hz_not1 : z ∉ J1.carrier := fun h => (hcar1_sub h).elim hzP.1 hzS
    have hz_not2 : z ∉ J2.carrier := fun h => (hcar2_sub h).elim hzP.1 hzS
    have hpP : parity u P.pieces z = 1 := P.parity_eq_one_of_mem_inside hu hlevP hzP
    have hsum := hpar_sum z
    rw [hpP] at hsum
    by_cases hz1 : z ∈ Schoenflies.inside J1.carrier
    · exact Or.inl hz1
    · right
      have hz1_out : z ∈ Schoenflies.outside J1.carrier := by
        have hcov : z ∈ Schoenflies.inside J1.carrier ∪ Schoenflies.outside J1.carrier := by
          rw [Schoenflies.inside_union_outside]; exact hz_not1
        exact hcov.resolve_left hz1
      have hp1 : parity u J1.pieces z = 0 := J1.parity_eq_zero_of_mem_outside hu hlev1 hz1_out
      rw [hp1, zero_add] at hsum
      by_contra hz2
      have hz2_out : z ∈ Schoenflies.outside J2.carrier := by
        have hcov : z ∈ Schoenflies.inside J2.carrier ∪ Schoenflies.outside J2.carrier := by
          rw [Schoenflies.inside_union_outside]; exact hz_not2
        exact hcov.resolve_left hz2
      have hp2 : parity u J2.pieces z = 0 := J2.parity_eq_zero_of_mem_outside hu hlev2 hz2_out
      rw [hp2] at hsum
      exact absurd hsum (by decide)

/-! ## Section 5: Computable Triangulation (`triangulateVerts`) and Correctness -/

/-- Build a positively-oriented `IntTriangle` from three non-collinear `GaussianInt`s. -/
def mkIntTriangle (a b c : GaussianInt) (h : intCross (b - a) (c - a) ≠ 0) : IntTriangle :=
  if hpos : 0 < intCross (b - a) (c - a) then
    { v := ![a, b, c]
      posArea := by
        change 0 < ccross (b - a).toComplex (c - a).toComplex
        rw [← det_gaussianIntToPlane, ← intCross_cast_real]
        exact_mod_cast hpos }
  else
    { v := ![a, c, b]
      posArea := by
        change 0 < ccross (c - a).toComplex (b - a).toComplex
        rw [← det_gaussianIntToPlane, ← intCross_cast_real]
        have hneg : intCross (b - a) (c - a) < 0 := lt_of_le_of_ne (not_lt.mp hpos) h
        have hanti : intCross (c - a) (b - a) = -intCross (b - a) (c - a) := by
          simp [intCross]; ring
        rw [hanti]; exact_mod_cast (neg_pos.mpr hneg) }

/-- Computable triangulation of an integer-vertex `(m + 3)`-gon via recursive diagonal splitting. -/
def triangulateVerts : (m : ℕ) → (ZMod (m + 3) → GaussianInt) → List IntTriangle
  | 0, v =>
    if h : intCross (v 1 - v 0) (v 2 - v 0) ≠ 0 then
      [mkIntTriangle (v 0) (v 1) (v 2) h]
    else []
  | m + 1, v =>
    let res := findDiagonal m v
    let a := res.1
    let k := res.2
    let len1 := subPolyLen v a k
    let len2 := subPolyLen v (a + (k : ZMod (m + 4))) (m + 4 - k)
    if h : len1 - 3 < m + 1 ∧ len2 - 3 < m + 1 then
      have := h.1
      have := h.2
      triangulateVerts (len1 - 3) (subPolyVerts v a k) ++
      triangulateVerts (len2 - 3) (subPolyVerts v (a + (k : ZMod (m + 4))) (m + 4 - k))
    else []
termination_by m => m
decreasing_by all_goals omega

/-- Removing a single line segment from an open set in `Plane` leaves a dense subset. -/
lemma subset_closure_diff_segment {U : Set Plane} (hU : IsOpen U) (p q : Plane) :
    U ⊆ closure (U \ segment ℝ p q) := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.inter hV) x ⟨hx, hxV⟩
  -- Pick a unit-ish normal `n` perpendicular to `q - p` (or `(1, 0)` if `p = q`)
  let n : Plane :=
    if q = p then Plane.mk 1 0
    else Plane.mk (-(q 1 - p 1)) (q 0 - p 0)
  have hn_ne : n ≠ 0 := by
    by_cases hpq : q = p
    · simp only [n, hpq, ↓reduceIte]
      intro h; have := congrArg (fun z : Plane => z 0) h; norm_num at this
    · simp only [n, hpq, ↓reduceIte]
      intro h
      have h0 : -(q 1 - p 1) = 0 := by simpa using congrArg (fun z : Plane => z 0) h
      have h1 : q 0 - p 0 = 0 := by simpa using congrArg (fun z : Plane => z 1) h
      exact hpq (by
        ext i; fin_cases i
        · change q 0 = p 0; linarith
        · change q 1 = p 1; linarith)
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  -- For `y = x + (r / (2 * ‖n‖)) • n` and `y' = x - (r / (2 * ‖n‖)) • n`, at least one is off `segment ℝ p q`!
  let s : ℝ := r / (2 * ‖n‖)
  have hs : 0 < s := div_pos hr (by positivity)
  have hmem_ball : ∀ ε : ℝ, |ε| = s → x + ε • n ∈ ball x r := by
    intro ε hε
    rw [mem_ball, dist_eq_norm, show x + ε • n - x = ε • n by abel, norm_smul, Real.norm_eq_abs, hε]
    have : s * ‖n‖ = r / 2 := by dsimp only [s]; field_simp [ne_of_gt hn_pos]
    linarith
  by_cases h1 : x + s • n ∈ segment ℝ p q
  · refine ⟨x + (-s) • n, (hball (hmem_ball (-s) (by rw [abs_neg, abs_of_pos hs]))).2,
      (hball (hmem_ball (-s) (by rw [abs_neg, abs_of_pos hs]))).1, fun h2 => ?_⟩
    -- Both `x + s • n` and `x - s • n` lie on `segment ℝ p q`, so `(q - p)` is parallel to `n`!
    by_cases hpq : q = p
    · subst hpq
      rw [segment_same, Set.mem_singleton_iff] at h1 h2
      have hsub : (2 * s) • n = 0 := by
        have := h1.trans h2.symm; linear_combination (norm := module) this
      rcases smul_eq_zero.mp hsub with hs0 | hn0
      · linarith
      · exact hn_ne hn0
    · rw [segment_eq_image' ℝ] at h1 h2
      obtain ⟨t1, _, ht1⟩ := h1
      obtain ⟨t2, _, ht2⟩ := h2
      have hdiff : (2 * s) • n = (t1 - t2) • (q - p) := by
        have hsub := congrArg₂ (· - ·) ht1 ht2
        dsimp only at hsub
        linear_combination (norm := module) -hsub
      -- Take inner product with `n` (since `n ⊥ (q - p)`, RHS is `0` while LHS is `2 * s * ‖n‖² > 0`!)
      have hdot : ((2 * s) • n) 0 * n 0 + ((2 * s) • n) 1 * n 1 =
          ((t1 - t2) • (q - p)) 0 * n 0 + ((t1 - t2) • (q - p)) 1 * n 1 := by rw [hdiff]
      have hrhs : ((t1 - t2) • (q - p)) 0 * n 0 + ((t1 - t2) • (q - p)) 1 * n 1 = 0 := by
        simp only [n, hpq, ↓reduceIte, Plane.smul_apply, Plane.sub_apply, Plane.mk_zero, Plane.mk_one]
        ring
      have hlhs : ((2 * s) • n) 0 * n 0 + ((2 * s) • n) 1 * n 1 = 2 * s * (n 0 ^ 2 + n 1 ^ 2) := by
        simp only [Plane.smul_apply]; ring
      have hnsq : 0 < n 0 ^ 2 + n 1 ^ 2 := by
        have := EuclideanSpace.norm_eq n
        have hsum : ∑ i : Fin 2, ‖n i‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by
          simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        rw [hsum] at this
        by_contra hle; push Not at hle
        have h0 : n 0 ^ 2 + n 1 ^ 2 = 0 := le_antisymm hle (by positivity)
        rw [h0, Real.sqrt_zero] at this
        linarith
      linarith [mul_pos (by linarith : 0 < 2 * s) hnsq]
  · exact ⟨x + s • n, (hball (hmem_ball s (abs_of_pos hs))).2,
      (hball (hmem_ball s (abs_of_pos hs))).1, h1⟩

/-- **Main Triangulation Correctness Theorem**:
For any `ClosedPolygon m` with integer vertices `v : ZMod (m + 3) → GaussianInt`:
1. `1 ≤ (triangulateVerts m v).length ≤ m + 1`.
2. Every vertex of every triangle is a vertex of `v`.
3. Every triangle's open interior lies in `Schoenflies.inside P.carrier`.
4. `Schoenflies.inside P.carrier ⊆ closure (⋃ Δ ∈ triangulateVerts m v, Δ.planeOpenInterior)`. -/
theorem triangulateVerts_spec : ∀ (m : ℕ) (P : ClosedPolygon m)
    (v : ZMod (m + 3) → GaussianInt) (_hv : ∀ i, P.vertex i = gaussianIntToPlane (v i)),
    let T := triangulateVerts m v
    1 ≤ T.length ∧
    T.length ≤ m + 1 ∧
    (∀ Δ ∈ T, ∀ k : Fin 3, ∃ i : ZMod (m + 3), Δ.v k = v i) ∧
    (∀ Δ ∈ T, Δ.planeOpenInterior ⊆ Schoenflies.inside P.carrier) ∧
    Schoenflies.inside P.carrier ⊆ closure (⋃ Δ ∈ T, Δ.planeOpenInterior) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P v hv
    cases m with
    | zero =>
      -- Base case `m = 0` (a triangle)
      have hcor := P.corner 0
      have hne_det : Plane.det (P.vertex 1 - P.vertex 0) (P.vertex 2 - P.vertex 0) ≠ 0 := by
        have hm1 : (-1 : ZMod 3) = 2 := by decide
        have h1 : (0 - 1 : ZMod 3) = 2 := by decide
        have h2 : (0 + 1 : ZMod 3) = 1 := by decide
        rw [h1, h2] at hcor
        rw [Plane.det_comm] at hcor
        exact neg_ne_zero.mp hcor
      have hne_int : intCross (v 1 - v 0) (v 2 - v 0) ≠ 0 := by
        intro h0
        apply hne_det
        rw [hv 0, hv 1, hv 2, ← gaussianIntToPlane_sub, ← gaussianIntToPlane_sub, ← intCross_cast_real]
        exact_mod_cast h0
      have htri0 : triangulateVerts 0 v = [mkIntTriangle (v 0) (v 1) (v 2) hne_int] := by
        rw [triangulateVerts.eq_1, dif_pos hne_int]
      rw [htri0]
      set Δ := mkIntTriangle (v 0) (v 1) (v 2) hne_int
      have hverts : ∀ k : Fin 3, ∃ i : ZMod 3, Δ.v k = v i := by
        intro k
        dsimp only [Δ, mkIntTriangle]
        split_ifs
        · fin_cases k
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · fin_cases k
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
      have hopen_eq : Δ.planeOpenInterior = Schoenflies.inside P.carrier := by
        have htri := Δ.planeOpenInterior_eq_inside
        dsimp only at htri
        rw [htri]
        congr 1
        have hcar_tri : ∀ (x y z : Plane) (h : Plane.det (y - x) (z - x) ≠ 0),
            (Schoenflies.triangle h).carrier = segment ℝ x y ∪ segment ℝ y z ∪ segment ℝ z x := by
          intro x y z h
          ext p
          simp only [ClosedPolygon.carrier, Set.mem_iUnion, ClosedPolygon.edge, Set.mem_union]
          constructor
          · rintro ⟨i, hi⟩
            fin_cases i
            · exact Or.inl (Or.inl hi)
            · exact Or.inl (Or.inr hi)
            · exact Or.inr hi
          · rintro ((h1 | h2) | h3)
            · exact ⟨0, h1⟩
            · exact ⟨1, h2⟩
            · exact ⟨2, h3⟩
        have hcar_P : P.carrier = segment ℝ (P.vertex 0) (P.vertex 1) ∪
            segment ℝ (P.vertex 1) (P.vertex 2) ∪ segment ℝ (P.vertex 2) (P.vertex 0) := by
          ext p
          simp only [ClosedPolygon.carrier, Set.mem_iUnion, ClosedPolygon.edge, Set.mem_union]
          constructor
          · rintro ⟨i, hi⟩
            fin_cases i
            · exact Or.inl (Or.inl hi)
            · have h11 : (1 + 1 : ZMod 3) = 2 := by decide
              change p ∈ segment ℝ (P.vertex 1) (P.vertex (1 + 1)) at hi
              rw [h11] at hi; exact Or.inl (Or.inr hi)
            · have h21 : (2 + 1 : ZMod 3) = 0 := by decide
              change p ∈ segment ℝ (P.vertex 2) (P.vertex (2 + 1)) at hi
              rw [h21] at hi; exact Or.inr hi
          · rintro ((h1 | h2) | h3)
            · exact ⟨0, h1⟩
            · exact ⟨1, by simpa [show (1 + 1 : ZMod 3) = 2 by decide] using h2⟩
            · exact ⟨2, by simpa [show (2 + 1 : ZMod 3) = 0 by decide] using h3⟩
        rw [hcar_tri, hcar_P]
        dsimp only [Δ, mkIntTriangle]
        split_ifs
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hv]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hv]
          rw [segment_symm ℝ (P.vertex 0) (P.vertex 2), segment_symm ℝ (P.vertex 2) (P.vertex 1),
            segment_symm ℝ (P.vertex 1) (P.vertex 0)]
          ext p; simp only [Set.mem_union]; tauto
      refine ⟨le_rfl, le_rfl, fun Δ' hΔ' => ?_, fun Δ' hΔ' => ?_, ?_⟩
      · rw [List.mem_singleton.mp hΔ']; exact hverts
      · rw [List.mem_singleton.mp hΔ', hopen_eq]
      · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, hopen_eq]
        exact subset_closure
    | succ m' =>
      -- Recursive case `m = m' + 1` (`m' + 4` vertices)
      obtain ⟨hk2, hkm, hopen, hmeet⟩ := findDiagonal_spec P v hv
      set res := findDiagonal m' v
      set a := res.1
      set k := res.2
      set len1 := subPolyLen v a k
      set len2 := subPolyLen v (a + (k : ZMod (m' + 4))) (m' + 4 - k)
      obtain ⟨hlen1_ge, hlen1_le, J1, hJ1v, hJ1car, hJ1par⟩ :=
        buildSubClosedPolygon P v hv a hk2 hkm hopen hmeet
      -- Complementary arc from `a + k` of length `m' + 4 - k`
      have hwrap : a + (k : ZMod (m' + 4)) + ((m' + 4 - k : ℕ) : ZMod (m' + 4)) = a := by
        have hcast : ((k : ℕ) : ZMod (m' + 4)) + ((m' + 4 - k : ℕ) : ZMod (m' + 4)) = 0 := by
          rw [← Nat.cast_add, show k + (m' + 4 - k) = m' + 4 by omega]
          exact ZMod.natCast_self _
        rw [add_assoc, hcast, add_zero]
      have hopen2 : openSegment ℝ (P.vertex (a + (k : ZMod (m' + 4))))
          (P.vertex (a + (k : ZMod (m' + 4)) + ((m' + 4 - k : ℕ) : ZMod (m' + 4)))) ⊆
          Schoenflies.inside P.carrier := by
        rw [hwrap, openSegment_symm]; exact hopen
      have hmeet2 : segment ℝ (P.vertex (a + (k : ZMod (m' + 4))))
          (P.vertex (a + (k : ZMod (m' + 4)) + ((m' + 4 - k : ℕ) : ZMod (m' + 4)))) ∩ P.carrier ⊆
          {P.vertex (a + (k : ZMod (m' + 4))),
           P.vertex (a + (k : ZMod (m' + 4)) + ((m' + 4 - k : ℕ) : ZMod (m' + 4)))} := by
        rw [hwrap, segment_symm, Set.pair_comm]; exact hmeet
      obtain ⟨hlen2_ge, hlen2_le, J2, hJ2v, hJ2car, hJ2par⟩ :=
        buildSubClosedPolygon P v hv (a + (k : ZMod (m' + 4)))
          (by omega) (by omega) hopen2 hmeet2
      have hm1_lt : len1 - 3 < m' + 1 := by omega
      have hm2_lt : len2 - 3 < m' + 1 := by omega
      -- Unfold `triangulateVerts (m' + 1) v`
      have htri_eq : triangulateVerts (m' + 1) v =
          triangulateVerts (len1 - 3) (subPolyVerts v a k) ++
          triangulateVerts (len2 - 3) (subPolyVerts v (a + (k : ZMod (m' + 4))) (m' + 4 - k)) := by
        rw [triangulateVerts.eq_2]
        dsimp only
        rw [dif_pos ⟨hm1_lt, hm2_lt⟩]
      obtain ⟨hT1_ge, hT1_le, hT1_v, hT1_in, hT1_cl⟩ :=
        ih (len1 - 3) hm1_lt J1 (subPolyVerts v a k) hJ1v
      obtain ⟨hT2_ge, hT2_le, hT2_v, hT2_in, hT2_cl⟩ :=
        ih (len2 - 3) hm2_lt J2 (subPolyVerts v (a + (k : ZMod (m' + 4))) (m' + 4 - k)) hJ2v
      -- Apply `split_inside_decomp`
      have hJ2car' : J2.carrier = (⋃ t ∈ Finset.range (m' + 4 - k),
          P.edge (a + (k : ZMod (m' + 4)) + (t : ZMod (m' + 4)))) ∪
          segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m' + 4)))) := by
        rw [hJ2car, hwrap, segment_symm]
      have hJ2par' : ∀ u : Plane, (∀ Q ∈ P.pieces, hgt u Q.1 ≠ hgt u Q.2) →
          hgt u (P.vertex a) ≠ hgt u (P.vertex (a + (k : ZMod (m' + 4)))) →
          ∀ q : Plane,
            parity u J2.pieces q =
              parity u (arcEdgeList P (a + (k : ZMod (m' + 4))) (m' + 4 - k)) q +
              mark u (P.vertex a, P.vertex (a + (k : ZMod (m' + 4)))) q := by
        intro u hlevP hlevD q
        have h := hJ2par u hlevP (by rw [hwrap]; exact hlevD.symm) q
        rwa [hwrap] at h
      obtain ⟨hJ1_sub, hJ2_sub, _, hdiff_eq⟩ :=
        split_inside_decomp P J1 J2 a (by omega) (by omega) hopen hJ1car hJ2car' hJ1par hJ2par'
      rw [htri_eq]
      refine ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
      · intro Δ hΔ j
        rcases List.mem_append.mp hΔ with h1 | h2
        · obtain ⟨i, hi⟩ := hT1_v Δ h1 j
          exact ⟨a + ((subPolyLo v a k + i.val : ℕ) : ZMod (m' + 4)), hi⟩
        · obtain ⟨i, hi⟩ := hT2_v Δ h2 j
          exact ⟨a + (k : ZMod (m' + 4)) +
            ((subPolyLo v (a + (k : ZMod (m' + 4))) (m' + 4 - k) + i.val : ℕ) : ZMod (m' + 4)), hi⟩
      · intro Δ hΔ
        rcases List.mem_append.mp hΔ with h1 | h2
        · exact (hT1_in Δ h1).trans hJ1_sub
        · exact (hT2_in Δ h2).trans hJ2_sub
      · -- `inside P ⊆ closure (inside P \ S) = closure (inside J1 ∪ inside J2) ⊆ closure (⋃ T1 ∪ ⋃ T2)`
        have hdens : Schoenflies.inside P.carrier ⊆
            closure (Schoenflies.inside P.carrier \
              segment ℝ (P.vertex a) (P.vertex (a + (k : ZMod (m' + 4))))) :=
          subset_closure_diff_segment P.isSeparating_carrier.isOpen_inside _ _
        rw [hdiff_eq] at hdens
        refine hdens.trans (closure_minimal ?_ isClosed_closure)
        have hunion_eq : (⋃ Δ ∈ triangulateVerts (len1 - 3) (subPolyVerts v a k) ++
            triangulateVerts (len2 - 3) (subPolyVerts v (a + (k : ZMod (m' + 4))) (m' + 4 - k)),
            Δ.planeOpenInterior) =
            (⋃ Δ ∈ triangulateVerts (len1 - 3) (subPolyVerts v a k), Δ.planeOpenInterior) ∪
            (⋃ Δ ∈ triangulateVerts (len2 - 3) (subPolyVerts v (a + (k : ZMod (m' + 4))) (m' + 4 - k)),
              Δ.planeOpenInterior) := by
          ext x; simp [List.mem_append, or_and_right, exists_or]
        rw [hunion_eq, closure_union]
        exact Set.union_subset_union hT1_cl hT2_cl

/-! ## Section 6: `normalizeConn`, Acceptance Equivalence, and Polynomial Size Bound -/

/-- Build the list of `m + 3` directed boundary edges of an integer-vertex `(m + 3)`-gon. -/
def mkPolyEdges (m : ℕ) (v : ZMod (m + 3) → GaussianInt)
    (hne : ∀ k : ZMod (m + 3), v k ≠ v (k + 1)) : List IntEdge :=
  (List.finRange (m + 3)).map fun i =>
    let k : ZMod (m + 3) := (i.1 : ZMod (m + 3))
    ⟨v k, v (k + 1), hne k⟩

/-- Scaled integer vertices of piece `P` under common denominator `D`. -/
def scaledVerts (D : ℕ) (P : RatSimplePolygon) : ZMod (P.m + 3) → GaussianInt :=
  fun k => scalePtToGaussian D (P.verts k)

/-- CCW-oriented scaled integer vertices of piece `P` under common denominator `D`. -/
def orientedScaledVerts (D : ℕ) (P : RatSimplePolygon) : ZMod (P.m + 3) → GaussianInt :=
  let v := scaledVerts D P
  if isCCWInt P.m v then v else fun k => v (-k)

lemma scaledVerts_toPlane {D : ℕ} (hD : 0 < D) (P : RatSimplePolygon)
    (hdvd : ∀ k : ZMod (P.m + 3), (P.verts k).1.den ∣ D ∧ (P.verts k).2.den ∣ D)
    (k : ZMod (P.m + 3)) :
    (P.scale (D : ℚ) (by exact_mod_cast hD)).poly.vertex k =
      gaussianIntToPlane (scaledVerts D P k) := by
  have h1 := scaleRatToInt_cast_rat (hdvd k).1
  have h2 := scaleRatToInt_cast_rat (hdvd k).2
  rw [RatSimplePolygon.scale_poly_vertex]
  ext j
  fin_cases j
  · change ((D : ℚ) : ℝ) * (P.poly.vertex k 0) = ((scaleRatToInt D (P.verts k).1 : ℤ) : ℝ)
    rw [P.verts_eq k, ratPointToPlane_zero]
    exact_mod_cast h1.symm
  · change ((D : ℚ) : ℝ) * (P.poly.vertex k 1) = ((scaleRatToInt D (P.verts k).2 : ℤ) : ℝ)
    rw [P.verts_eq k, ratPointToPlane_one]
    exact_mod_cast h2.symm

/-- The CCW-oriented `ClosedPolygon` corresponding to piece `P` scaled by `D`. -/
noncomputable def orientedScaledClosedPoly {D : ℕ} (hD : 0 < D) (P : RatSimplePolygon) :
    ClosedPolygon P.m :=
  if isCCWInt P.m (scaledVerts D P) then
    (P.scale (D : ℚ) (by exact_mod_cast hD)).poly
  else
    reversePolygon (P.scale (D : ℚ) (by exact_mod_cast hD)).poly

lemma orientedScaledClosedPoly_spec {D : ℕ} (hD : 0 < D) (P : RatSimplePolygon)
    (hdvd : ∀ k : ZMod (P.m + 3), (P.verts k).1.den ∣ D ∧ (P.verts k).2.den ∣ D) :
    let Q := orientedScaledClosedPoly hD P
    (∀ k, Q.vertex k = gaussianIntToPlane (orientedScaledVerts D P k)) ∧
    Q.carrier = (P.scale (D : ℚ) (by exact_mod_cast hD)).poly.carrier ∧
    Schoenflies.inside Q.carrier = (P.scale (D : ℚ) (by exact_mod_cast hD)).interior ∧
    IsCCW Q := by
  have hv := scaledVerts_toPlane hD P hdvd
  set PS := P.scale (D : ℚ) (by exact_mod_cast hD)
  by_cases hccw : isCCWInt P.m (scaledVerts D P) = true
  · dsimp only [orientedScaledClosedPoly, orientedScaledVerts]
    rw [if_pos hccw, if_pos hccw]
    refine ⟨hv, rfl, rfl, (isCCWInt_iff PS.poly (scaledVerts D P) hv).mp hccw⟩
  · dsimp only [orientedScaledClosedPoly, orientedScaledVerts]
    rw [if_neg hccw, if_neg hccw]
    have hnot : ¬ IsCCW PS.poly := fun h => hccw ((isCCWInt_iff PS.poly (scaledVerts D P) hv).mpr h)
    refine ⟨fun k => hv (-k), carrier_reversePolygon PS.poly, ?_,
      isCCW_reversePolygon_of_not_isCCW PS.poly hnot⟩
    rw [carrier_reversePolygon]
    rfl

lemma orientedScaledVerts_ne_succ {D : ℕ} (hD : 0 < D) (P : RatSimplePolygon)
    (hdvd : ∀ k : ZMod (P.m + 3), (P.verts k).1.den ∣ D ∧ (P.verts k).2.den ∣ D)
    (k : ZMod (P.m + 3)) :
    orientedScaledVerts D P k ≠ orientedScaledVerts D P (k + 1) := by
  haveI : NeZero (P.m + 3) := ⟨Nat.succ_ne_zero _⟩
  haveI : Fact (1 < P.m + 3) := ⟨by omega⟩
  obtain ⟨hv, -, -, -⟩ := orientedScaledClosedPoly_spec hD P hdvd
  intro h
  have h1 : (orientedScaledClosedPoly hD P).vertex k =
      (orientedScaledClosedPoly hD P).vertex (k + 1) := by
    rw [hv k, hv (k + 1), h]
  have h2 : k = k + 1 := (orientedScaledClosedPoly hD P).vertex_inj h1
  have h3 : (1 : ZMod (P.m + 3)) = 0 := by linear_combination -h2
  have hval := ZMod.val_one (P.m + 3)
  rw [h3, ZMod.val_zero] at hval
  omega

/-- Computably normalize a single piece of a `ConnInstance` under common denominator `D`. -/
def normalizePiece (inst : ConnInstance) (i : Fin inst.n) : NormalizedPolygon :=
  let D := commonDenom inst
  let P := inst.pieces i
  let v := orientedScaledVerts D P
  { edges := mkPolyEdges P.m v (orientedScaledVerts_ne_succ (commonDenom_pos inst) P
      (vert_den_dvd_commonDenom inst i))
    edges_nonempty := by
      simp only [mkPolyEdges, List.length_map, List.length_finRange]; omega
    triangles := triangulateVerts P.m v
    triangles_nonempty := by
      obtain ⟨hv, -, -, -⟩ :=
        orientedScaledClosedPoly_spec (commonDenom_pos inst) P (vert_den_dvd_commonDenom inst i)
      have hspec := triangulateVerts_spec P.m (orientedScaledClosedPoly (commonDenom_pos inst) P) v hv
      exact hspec.1 }

/-- Computable normalization map from `ConnInstance` (`ConnLean.Spec`) to
`NormalizedConnInstance` (`ConnLean.UpperBound`). -/
def normalizeConn (inst : ConnInstance) : NormalizedConnInstance where
  n := inst.n
  hn := inst.hn
  pieces i := normalizePiece inst i

/-! ### Equivalence of `InteriorDisjoint` and pairwise Jordan-interior disjointness -/

lemma interiorDisjoint_pair_iff {m1 m2 : ℕ} (P1 : ClosedPolygon m1) (P2 : ClosedPolygon m2)
    (T1 T2 : List IntTriangle)
    (h1_in : ∀ Δ ∈ T1, Δ.planeOpenInterior ⊆ Schoenflies.inside P1.carrier)
    (h1_cl : Schoenflies.inside P1.carrier ⊆ closure (⋃ Δ ∈ T1, Δ.planeOpenInterior))
    (h2_in : ∀ Δ ∈ T2, Δ.planeOpenInterior ⊆ Schoenflies.inside P2.carrier)
    (h2_cl : Schoenflies.inside P2.carrier ⊆ closure (⋃ Δ ∈ T2, Δ.planeOpenInterior))
    (M1 M2 : PlaneRigidMotion) :
    (∀ Δ1 ∈ T1, ∀ Δ2 ∈ T2,
      Δ1.openInterior (planeToComplex M1.trans) (planeToComplex M1.rot) ∩
      Δ2.openInterior (planeToComplex M2.trans) (planeToComplex M2.rot) = ∅) ↔
    Disjoint (M1.apply '' Schoenflies.inside P1.carrier)
             (M2.apply '' Schoenflies.inside P2.carrier) := by
  constructor
  · intro htri
    rw [Set.disjoint_left]
    intro x hx1 hx2
    set U : Set Plane :=
      (M1.apply '' Schoenflies.inside P1.carrier) ∩ (M2.apply '' Schoenflies.inside P2.carrier)
    have hU_open : IsOpen U :=
      (M1.toHomeomorph.isOpenMap _ P1.isSeparating_carrier.isOpen_inside).inter
        (M2.toHomeomorph.isOpenMap _ P2.isSeparating_carrier.isOpen_inside)
    have hx_cl1 : x ∈ closure (M1.apply '' ⋃ Δ1 ∈ T1, Δ1.planeOpenInterior) := by
      have h1 : M1.apply '' Schoenflies.inside P1.carrier ⊆
          M1.toHomeomorph '' closure (⋃ Δ1 ∈ T1, Δ1.planeOpenInterior) := Set.image_mono h1_cl
      rw [M1.toHomeomorph.image_closure] at h1
      exact h1 hx1
    obtain ⟨y, hyU, hy_img1⟩ := _root_.mem_closure_iff.mp hx_cl1 U hU_open ⟨hx1, hx2⟩
    obtain ⟨y0, hy0_u, rfl⟩ := hy_img1
    simp only [Set.mem_iUnion] at hy0_u
    obtain ⟨Δ1, hΔ1, hy0_Δ1⟩ := hy0_u
    have hΔ1_open : IsOpen Δ1.planeOpenInterior := by
      have heq := Δ1.planeOpenInterior_eq_inside
      dsimp only at heq
      rw [heq]
      exact (Schoenflies.triangle _).isSeparating_carrier.isOpen_inside
    set U' : Set Plane := U ∩ (M1.apply '' Δ1.planeOpenInterior)
    have hU'_open : IsOpen U' := hU_open.inter (M1.toHomeomorph.isOpenMap _ hΔ1_open)
    have hy_U' : M1.apply y0 ∈ U' := ⟨hyU, y0, hy0_Δ1, rfl⟩
    have hy_cl2 : M1.apply y0 ∈ closure (M2.apply '' ⋃ Δ2 ∈ T2, Δ2.planeOpenInterior) := by
      have h2 : M2.apply '' Schoenflies.inside P2.carrier ⊆
          M2.toHomeomorph '' closure (⋃ Δ2 ∈ T2, Δ2.planeOpenInterior) := Set.image_mono h2_cl
      rw [M2.toHomeomorph.image_closure] at h2
      exact h2 hyU.2
    obtain ⟨z, hzU', hz_img2⟩ := _root_.mem_closure_iff.mp hy_cl2 U' hU'_open hy_U'
    obtain ⟨z0, hz0_u, rfl⟩ := hz_img2
    simp only [Set.mem_iUnion] at hz0_u
    obtain ⟨Δ2, hΔ2, hz0_Δ2⟩ := hz0_u
    have hmem : planeToComplex (M2.apply z0) ∈
        Δ1.openInterior (planeToComplex M1.trans) (planeToComplex M1.rot) ∩
        Δ2.openInterior (planeToComplex M2.trans) (planeToComplex M2.rot) := by
      rw [Δ1.openInterior_eq_image_planeOpenInterior M1,
          Δ2.openInterior_eq_image_planeOpenInterior M2]
      exact ⟨⟨M2.apply z0, hzU'.2, rfl⟩, ⟨M2.apply z0, ⟨z0, hz0_Δ2, rfl⟩, rfl⟩⟩
    rw [htri Δ1 hΔ1 Δ2 hΔ2] at hmem
    exact hmem
  · intro hdisj Δ1 hΔ1 Δ2 hΔ2
    rw [Δ1.openInterior_eq_image_planeOpenInterior M1,
        Δ2.openInterior_eq_image_planeOpenInterior M2,
        ← Set.image_inter planeToComplex_injective, Set.image_eq_empty]
    have h1 : M1.apply '' Δ1.planeOpenInterior ⊆ M1.apply '' Schoenflies.inside P1.carrier :=
      Set.image_mono (h1_in Δ1 hΔ1)
    have h2 : M2.apply '' Δ2.planeOpenInterior ⊆ M2.apply '' Schoenflies.inside P2.carrier :=
      Set.image_mono (h2_in Δ2 hΔ2)
    exact Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono h1 h2)

/-! ### Equivalence of `EdgesInContact` and `ShareSegment` for CCW Interior-Disjoint Polygons -/

lemma cdot_I_planeToComplex (u v : Plane) :
    cdot (Complex.I * planeToComplex u) (planeToComplex v) = Plane.det u v := by
  rw [cdot_I_mul_left, ccross_planeToComplex]

lemma edgesInContact_imp_shareSegment {M1 M2 : PlaneRigidMotion} {e1 e2 : IntEdge}
    (h : EdgesInContact (planeToComplex M1.trans) (planeToComplex M1.rot)
                        (planeToComplex M2.trans) (planeToComplex M2.rot) e1 e2) :
    ∃ p q : Plane, p ≠ q ∧
      segment ℝ p q ⊆
        segment ℝ (M1.apply (gaussianIntToPlane e1.a)) (M1.apply (gaussianIntToPlane e1.b)) ∩
        segment ℝ (M2.apply (gaussianIntToPlane e2.a)) (M2.apply (gaussianIntToPlane e2.b)) := by
  rcases h with ⟨⟨lam, hlam, hv⟩, hcol, h1, h2⟩
  set a1 := M1.apply (gaussianIntToPlane e1.a)
  set b1 := M1.apply (gaussianIntToPlane e1.b)
  set a2 := M2.apply (gaussianIntToPlane e2.a)
  set b2 := M2.apply (gaussianIntToPlane e2.b)
  have hpa1 : placePt (planeToComplex M1.trans) (planeToComplex M1.rot) e1.a = planeToComplex a1 :=
    placePt_eq_planeToComplex_apply M1 e1.a
  have hpb1 : placePt (planeToComplex M1.trans) (planeToComplex M1.rot) e1.b = planeToComplex b1 :=
    placePt_eq_planeToComplex_apply M1 e1.b
  have hpa2 : placePt (planeToComplex M2.trans) (planeToComplex M2.rot) e2.a = planeToComplex a2 :=
    placePt_eq_planeToComplex_apply M2 e2.a
  have hpb2 : placePt (planeToComplex M2.trans) (planeToComplex M2.rot) e2.b = planeToComplex b2 :=
    placePt_eq_planeToComplex_apply M2 e2.b
  have hv1_eq : planeToComplex M1.rot * e1.vec.toComplex = planeToComplex (b1 - a1) := by
    rw [planeToComplex_sub, ← hpa1, ← hpb1, placePt, placePt, IntEdge.vec, GaussianInt.toComplex_sub]
    ring
  have hv2_eq : planeToComplex M2.rot * e2.vec.toComplex = planeToComplex (b2 - a2) := by
    rw [planeToComplex_sub, ← hpa2, ← hpb2, placePt, placePt, IntEdge.vec, GaussianInt.toComplex_sub]
    ring
  rw [hv1_eq, hv2_eq] at hv
  rw [hpa1, hpa2, hv1_eq] at hcol h1
  rw [hpb1, hpb2, hv1_eq] at h2
  set v1 := b1 - a1
  set v2 := b2 - a2
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have := e1.vec_ne_zero
    have hba : b1 = a1 := sub_eq_zero.mp h0
    have hga : gaussianIntToPlane e1.b = gaussianIntToPlane e1.a := M1.isometry.injective hba
    apply e1.ne
    have hre : (e1.b.re : ℝ) = (e1.a.re : ℝ) := congrArg (fun z : Plane => z 0) hga
    have him : (e1.b.im : ℝ) = (e1.a.im : ℝ) := congrArg (fun z : Plane => z 1) hga
    exact GaussianInt.ext (by exact_mod_cast hre.symm) (by exact_mod_cast him.symm)
  have hv2_plane : v2 = (-lam) • v1 := by
    apply planeToComplex_injective
    rw [planeToComplex_smul, hv]; push_cast; ring
  have hnorm_sq : 0 < cdot (planeToComplex v1) (planeToComplex v1) := by
    rw [cdot_self]
    have h0_eq : planeToComplex 0 = 0 := by apply Complex.ext <;> simp [planeToComplex]
    have hne : planeToComplex v1 ≠ 0 := fun h0 => hv1_ne (planeToComplex_injective (h0.trans h0_eq.symm))
    exact pow_pos (norm_pos_iff.mpr hne) 2
  set s1a := cdot (planeToComplex v1) (planeToComplex a1)
  set s1b := cdot (planeToComplex v1) (planeToComplex b1)
  set s2a := cdot (planeToComplex v1) (planeToComplex a2)
  set s2b := cdot (planeToComplex v1) (planeToComplex b2)
  have hs1_diff : s1b - s1a = cdot (planeToComplex v1) (planeToComplex v1) := by
    rw [← cdot_sub_right, ← planeToComplex_sub]
  have hs2_diff : s2a - s2b = lam * cdot (planeToComplex v1) (planeToComplex v1) := by
    have hsub : planeToComplex a2 - planeToComplex b2 = (lam : ℂ) * planeToComplex v1 := by
      rw [← planeToComplex_sub, show a2 - b2 = -v2 by simp [v2], hv2_plane, neg_smul, neg_neg, planeToComplex_smul]
    rw [← cdot_sub_right, hsub, cdot_smul_right]
  let L := max s1a s2b
  let U := min s1b s2a
  have hLU : L < U := by
    dsimp only [L, U]
    exact max_lt (lt_min (by linarith) h1) (lt_min h2 (by nlinarith))
  let N := cdot (planeToComplex v1) (planeToComplex v1)
  have hN : 0 < N := hnorm_sq
  let pt : ℝ → Plane := fun s => a1 + ((s - s1a) / N) • v1
  have hpt_inj : pt L ≠ pt U := by
    intro heq
    have hdiff : ((U - L) / N) • v1 = 0 := by
      have : pt U - pt L = 0 := sub_eq_zero.mpr heq.symm
      have hcalc : pt U - pt L = ((U - L) / N) • v1 := by
        simp only [pt]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rwa [hcalc] at this
    rcases smul_eq_zero.mp hdiff with h0 | h0
    · exact ne_of_gt (div_pos (by linarith) hN) h0
    · exact hv1_ne h0
  -- Key: `a2 = a1 + ((s2a - s1a) / N) • v1` (since `a2 - a1` is orthogonal to `I * v1`!)
  have ha2_eq : a2 = a1 + ((s2a - s1a) / N) • v1 := by
    have hdet0 : Plane.det v1 (a2 - a1) = 0 := by
      rw [← cdot_I_planeToComplex, planeToComplex_sub a2 a1, cdot_sub_right, hcol, sub_self]
    have hdot_eq : cdot (planeToComplex v1) (planeToComplex (a2 - a1)) = s2a - s1a := by
      rw [planeToComplex_sub a2 a1, cdot_sub_right]
    ext i
    fin_cases i
    · change a2 0 = a1 0 + (s2a - s1a) / N * v1 0
      field_simp [ne_of_gt hN]
      have h1' : v1 0 * (a2 1 - a1 1) - v1 1 * (a2 0 - a1 0) = 0 := hdet0
      have h2' : v1 0 * (a2 0 - a1 0) + v1 1 * (a2 1 - a1 1) = s2a - s1a := hdot_eq
      have hN' : N = v1 0 * v1 0 + v1 1 * v1 1 := rfl
      rw [hN']; linear_combination v1 0 * h2' - v1 1 * h1'
    · change a2 1 = a1 1 + (s2a - s1a) / N * v1 1
      field_simp [ne_of_gt hN]
      have h1' : v1 0 * (a2 1 - a1 1) - v1 1 * (a2 0 - a1 0) = 0 := hdet0
      have h2' : v1 0 * (a2 0 - a1 0) + v1 1 * (a2 1 - a1 1) = s2a - s1a := hdot_eq
      have hN' : N = v1 0 * v1 0 + v1 1 * v1 1 := rfl
      rw [hN']; linear_combination v1 1 * h2' + v1 0 * h1'
  have hpt_mem : ∀ s : ℝ, L ≤ s → s ≤ U → pt s ∈ segment ℝ a1 b1 ∩ segment ℝ a2 b2 := by
    intro s hsL hsU
    have hs1a : s1a ≤ s := le_trans (le_max_left _ _) hsL
    have hs1b : s ≤ s1b := le_trans hsU (min_le_left _ _)
    have hs2b : s2b ≤ s := le_trans (le_max_right _ _) hsL
    have hs2a : s ≤ s2a := le_trans hsU (min_le_right _ _)
    constructor
    · rw [segment_eq_image' ℝ]
      refine ⟨(s - s1a) / N, ⟨div_nonneg (by linarith) hN.le, (div_le_one hN).mpr (by linarith)⟩, rfl⟩
    · rw [segment_eq_image' ℝ]
      refine ⟨(s2a - s) / (lam * N),
        ⟨div_nonneg (by linarith) (mul_pos hlam hN).le,
         (div_le_one (mul_pos hlam hN)).mpr (by linarith)⟩, ?_⟩
      dsimp only [pt]
      rw [show b2 - a2 = v2 from rfl, ha2_eq, hv2_plane, smul_smul, add_assoc, ← add_smul]
      congr 2
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      have hN_ne : N ≠ 0 := ne_of_gt hN
      field_simp [hlam_ne, hN_ne]; ring
  refine ⟨pt L, pt U, hpt_inj, ?_⟩
  exact ((convex_segment a1 b1).inter (convex_segment a2 b2)).segment_subset
    (hpt_mem L le_rfl hLU.le) (hpt_mem U hLU.le le_rfl)

lemma shareSegment_imp_edgesInContact {m1 m2 : ℕ}
    (P1 : ClosedPolygon m1) (P2 : ClosedPolygon m2)
    (v1 : ZMod (m1 + 3) → GaussianInt) (v2 : ZMod (m2 + 3) → GaussianInt)
    (hv1 : ∀ k, P1.vertex k = gaussianIntToPlane (v1 k))
    (hv2 : ∀ k, P2.vertex k = gaussianIntToPlane (v2 k))
    (hne1 : ∀ k, v1 k ≠ v1 (k + 1)) (hne2 : ∀ k, v2 k ≠ v2 (k + 1))
    (hccw1 : IsCCW P1) (hccw2 : IsCCW P2)
    (M1 M2 : PlaneRigidMotion)
    (hdisj : Disjoint (M1.mapSimplePolygon ⟨m1, P1⟩).polyInt
                      (M2.mapSimplePolygon ⟨m2, P2⟩).polyInt)
    (hshare : ShareSegment (M1.mapSimplePolygon ⟨m1, P1⟩) (M2.mapSimplePolygon ⟨m2, P2⟩)) :
    ∃ e1 ∈ mkPolyEdges m1 v1 hne1, ∃ e2 ∈ mkPolyEdges m2 v2 hne2,
      EdgesInContact (planeToComplex M1.trans) (planeToComplex M1.rot)
                     (planeToComplex M2.trans) (planeToComplex M2.rot) e1 e2 := by
  haveI : NeZero (m1 + 3) := ⟨Nat.succ_ne_zero _⟩
  haveI : NeZero (m2 + 3) := ⟨Nat.succ_ne_zero _⟩
  set Q1 := M1.mapClosedPolygon P1
  set Q2 := M2.mapClosedPolygon P2
  -- First show `Q1` and `Q2` preserve CCW local half-balls under `M1, M2`
  have hccw_map : ∀ {m : ℕ} (P : ClosedPolygon m) (M : PlaneRigidMotion), IsCCW P →
      ∀ (e : ZMod (m + 3)) (c : ℝ), 0 < c → c < (M.mapClosedPolygon P).len e →
        ∃ r > 0,
          (ball ((M.mapClosedPolygon P).pt e c) r ∩
            {y | 0 < coordAcross ((M.mapClosedPolygon P).vertex e) ((M.mapClosedPolygon P).tang e) y}) ⊆
            Schoenflies.inside (M.mapClosedPolygon P).carrier := by
    intro m P M hccw e c hc0 hc1
    have hlen_eq : (M.mapClosedPolygon P).len e = P.len e := by
      simp only [ClosedPolygon.len, PlaneRigidMotion.mapClosedPolygon, M.apply_sub, M.norm_rotApply]
    rw [hlen_eq] at hc1
    obtain ⟨r, hr, _, _, hpos_in, _⟩ := hccw.local_half_balls_left e hc0 hc1
    have htang_eq : (M.mapClosedPolygon P).tang e = M.rotApply (P.tang e) := by
      have hlen_pos : 0 < P.len e := ClosedPolygon.len_pos
      have h1 : (M.mapClosedPolygon P).len e • (M.mapClosedPolygon P).tang e =
          M.rotApply (P.len e • P.tang e) := by
        rw [ClosedPolygon.len_smul_tang, ClosedPolygon.len_smul_tang]
        exact M.apply_sub (P.vertex (e + 1)) (P.vertex e)
      rw [hlen_eq, M.rotApply_smul] at h1
      exact smul_right_injective Plane (ne_of_gt hlen_pos) h1
    have hpt_eq : (M.mapClosedPolygon P).pt e c = M.apply (P.pt e c) := by
      rw [ClosedPolygon.pt, ClosedPolygon.pt, ClosedPolygon.off, ClosedPolygon.off,
        zero_smul, add_zero, zero_smul, add_zero, htang_eq]
      simp only [PlaneRigidMotion.mapClosedPolygon, PlaneRigidMotion.apply, M.rotApply_add, M.rotApply_smul]
      abel
    refine ⟨r, hr, fun y ⟨hyb, hypos⟩ => ?_⟩
    have hin : M.inv.apply y ∈ Schoenflies.inside P.carrier := by
      apply hpos_in
      refine ⟨?_, ?_⟩
      · rw [mem_ball, ← M.isometry.dist_eq (M.inv.apply y) (P.pt e c), M.right_inv, ← hpt_eq]
        exact mem_ball.mp hyb
      · simp only [Set.mem_setOf_eq, coordAcross] at hypos ⊢
        rw [← M.det_rotApply, ← htang_eq, ← M.apply_sub, M.right_inv]
        exact hypos
    have hpolyInt := M.polyInt_mapSimplePolygon ⟨m, P⟩
    change y ∈ (M.mapSimplePolygon ⟨m, P⟩).polyInt
    rw [hpolyInt]
    exact ⟨M.inv.apply y, hin, M.right_inv y⟩
  -- Extract edges `i1, i2` whose intersection is infinite
  obtain ⟨a0, b0, hab0, hseg0⟩ := hshare
  have hinf_seg : (segment ℝ a0 b0).Infinite := infinite_segment_of_ne hab0
  have hcov : segment ℝ a0 b0 ⊆ ⋃ i1 : ZMod (m1 + 3), ⋃ i2 : ZMod (m2 + 3), Q1.edge i1 ∩ Q2.edge i2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hseg0 hz
    rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, ClosedPolygon.carrier, Set.mem_iUnion] at hz1 hz2
    obtain ⟨i1, hi1⟩ := hz1
    obtain ⟨i2, hi2⟩ := hz2
    exact Set.mem_iUnion.mpr ⟨i1, Set.mem_iUnion.mpr ⟨i2, hi1, hi2⟩⟩
  have hex_inf : ∃ i1 : ZMod (m1 + 3), ∃ i2 : ZMod (m2 + 3), (Q1.edge i1 ∩ Q2.edge i2).Infinite := by
    by_contra hfin
    push Not at hfin
    exact hinf_seg ((Set.finite_iUnion fun i1 => Set.finite_iUnion fun i2 => hfin i1 i2).subset hcov)
  obtain ⟨i1, i2, hinf⟩ := hex_inf
  obtain ⟨p, hp, q, hq, hpq⟩ := hinf.nontrivial
  -- Extract parameters of `p, q` on `Q1.edge i1` and `Q2.edge i2`
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [ClosedPolygon.mem_edge_iff] at hp1 hp2 hq1 hq2
  obtain ⟨cp, hcp, hpe1⟩ := hp1
  obtain ⟨dp, hdp, hpe2⟩ := hp2
  obtain ⟨cq, hcq, hqe1⟩ := hq1
  obtain ⟨dq, hdq, hqe2⟩ := hq2
  have hcpq : cp ≠ cq := fun h => hpq (by rw [hpe1, hqe1, h])
  have hdpq : dp ≠ dq := fun h => hpq (by rw [hpe2, hqe2, h])
  let c1 := (cp + cq) / 2
  let c2 := (dp + dq) / 2
  have hc10 : 0 < c1 := by dsimp only [c1]; rcases lt_or_gt_of_ne hcpq <;> linarith [hcp.1, hcq.1]
  have hc11 : c1 < Q1.len i1 := by dsimp only [c1]; rcases lt_or_gt_of_ne hcpq <;> linarith [hcp.2, hcq.2]
  have hc20 : 0 < c2 := by dsimp only [c2]; rcases lt_or_gt_of_ne hdpq <;> linarith [hdp.1, hdq.1]
  have hc21 : c2 < Q2.len i2 := by dsimp only [c2]; rcases lt_or_gt_of_ne hdpq <;> linarith [hdp.2, hdq.2]
  have hpt_eq : Q1.pt i1 c1 = Q2.pt i2 c2 := by
    have hmid1 : Q1.pt i1 c1 = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
      rw [hpe1, hqe1]; simp only [c1, ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
    have hmid2 : Q2.pt i2 c2 = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
      rw [hpe2, hqe2]; simp only [c2, ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
    exact hmid1.trans hmid2.symm
  -- Tangent vectors `u1, u2` are parallel or antiparallel; CCW + Disjoint forces `u2 = -u1`!
  set u1 := Q1.tang i1
  set u2 := Q2.tang i2
  have hqsub1 : q - p = (cq - cp) • u1 := by
    rw [hpe1, hqe1]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
  have hqsub2 : q - p = (dq - dp) • u2 := by
    rw [hpe2, hqe2]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
  have hu1_norm : ‖u1‖ = 1 := ClosedPolygon.isDirection_tang.norm
  have hu2_norm : ‖u2‖ = 1 := ClosedPolygon.isDirection_tang.norm
  have habs_eq : |cq - cp| = |dq - dp| := by
    have h := congrArg (fun w : Plane => ‖w‖) (hqsub1.symm.trans hqsub2)
    simpa [norm_smul, Real.norm_eq_abs, hu1_norm, hu2_norm] using h
  have hu_rel : u2 = u1 ∨ u2 = -u1 := by
    have hne : dq - dp ≠ 0 := sub_ne_zero.mpr (Ne.symm hdpq)
    have hvec : (cq - cp) • u1 = (dq - dp) • u2 := hqsub1.symm.trans hqsub2
    rcases abs_eq_abs.mp habs_eq with hpos | hneg
    · left; rw [hpos] at hvec; exact (smul_right_injective Plane hne hvec).symm
    · right; rw [hneg] at hvec
      have hvec' : (dq - dp) • u2 = (dq - dp) • (-u1) := by rw [smul_neg, ← neg_smul, hvec]
      exact smul_right_injective Plane hne hvec'
  have hu_anti : u2 = -u1 := by
    rcases hu_rel with hu_eq | hu_neg
    · exfalso
      obtain ⟨r1, hr1, hpos1⟩ := hccw_map P1 M1 hccw1 i1 c1 hc10 hc11
      obtain ⟨r2, hr2, hpos2⟩ := hccw_map P2 M2 hccw2 i2 c2 hc20 hc21
      let r := min r1 r2 / 2
      have hr : 0 < r := by dsimp only [r]; linarith [lt_min hr1 hr2]
      set z := Q1.off i1 c1 r
      have hz_b1 : z ∈ ball (Q1.pt i1 c1) r1 := by
        rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hr]
        dsimp only [r]; linarith [min_le_left r1 r2, lt_min hr1 hr2]
      have hz_b2 : z ∈ ball (Q2.pt i2 c2) r2 := by
        rw [← hpt_eq, mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos hr]
        dsimp only [r]; linarith [min_le_right r1 r2, lt_min hr1 hr2]
      have hz_pos1 : 0 < coordAcross (Q1.vertex i1) u1 z := by
        simp [z, u1, ClosedPolygon.coordAcross_off]; exact hr
      have hz_pos2 : 0 < coordAcross (Q2.vertex i2) u2 z := by
        have hsub1 : z - Q1.vertex i1 = (z - Q1.pt i1 c1) + c1 • u1 := by
          rw [← ClosedPolygon.pt_sub_vertex]; abel
        have hsub2 : z - Q2.vertex i2 = (z - Q1.pt i1 c1) + c2 • u1 := by
          rw [hpt_eq, ← hu_eq, ← ClosedPolygon.pt_sub_vertex]; abel
        have hca1 : coordAcross (Q1.vertex i1) u1 z = Plane.det u1 (z - Q1.pt i1 c1) := by
          rw [coordAcross, hsub1, Plane.det_add_right, Plane.det_smul_right, Plane.det_self, mul_zero, add_zero]
        have hca2 : coordAcross (Q2.vertex i2) u2 z = Plane.det u1 (z - Q1.pt i1 c1) := by
          rw [coordAcross, hu_eq, hsub2, Plane.det_add_right, Plane.det_smul_right, Plane.det_self, mul_zero, add_zero]
        rw [hca2, ← hca1]; exact hz_pos1
      exact Set.disjoint_left.1 hdisj (hpos1 ⟨hz_b1, hz_pos1⟩) (hpos2 ⟨hz_b2, hz_pos2⟩)
    · exact hu_neg
  -- Now construct `e1 ∈ mkPolyEdges m1 v1 hne1` and `e2 ∈ mkPolyEdges m2 v2 hne2` and verify `EdgesInContact`!
  let e1 : IntEdge := ⟨v1 i1, v1 (i1 + 1), hne1 i1⟩
  let e2 : IntEdge := ⟨v2 i2, v2 (i2 + 1), hne2 i2⟩
  have he1_mem : e1 ∈ mkPolyEdges m1 v1 hne1 := by
    unfold mkPolyEdges
    refine List.mem_map.mpr ⟨⟨i1.val, i1.val_lt⟩, List.mem_finRange _, ?_⟩
    simp only [ZMod.natCast_zmod_val, e1]
  have he2_mem : e2 ∈ mkPolyEdges m2 v2 hne2 := by
    unfold mkPolyEdges
    refine List.mem_map.mpr ⟨⟨i2.val, i2.val_lt⟩, List.mem_finRange _, ?_⟩
    simp only [ZMod.natCast_zmod_val, e2]
  refine ⟨e1, he1_mem, e2, he2_mem, ?_⟩
  -- Rewrite placed edge endpoints and vectors in terms of `Q1, Q2`
  have ha1 : placePt (planeToComplex M1.trans) (planeToComplex M1.rot) e1.a = planeToComplex (Q1.vertex i1) := by
    rw [placePt_eq_planeToComplex_apply, ← hv1 i1]; rfl
  have hb1 : placePt (planeToComplex M1.trans) (planeToComplex M1.rot) e1.b = planeToComplex (Q1.vertex (i1 + 1)) := by
    rw [placePt_eq_planeToComplex_apply, ← hv1 (i1 + 1)]; rfl
  have ha2 : placePt (planeToComplex M2.trans) (planeToComplex M2.rot) e2.a = planeToComplex (Q2.vertex i2) := by
    rw [placePt_eq_planeToComplex_apply, ← hv2 i2]; rfl
  have hb2 : placePt (planeToComplex M2.trans) (planeToComplex M2.rot) e2.b = planeToComplex (Q2.vertex (i2 + 1)) := by
    rw [placePt_eq_planeToComplex_apply, ← hv2 (i2 + 1)]; rfl
  have hv1_eq : planeToComplex M1.rot * e1.vec.toComplex = planeToComplex (Q1.len i1 • u1) := by
    rw [ClosedPolygon.len_smul_tang, planeToComplex_sub, ← ha1, ← hb1, placePt, placePt,
      IntEdge.vec, GaussianInt.toComplex_sub]; ring
  have hv2_eq : planeToComplex M2.rot * e2.vec.toComplex = planeToComplex (Q2.len i2 • u2) := by
    rw [ClosedPolygon.len_smul_tang, planeToComplex_sub, ← ha2, ← hb2, placePt, placePt,
      IntEdge.vec, GaussianInt.toComplex_sub]; ring
  unfold EdgesInContact
  dsimp only
  rw [ha1, hb1, ha2, hb2, hv1_eq, hv2_eq]
  have hlen1 : 0 < Q1.len i1 := ClosedPolygon.len_pos
  have hlen2 : 0 < Q2.len i2 := ClosedPolygon.len_pos
  have hu1_sq : cdot (planeToComplex u1) (planeToComplex u1) = 1 := by
    rw [cdot_self, Complex.norm_eq_sqrt_sq_add_sq]
    have hnorm : u1 0 ^ 2 + u1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_eq u1
      have hsum : ∑ i : Fin 2, ‖u1 i‖ ^ 2 = u1 0 ^ 2 + u1 1 ^ 2 := by
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [hsum, hu1_norm] at this
      have hsq := congrArg (· ^ 2) this.symm
      rw [Real.sq_sqrt (by positivity), one_pow] at hsq
      exact hsq
    simp only [planeToComplex_re, planeToComplex_im, hnorm, Real.sqrt_one, one_pow]
  -- Express `Q2.vertex i2 - Q1.vertex i1` as `(c1 + c2) • u1`!
  have ha2_sub_a1 : Q2.vertex i2 - Q1.vertex i1 = (c1 + c2) • u1 := by
    have h1 : Q1.pt i1 c1 - Q1.vertex i1 = c1 • u1 := ClosedPolygon.pt_sub_vertex
    have h2 : Q2.pt i2 c2 - Q2.vertex i2 = c2 • u2 := ClosedPolygon.pt_sub_vertex
    rw [← hpt_eq, hu_anti, smul_neg] at h2
    calc Q2.vertex i2 - Q1.vertex i1
        = (Q1.pt i1 c1 - Q1.vertex i1) - (Q1.pt i1 c1 - Q2.vertex i2) := by abel
      _ = c1 • u1 - -(c2 • u1) := by rw [h1, h2]
      _ = (c1 + c2) • u1 := by module
  have hb2_sub_b1 : Q2.vertex (i2 + 1) - Q1.vertex (i1 + 1) =
      ((c1 - Q1.len i1) + (c2 - Q2.len i2)) • u1 := by
    have h1 : Q1.vertex (i1 + 1) - Q1.vertex i1 = Q1.len i1 • u1 := ClosedPolygon.len_smul_tang.symm
    have h2 : Q2.vertex (i2 + 1) - Q2.vertex i2 = -(Q2.len i2 • u1) := by
      have := ClosedPolygon.len_smul_tang (P := Q2) (i := i2)
      rw [show Q2.tang i2 = u2 from rfl, hu_anti, smul_neg] at this
      exact this.symm
    calc Q2.vertex (i2 + 1) - Q1.vertex (i1 + 1)
        = (Q2.vertex i2 - Q1.vertex i1) + (Q2.vertex (i2 + 1) - Q2.vertex i2) -
            (Q1.vertex (i1 + 1) - Q1.vertex i1) := by abel
      _ = (c1 + c2) • u1 + -(Q2.len i2 • u1) - Q1.len i1 • u1 := by rw [ha2_sub_a1, h1, h2]
      _ = ((c1 - Q1.len i1) + (c2 - Q2.len i2)) • u1 := by module
  refine ⟨⟨Q2.len i2 / Q1.len i1, div_pos hlen2 hlen1, ?_⟩, ?_, ?_, ?_⟩
  · have hneg : ∀ x : Plane, planeToComplex (-x) = -planeToComplex x := fun x => by
      apply Complex.ext <;> simp [planeToComplex]
    rw [hu_anti, smul_neg, hneg, planeToComplex_smul, planeToComplex_smul]
    have hne : Q1.len i1 ≠ 0 := ne_of_gt hlen1
    have : ((Q2.len i2 / Q1.len i1 : ℝ) : ℂ) * (Q1.len i1 : ℂ) = (Q2.len i2 : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (Q2.len i2) hne
    linear_combination planeToComplex u1 * this
  · -- Collinearity: `cdot (I * (len1 • u1)) (a2 - a1) = 0`
    rw [← sub_eq_zero, ← cdot_sub_right, ← planeToComplex_sub,
      show Q1.vertex i1 - Q2.vertex i2 = -(Q2.vertex i2 - Q1.vertex i1) by abel,
      ha2_sub_a1, ← neg_smul, cdot_I_planeToComplex, Plane.det_smul_left, Plane.det_smul_right,
      Plane.det_self, mul_zero, mul_zero]
  · -- `cdot (len1 • u1) a1 < cdot (len1 • u1) a2` since `c1 + c2 > 0`
    rw [← sub_pos, ← cdot_sub_right, ← planeToComplex_sub, ha2_sub_a1,
      planeToComplex_smul, planeToComplex_smul, cdot_smul_left, cdot_smul_right, hu1_sq, mul_one]
    exact mul_pos hlen1 (by linarith)
  · -- `cdot (len1 • u1) b2 < cdot (len1 • u1) b1` since `(c1 - len1) + (c2 - len2) < 0`
    rw [← sub_neg, ← cdot_sub_right, ← planeToComplex_sub, hb2_sub_b1,
      planeToComplex_smul, planeToComplex_smul, cdot_smul_left, cdot_smul_right, hu1_sq, mul_one]
    exact mul_neg_of_pos_of_neg hlen1 (by linarith)

/-! ### Main Theorems: `normalizeConn_accepted_iff` and `normalizeConn_size_bound` -/

/-- **Main Acceptance Bridge**: `ConnAccepted (normalizeConn inst) ↔ CONN.Accepted inst`. -/
theorem normalizeConn_accepted_iff (inst : ConnInstance) :
    ConnAccepted (normalizeConn inst) ↔ CONN.Accepted inst := by
  set D := commonDenom inst
  have hD : 0 < D := commonDenom_pos inst
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  rw [← CONN.Accepted_scale (D : ℚ) hDQ inst, CONN.Accepted_iff_contactConnected]
  -- Helper: symmetric `ReflTransGen` from `0` is equivalent to all-pairs `ReflTransGen`
  have hrtg_symm : ∀ {α : Type} (R : α → α → Prop), (∀ x y, R x y → R y x) →
      ∀ (a0 : α), (∀ i, Relation.ReflTransGen R a0 i) ↔ (∀ i j, Relation.ReflTransGen R i j) := by
    intro α R hsymm a0
    constructor
    · intro h i j
      have hi : Relation.ReflTransGen R i a0 := by
        have hinv := h i
        induction hinv with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih
      exact hi.trans (h j)
    · intro h i; exact h a0 i
  -- Establish the correspondence for a fixed rigid-motion family `M`
  have hM_iff : ∀ M : Fin inst.n → PlaneRigidMotion,
      IsConnectedAssembly (normalizeConn inst) (rigidMotionsToPlacement M) ↔
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ∧
      contactConnected (fun i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon) := by
    intro M
    let Q : (i : Fin inst.n) → ClosedPolygon (inst.pieces i).m := fun i =>
      orientedScaledClosedPoly hD (inst.pieces i)
    have hQ_spec : ∀ i : Fin inst.n,
        (∀ k, (Q i).vertex k = gaussianIntToPlane (orientedScaledVerts D (inst.pieces i) k)) ∧
        (Q i).carrier = ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier ∧
        Schoenflies.inside (Q i).carrier = ((inst.scale (D : ℚ) hDQ).pieces i).interior ∧
        IsCCW (Q i) := fun i =>
      orientedScaledClosedPoly_spec hD (inst.pieces i) (vert_den_dvd_commonDenom inst i)
    -- `InteriorDisjoint` equivalence
    have hdisj_iff : InteriorDisjoint (normalizeConn inst) (rigidMotionsToPlacement M) ↔
        ∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt := by
      constructor <;> intro h i j hij
      · rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
        change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                        ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior)
        rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1]
        have hTi := triangulateVerts_spec (inst.pieces i).m (Q i) (orientedScaledVerts D (inst.pieces i)) (hQ_spec i).1
        have hTj := triangulateVerts_spec (inst.pieces j).m (Q j) (orientedScaledVerts D (inst.pieces j)) (hQ_spec j).1
        exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _ hTi.2.2.2.1 hTi.2.2.2.2 hTj.2.2.2.1 hTj.2.2.2.2
          (M i) (M j)).mp (h i j hij)
      · have hTi := triangulateVerts_spec (inst.pieces i).m (Q i) (orientedScaledVerts D (inst.pieces i)) (hQ_spec i).1
        have hTj := triangulateVerts_spec (inst.pieces j).m (Q j) (orientedScaledVerts D (inst.pieces j)) (hQ_spec j).1
        have hd := h i j hij
        rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon] at hd
        change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                        ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior) at hd
        rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1] at hd
        exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _ hTi.2.2.2.1 hTi.2.2.2.2 hTj.2.2.2.1 hTj.2.2.2.2
          (M i) (M j)).mpr hd
    -- Given `InteriorDisjoint`, `PiecesInContact` ↔ `contactAdj`
    have hadj_iff : (∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) →
        ∀ i j : Fin inst.n,
          PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) i j ↔
          contactAdj (fun k =>
            (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon) i j := by
      intro hdisj i j
      constructor
      · rintro ⟨hij, e1, he1, e2, he2, hcont⟩
        refine ⟨hij, ?_⟩
        obtain ⟨p, q, hpq, hseg⟩ := edgesInContact_imp_shareSegment hcont
        refine ⟨p, q, hpq, hseg.trans ?_⟩
        have hsub1 : segment ℝ ((M i).apply (gaussianIntToPlane e1.a))
            ((M i).apply (gaussianIntToPlane e1.b)) ⊆
            ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
          simp only [normalizeConn, normalizePiece, mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he1
          obtain ⟨idx, rfl⟩ := he1
          rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
          dsimp only [RatSimplePolygon.toSimplePolygon]
          rw [← (hQ_spec i).2.1, ← (M i).image_segment]
          apply Set.image_mono
          rw [← (hQ_spec i).1 _, ← (hQ_spec i).1 _]
          exact ClosedPolygon.edge_subset_carrier
        have hsub2 : segment ℝ ((M j).apply (gaussianIntToPlane e2.a))
            ((M j).apply (gaussianIntToPlane e2.b)) ⊆
            ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).carrier := by
          simp only [normalizeConn, normalizePiece, mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he2
          obtain ⟨idx, rfl⟩ := he2
          rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
          dsimp only [RatSimplePolygon.toSimplePolygon]
          rw [← (hQ_spec j).2.1, ← (M j).image_segment]
          apply Set.image_mono
          rw [← (hQ_spec j).1 _, ← (hQ_spec j).1 _]
          exact ClosedPolygon.edge_subset_carrier
        exact Set.inter_subset_inter hsub1 hsub2
      · rintro ⟨hij, hshare⟩
        refine ⟨hij, ?_⟩
        have hdisjQ : Disjoint ((M i).mapSimplePolygon ⟨_, Q i⟩).polyInt
                               ((M j).mapSimplePolygon ⟨_, Q j⟩).polyInt := by
          have hd := hdisj i j hij
          rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon] at hd ⊢
          change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                          ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior) at hd
          rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1] at hd
          exact hd
        have hshareQ : ShareSegment ((M i).mapSimplePolygon ⟨_, Q i⟩)
                                    ((M j).mapSimplePolygon ⟨_, Q j⟩) := by
          obtain ⟨p, q, hpq, hseg⟩ := hshare
          refine ⟨p, q, hpq, ?_⟩
          have hc1 : ((M i).mapSimplePolygon ⟨_, Q i⟩).carrier =
              ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
            simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
              PlaneRigidMotion.carrier_mapClosedPolygon, (hQ_spec i).2.1]; rfl
          have hc2 : ((M j).mapSimplePolygon ⟨_, Q j⟩).carrier =
              ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).carrier := by
            simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
              PlaneRigidMotion.carrier_mapClosedPolygon, (hQ_spec j).2.1]; rfl
          rwa [hc1, hc2]
        exact shareSegment_imp_edgesInContact (Q i) (Q j)
          (orientedScaledVerts D (inst.pieces i)) (orientedScaledVerts D (inst.pieces j))
          (hQ_spec i).1 (hQ_spec j).1
          (orientedScaledVerts_ne_succ hD (inst.pieces i) (vert_den_dvd_commonDenom inst i))
          (orientedScaledVerts_ne_succ hD (inst.pieces j) (vert_den_dvd_commonDenom inst j))
          (hQ_spec i).2.2.2 (hQ_spec j).2.2.2 (M i) (M j) hdisjQ hshareQ
    unfold IsConnectedAssembly contactConnected
    constructor
    · rintro ⟨hd, hconn⟩
      have hd' := hdisj_iff.mp hd
      refine ⟨hd', ?_⟩
      let R := contactAdj (fun k => (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
      have heq : PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) = R := by
        funext i j; exact propext (hadj_iff hd' i j)
      have hconn' : ∀ i : Fin inst.n, Relation.ReflTransGen R ⟨0, inst.hn⟩ i := by
        rw [← heq]; exact hconn
      exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mp hconn'
    · rintro ⟨hd', hconn⟩
      refine ⟨hdisj_iff.mpr hd', ?_⟩
      let R := contactAdj (fun k => (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
      have heq : PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) = R := by
        funext i j; exact propext (hadj_iff hd' i j)
      change ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M)) ⟨0, inst.hn⟩ i
      rw [heq]
      exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mpr hconn
  constructor
  · rintro ⟨pl, hpl⟩
    have heq : rigidMotionsToPlacement (placementToRigidMotions (n := inst.n) pl) = pl :=
      rigidMotionsToPlacement_placementToRigidMotions pl
    refine ⟨placementToRigidMotions (n := inst.n) pl, (hM_iff (placementToRigidMotions (n := inst.n) pl)).mp ?_⟩
    exact heq.symm ▸ hpl
  · rintro ⟨M, hM⟩
    exact ⟨rigidMotionsToPlacement M, (hM_iff M).mpr hM⟩

/-- **Polynomial Output-Size Bound**: `normalizeConn` increases bit-size at most quadratically. -/
theorem normalizeConn_size_bound :
    ∃ C d : ℕ, ∀ inst : ConnInstance,
      Sized.bitSize (normalizeConn inst) ≤ C * (Sized.bitSize inst + 1) ^ d := by
  refine ⟨30, 2, fun inst => ?_⟩
  set S := Sized.bitSize inst
  set D := commonDenom inst
  have hD_le : natBitLen D ≤ 1 + 2 * S := natBitLen_commonDenom_le inst
  -- Bound every scaled vertex bit-length by `5 * S + 2`
  have hvert_le : ∀ (i : Fin inst.n) (k : ZMod ((inst.pieces i).m + 3)),
      gaussianIntBitLen (orientedScaledVerts D (inst.pieces i) k) ≤ 5 * S + 2 := by
    intro i k
    have hraw : ∀ j : ZMod ((inst.pieces i).m + 3),
        gaussianIntBitLen (scaledVerts D (inst.pieces i) j) ≤ 5 * S + 2 := by
      intro j
      haveI : NeZero ((inst.pieces i).m + 3) := ⟨Nat.succ_ne_zero _⟩
      have h1 := gaussianIntBitLen_scalePtToGaussian_le D ((inst.pieces i).verts j)
      have hterm : ratBitLen ((inst.pieces i).verts j).1 + ratBitLen ((inst.pieces i).verts j).2 ≤
          Sized.bitSize (inst.pieces i) := by
        let idx : Fin ((inst.pieces i).m + 3) := ⟨j.val, j.val_lt⟩
        have hcast : ((idx.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = j := ZMod.natCast_zmod_val j
        have hmem : idx ∈ (Finset.univ : Finset (Fin ((inst.pieces i).m + 3))) := Finset.mem_univ idx
        have hle := Finset.single_le_sum (f := fun t : Fin ((inst.pieces i).m + 3) =>
          ratBitLen ((inst.pieces i).verts (t.1 : ZMod ((inst.pieces i).m + 3))).1 +
          ratBitLen ((inst.pieces i).verts (t.1 : ZMod ((inst.pieces i).m + 3))).2)
          (fun _ _ => Nat.zero_le _) hmem
        rw [hcast] at hle
        change _ ≤ ((inst.pieces i).m + 3) + _
        omega
      have hpiece_le : Sized.bitSize (inst.pieces i) ≤ S := by
        have hle := Finset.single_le_sum (f := fun j : Fin inst.n => Sized.bitSize (inst.pieces j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change Sized.bitSize (inst.pieces i) ≤ inst.n + _
        omega
      dsimp only [scaledVerts]
      omega
    unfold orientedScaledVerts
    split_ifs
    · exact hraw k
    · exact hraw (-k)
  -- Helper: bound `List.sum` of a mapped list when every element is `≤ B`
  have hlist_sum_le : ∀ {α : Type} (l : List α) (f : α → ℕ) (B : ℕ),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro α l f B hB
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
      omega
  -- Bound each normalized piece `i`
  have hpiece_bound : ∀ i : Fin inst.n,
      normalizedPolygonBitLen (normalizePiece inst i) ≤
        ((inst.pieces i).m + 3) * (25 * S + 15) := by
    intro i
    set P := inst.pieces i
    set B := 5 * S + 2
    obtain ⟨hv, -, -, -⟩ :=
      orientedScaledClosedPoly_spec (commonDenom_pos inst) P (vert_den_dvd_commonDenom inst i)
    have hT := triangulateVerts_spec P.m (orientedScaledClosedPoly (commonDenom_pos inst) P)
      (orientedScaledVerts D P) hv
    have hedges_len : (normalizePiece inst i).edges.length = P.m + 3 := by
      simp [normalizePiece, mkPolyEdges, P]
    have htris_len : (normalizePiece inst i).triangles.length ≤ P.m + 1 := by
      simpa [normalizePiece, P, D] using hT.2.1
    have hedges_sum : ((normalizePiece inst i).edges.map intEdgeBitLen).sum ≤
        (P.m + 3) * (2 * B) := by
      rw [← hedges_len]
      refine hlist_sum_le _ _ _ fun e he => ?_
      simp only [normalizePiece, mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨idx, rfl⟩ := he
      simp only [intEdgeBitLen]
      have h1 := hvert_le i (idx.1 : ZMod (P.m + 3))
      have h2 := hvert_le i ((idx.1 : ZMod (P.m + 3)) + 1)
      dsimp only [D, P] at h1 h2 ⊢
      omega
    have htris_sum : ((normalizePiece inst i).triangles.map intTriangleBitLen).sum ≤
        (P.m + 1) * (3 * B) := by
      have h1 : ((normalizePiece inst i).triangles.map intTriangleBitLen).sum ≤
          (normalizePiece inst i).triangles.length * (3 * B) := by
        refine hlist_sum_le _ _ _ fun Δ hΔ => ?_
        obtain ⟨k0, hk0⟩ := hT.2.2.1 Δ hΔ 0
        obtain ⟨k1, hk1⟩ := hT.2.2.1 Δ hΔ 1
        obtain ⟨k2, hk2⟩ := hT.2.2.1 Δ hΔ 2
        simp only [intTriangleBitLen]
        rw [hk0, hk1, hk2]
        have h0 := hvert_le i k0
        have h1' := hvert_le i k1
        have h2 := hvert_le i k2
        dsimp only [D, P] at h0 h1' h2 ⊢
        omega
      exact le_trans h1 (Nat.mul_le_mul_right (3 * B) htris_len)
    unfold normalizedPolygonBitLen
    rw [hedges_len]
    have h1 : (P.m + 1) * (3 * B) ≤ (P.m + 3) * (3 * B) := Nat.mul_le_mul_right _ (by omega)
    have h2 : P.m + 1 ≤ P.m + 3 := by omega
    have h3 : 1 + (P.m + 3) + (P.m + 3) + (P.m + 3) * (2 * B) + (P.m + 3) * (3 * B) ≤
        (P.m + 3) * (25 * S + 15) := by
      dsimp only [B]; nlinarith only
    omega
  -- Sum over all pieces `i : Fin inst.n`
  have hsum_m : ∑ i : Fin inst.n, ((inst.pieces i).m + 3) ≤ S := by
    calc ∑ i : Fin inst.n, ((inst.pieces i).m + 3)
        ≤ ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          change (inst.pieces i).m + 3 ≤ ((inst.pieces i).m + 3) + _
          omega
      _ ≤ S := by
          change _ ≤ inst.n + _
          omega
  have hn_le : inst.n ≤ S := by
    change inst.n ≤ inst.n + _
    omega
  change 1 + inst.n + ∑ i : Fin inst.n, normalizedPolygonBitLen (normalizePiece inst i) ≤
    30 * (S + 1) ^ 2
  have hsum_bound : ∑ i : Fin inst.n, normalizedPolygonBitLen (normalizePiece inst i) ≤
      S * (25 * S + 15) := by
    calc ∑ i : Fin inst.n, normalizedPolygonBitLen (normalizePiece inst i)
        ≤ ∑ i : Fin inst.n, ((inst.pieces i).m + 3) * (25 * S + 15) :=
          Finset.sum_le_sum fun i _ => hpiece_bound i
      _ = (∑ i : Fin inst.n, ((inst.pieces i).m + 3)) * (25 * S + 15) := by
          rw [Finset.sum_mul]
      _ ≤ S * (25 * S + 15) := Nat.mul_le_mul_right _ hsum_m
  nlinarith only [hn_le, hsum_bound]

end ConnLean
