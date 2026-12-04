import ConnLean.Variants.LowerInstance

/-!
# Soundness of `pairedWordToConn` and `pairedWordToConnEta` under `CONNRefl` (`ConnLean.Variants.ReflLower`)

Proves Lemma 58 (reflection elimination) and soundness under general planar isometries (`CONNRefl`,
rigid motions plus optional reflection) for any `CardSpec` family matching `cardSpecOfPiece` up to
the terminal piece's `rightProbeX` (`CardFamilySpec`):

1. `pairedWordToConn_refl_sound : CONNRefl.Accepted (pairedWordToConn W hW) → W.Accepted W.height`
2. `pairedWordToConnEta_refl_sound : CONNRefl.Accepted (pairedWordToConnEta W hW) → W.Accepted W.height`
3. `pairedWordToConnEta_sound : CONN.Accepted (pairedWordToConnEta W hW) → W.Accepted W.height`
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## 1. `PlaneIsometry` & Reflection Geometry Helpers -/

/-- Reflection across the y-axis: `(x, y) ↦ (-x, y)`. -/
def planeReflectX (x : Plane) : Plane :=
  Plane.mk (-x 0) (x 1)

@[simp] lemma planeReflectX_zero (x : Plane) : planeReflectX x 0 = -x 0 := rfl

@[simp] lemma planeReflectX_one (x : Plane) : planeReflectX x 1 = x 1 := rfl

@[simp] lemma planeReflectX_c2p (x y : ℝ) : planeReflectX (c2p ⟨x, y⟩) = c2p ⟨-x, y⟩ := by
  ext k; fin_cases k <;> simp [planeReflectX, c2p]

/-- Conditional x-reflection. -/
def condReflectX (b : Bool) (x : Plane) : Plane :=
  if b then planeReflectX x else x

@[simp] lemma condReflectX_false (x : Plane) : condReflectX false x = x := rfl
@[simp] lemma condReflectX_true (x : Plane) : condReflectX true x = planeReflectX x := rfl

@[simp] lemma condReflectX_involutive (b : Bool) (x : Plane) :
    condReflectX b (condReflectX b x) = x := by
  cases b <;> simp [planeReflectX]
  ext k; fin_cases k <;> simp

/-- Rotation by `π`: `(x, y) ↦ (-x, -y)`. -/
def rotPi : PlaneRigidMotion where
  rot := Plane.mk (-1) 0
  rot_unit := by simp
  trans := 0

lemma rotPi_apply_planeReflectX (x : Plane) :
    rotPi.apply (planeReflectX x) = planeReflectY x := by
  ext k
  fin_cases k <;> simp [rotPi, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply,
    planeReflectX, planeReflectY]

/-- Effective proper rigid motion associated to a `PlaneIsometry`:
if `M.refl = true`, compose `M.motion` with rotation by `π` so that
`M.apply x = M.effMotion.apply (condReflectX M.refl x)`. -/
def PlaneIsometry.effMotion (M : PlaneIsometry) : PlaneRigidMotion :=
  if M.refl then M.motion.comp rotPi else M.motion

lemma PlaneIsometry.apply_eq_effMotion (M : PlaneIsometry) (x : Plane) :
    M.apply x = M.effMotion.apply (condReflectX M.refl x) := by
  cases h : M.refl
  · simp [PlaneIsometry.apply, PlaneIsometry.effMotion, h]
  · simp [PlaneIsometry.apply, PlaneIsometry.effMotion, h, PlaneRigidMotion.comp_apply,
      rotPi_apply_planeReflectX]

lemma PlaneIsometry.effMotion_apply (M : PlaneIsometry) (x : Plane) :
    M.effMotion.apply x = M.apply (condReflectX M.refl x) := by
  rw [M.apply_eq_effMotion, condReflectX_involutive]

private lemma PlaneRigidMotion.conjReflectY_comp (R₁ R₂ : PlaneRigidMotion) :
    R₁.conjReflectY.comp R₂.conjReflectY = (R₁.comp R₂).conjReflectY := by
  unfold PlaneRigidMotion.comp PlaneRigidMotion.conjReflectY
  congr 1
  · ext k; fin_cases k <;> (simp; try ring)
  · ext k; fin_cases k <;> (simp [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, planeReflectY]; try ring)

private lemma PlaneRigidMotion.conjReflectY_id :
    PlaneRigidMotion.id.conjReflectY = PlaneRigidMotion.id := by
  unfold PlaneRigidMotion.id PlaneRigidMotion.conjReflectY
  congr 1
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp [planeReflectY]

lemma PlaneIsometry.inv_comp_self (M : PlaneIsometry) :
    M.inv.comp M = ⟨false, PlaneRigidMotion.id⟩ := by
  have hmid : M.motion.inv.comp M.motion = PlaneRigidMotion.id := by
    have h1 := congrArg Forcing.RigidMotion.toPlaneRigid (PlaneRigidMotion.inv_comp_self M.motion)
    rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid] at h1
    rw [h1]
    unfold Forcing.RigidMotion.toPlaneRigid PlaneRigidMotion.id
    congr 1
    ext k; fin_cases k <;> simp [c2p]
  cases h : M.refl
  · simp [PlaneIsometry.inv, PlaneIsometry.comp, h, hmid]
  · have hm : M.motion.inv.conjReflectY.comp M.motion.conjReflectY = PlaneRigidMotion.id := by
      rw [PlaneRigidMotion.conjReflectY_comp, hmid, PlaneRigidMotion.conjReflectY_id]
    simp [PlaneIsometry.inv, PlaneIsometry.comp, h, hm]

lemma PlaneIsometry.image_segment (M : PlaneIsometry) (a b : Plane) :
    M.apply '' segment ℝ a b = segment ℝ (M.apply a) (M.apply b) := by
  cases h : M.refl
  · simp [PlaneIsometry.apply, h, M.motion.image_segment]
  · simp only [PlaneIsometry.apply, h, planeCondReflect_true]
    change (M.motion.apply ∘ planeReflectY) '' segment ℝ a b =
      segment ℝ (M.motion.apply (planeReflectY a)) (M.motion.apply (planeReflectY b))
    rw [Set.image_comp, image_planeReflectY_segment, M.motion.image_segment]

lemma PlaneIsometry.mapSimplePolygon_eq_of_refl_false (M : PlaneIsometry) (h : M.refl = false)
    (P : SimplePolygon) :
    M.mapSimplePolygon P = M.motion.mapSimplePolygon P := by
  simp [PlaneIsometry.mapSimplePolygon, h]

lemma PlaneIsometry.mapSimplePolygon_eq_of_refl_true (M : PlaneIsometry) (h : M.refl = true)
    (P : SimplePolygon) :
    M.mapSimplePolygon P = M.motion.mapSimplePolygon ⟨P.m, PlaneIsometry.reflectClosedPolygon P.poly⟩ := by
  simp [PlaneIsometry.mapSimplePolygon, h]

lemma PlaneIsometry.mapSimplePolygon_id_refl_false (P : SimplePolygon) :
    (⟨false, PlaneRigidMotion.id⟩ : PlaneIsometry).mapSimplePolygon P = P := by
  rw [PlaneIsometry.mapSimplePolygon_eq_of_refl_false _ rfl]
  exact mapSimplePolygon_id_eq P

lemma PlaneIsometry.mapSimplePolygon_comp (M₁ M₂ : PlaneIsometry) (P : SimplePolygon) :
    (M₁.comp M₂).mapSimplePolygon P = M₁.mapSimplePolygon (M₂.mapSimplePolygon P) := by
  cases P with
  | mk m poly =>
    cases poly with
    | mk v hv1 hv2 hv3 =>
      cases h1 : M₁.refl <;> cases h2 : M₂.refl
      · rw [PlaneIsometry.mapSimplePolygon_eq_of_refl_false _ (by simp [PlaneIsometry.comp, h1, h2]),
          PlaneIsometry.mapSimplePolygon_eq_of_refl_false M₂ h2,
          PlaneIsometry.mapSimplePolygon_eq_of_refl_false M₁ h1]
        simp only [PlaneIsometry.comp, h1, h2, Bool.false_eq_true, ↓reduceIte,
          PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon]
        congr 1; congr 1; funext i; exact M₁.motion.comp_apply M₂.motion (v i)
      · rw [PlaneIsometry.mapSimplePolygon_eq_of_refl_true _ (by simp [PlaneIsometry.comp, h1, h2]),
          PlaneIsometry.mapSimplePolygon_eq_of_refl_true M₂ h2,
          PlaneIsometry.mapSimplePolygon_eq_of_refl_false M₁ h1]
        simp only [PlaneIsometry.comp, h1, h2, Bool.false_eq_true, ↓reduceIte,
          PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
          PlaneIsometry.reflectClosedPolygon]
        congr 1; congr 1; funext i; exact M₁.motion.comp_apply M₂.motion (planeReflectY (v i))
      · rw [PlaneIsometry.mapSimplePolygon_eq_of_refl_true _ (by simp [PlaneIsometry.comp, h1, h2]),
          PlaneIsometry.mapSimplePolygon_eq_of_refl_false M₂ h2,
          PlaneIsometry.mapSimplePolygon_eq_of_refl_true M₁ h1]
        simp only [PlaneIsometry.comp, h1, h2, ↓reduceIte,
          PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
          PlaneIsometry.reflectClosedPolygon]
        congr 1; congr 1; funext i
        rw [M₁.motion.comp_apply, M₂.motion.planeReflectY_apply]
      · rw [PlaneIsometry.mapSimplePolygon_eq_of_refl_false _ (by simp [PlaneIsometry.comp, h1, h2]),
          PlaneIsometry.mapSimplePolygon_eq_of_refl_true M₂ h2,
          PlaneIsometry.mapSimplePolygon_eq_of_refl_true M₁ h1]
        simp only [PlaneIsometry.comp, h1, h2, ↓reduceIte,
          PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
          PlaneIsometry.reflectClosedPolygon]
        congr 1; congr 1; funext i
        rw [M₁.motion.comp_apply, M₂.motion.planeReflectY_apply, planeReflectY_involutive]

lemma PlaneIsometry.shareSegment_map (M : PlaneIsometry) {P Q : SimplePolygon}
    (h : ShareSegment P Q) : ShareSegment (M.mapSimplePolygon P) (M.mapSimplePolygon Q) := by
  obtain ⟨a, b, hab, hsub⟩ := h
  refine ⟨M.apply a, M.apply b, fun heq => hab (M.isometry.injective heq), ?_⟩
  rw [← M.image_segment]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hp, hq⟩ := hsub hx
  rw [M.carrier_mapSimplePolygon, M.carrier_mapSimplePolygon]
  exact ⟨⟨x, hp, rfl⟩, ⟨x, hq, rfl⟩⟩

lemma EdgeHasInwardDisk.reflectY {I : Set Plane} {v₁ v₂ x : Plane}
    (h : EdgeHasInwardDisk I v₁ v₂ x) :
    EdgeHasInwardDisk (planeReflectY '' I) (planeReflectY v₁) (planeReflectY v₂) (planeReflectY x) := by
  rcases h with ⟨ν, t, hν, ht, horth, hνt, τ, hτ, hball⟩
  have href_inner : ∀ u v : Plane, inner ℝ (planeReflectY u) (planeReflectY v) = inner ℝ u v :=
    fun u v => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        planeReflectY_zero, planeReflectY_one]
      ring
  refine ⟨planeReflectY ν, planeReflectY t,
    by rw [norm_planeReflectY, hν], by rw [norm_planeReflectY, ht],
    by rw [← planeReflectY_sub, href_inner]; exact horth,
    by rw [href_inner]; exact hνt, τ, hτ, ?_⟩
  intro y hy
  rw [Metric.mem_ball] at hy
  refine ⟨planeReflectY y, hball ?_, planeReflectY_involutive y⟩
  rw [Metric.mem_ball]
  have hcenter : planeReflectY (x + (1 / 10000 : ℝ) • ν + τ • t) =
      planeReflectY x + (1 / 10000 : ℝ) • planeReflectY ν + τ • planeReflectY t := by
    rw [planeReflectY_add, planeReflectY_add, planeReflectY_smul, planeReflectY_smul]
  rw [← isometry_planeReflectY.dist_eq, planeReflectY_involutive, hcenter]
  exact hy

lemma EdgeHasInwardDisk.mapIso (M : PlaneIsometry) {I : Set Plane} {v₁ v₂ x : Plane}
    (h : EdgeHasInwardDisk I v₁ v₂ x) :
    EdgeHasInwardDisk (M.apply '' I) (M.apply v₁) (M.apply v₂) (M.apply x) := by
  cases hm : M.refl
  · simpa [PlaneIsometry.apply, hm] using h.map M.motion
  · have h1 := h.reflectY.map M.motion
    simpa [PlaneIsometry.apply, hm, Set.image_image] using h1

/-- Reflection `d ↦ -d (mod π)` on the 6 base edge-direction indices. -/
def negDir : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1

lemma edgeParallel_reflectX {v₁ v₂ : Plane} {φ : ℝ} (h : EdgeParallel v₁ v₂ φ) :
    EdgeParallel (planeReflectX v₁) (planeReflectX v₂) (-φ) := by
  unfold EdgeParallel at h ⊢
  have h1 : (p2c (planeReflectX v₂ - planeReflectX v₁) * Complex.exp (-(↑(-φ) * Complex.I))).im =
      (p2c (v₂ - v₁) * Complex.exp (-(↑φ * Complex.I))).im := by
    simp only [Complex.mul_im, Complex.exp_neg, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, div_one, Real.cos_neg, Real.sin_neg, p2c,
      planeReflectX]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h1, h]

lemma edgeParallel_sub_baseDir {u₁ u₂ : Plane} {α : ℝ} (d : Fin 6) {δ : ℝ}
    (h : EdgeParallel u₁ u₂ (α - baseDir d + δ)) :
    EdgeParallel u₁ u₂ (α + baseDir (negDir d) + δ) := by
  fin_cases d
  · simpa [negDir, baseDir] using h
  · simpa [negDir, baseDir, sub_eq_add_neg] using h
  · simpa [negDir, baseDir, sub_eq_add_neg] using h
  · have hpi := edgeParallel_add_pi h
    have heq : α - baseDir (3 : Fin 6) + δ + Real.pi = α + baseDir (negDir (3 : Fin 6)) + δ := by
      simp [negDir, baseDir]; ring
    change EdgeParallel u₁ u₂ (α + baseDir (negDir (3 : Fin 6)) + δ)
    rwa [← heq]
  · simpa [negDir, baseDir, sub_eq_add_neg] using h
  · simpa [negDir, baseDir, sub_eq_add_neg] using h

/-! ## 2. Parameterized Card Family & Step A (Normalization + Exterior Confinement) -/

/-- Uniform specification for a `CardSpec` family agreeing with `cardSpecOfPiece W` everywhere
except possibly `rightProbeX` at `.terminal`. Both `cardSpecOfPiece W` and `cardSpecOfPieceEta W`
satisfy this predicate. -/
structure CardFamilySpec (W : PairedReturnWord) (cs : Forcing.PieceId W → CardSpec) : Prop where
  valid : ∀ p, p ≠ .frame → ValidCardSpec (cs p)
  g_eq : ∀ p, p ≠ .frame → (cs p).g = (cardSpecOfPiece W p).g
  M_eq : ∀ p, p ≠ .frame → (cs p).M = halfSlabCount W
  inPorts_eq : ∀ p, p ≠ .frame → (cs p).inPorts = (cardSpecOfPiece W p).inPorts
  outPorts_eq : ∀ p, p ≠ .frame → (cs p).outPorts = (cardSpecOfPiece W p).outPorts
  leftProbes_eq : ∀ p, p ≠ .frame → (cs p).leftProbes = (cardSpecOfPiece W p).leftProbes
  rightProbes_eq : ∀ p, p ≠ .frame → (cs p).rightProbes = (cardSpecOfPiece W p).rightProbes

lemma cardSpecOfPiece_cardFamilySpec (W : PairedReturnWord) (hW : PairedDataSetting W) :
    CardFamilySpec W (cardSpecOfPiece W) where
  valid := validCardSpec_ofPiece W hW
  g_eq _ _ := rfl
  M_eq p hp := by
    cases p with
    | frame => exact absurd rfl hp
    | card _ _ => rfl
    | turn => rfl
    | terminal => rfl
  inPorts_eq _ _ := rfl
  outPorts_eq _ _ := rfl
  leftProbes_eq _ _ := rfl
  rightProbes_eq _ _ := rfl

lemma cardSpecOfPieceEta_cardFamilySpec (W : PairedReturnWord) (hW : PairedDataSetting W) :
    CardFamilySpec W (cardSpecOfPieceEta W) where
  valid := validCardSpec_ofPieceEta W hW
  g_eq p _ := cardSpecOfPieceEta_g W p
  M_eq p hp := by
    rw [cardSpecOfPieceEta_M]
    cases p with
    | frame => exact absurd rfl hp
    | card _ _ => rfl
    | turn => rfl
    | terminal => rfl
  inPorts_eq p _ := cardSpecOfPieceEta_inPorts W p
  outPorts_eq p _ := cardSpecOfPieceEta_outPorts W p
  leftProbes_eq p _ := cardSpecOfPieceEta_leftProbes W p
  rightProbes_eq p _ := cardSpecOfPieceEta_rightProbes W p

/-- `SimplePolygon` of piece `p` in a `CardFamilySpec`. -/
noncomputable def piecePoly (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (p : Forcing.PieceId W) : SimplePolygon :=
  if h : p = .frame then (framePoly W hW).toSimplePolygon
  else cardPolySimple (cs p) (hcs.valid p h)

private lemma cardPoly_diam_lt_8H_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) {x y : Plane}
    (hx : x ∈ (piecePoly W hW cs hcs p).polyRegion)
    (hy : y ∈ (piecePoly W hW cs hcs p).polyRegion) :
    ‖x - y‖ < 8 * (heightNat W : ℝ) := by
  have hS := hcs.valid p hp
  have hpoly : piecePoly W hW cs hcs p = cardPolySimple (cs p) hS := by
    unfold piecePoly; rw [dif_neg hp]
  rw [hpoly] at hx hy
  have hxy := (cardPoly_xy_bounds hS).1
  have hx' := hxy x hx; have hy' := hxy y hy
  have hM_eq : (8000 * (cs p).M : ℝ) = (heightNat W : ℝ) := by
    rw [hcs.M_eq p hp]
    exact_mod_cast (heightNat_eq_8000_mul_halfSlabCount W).symm
  have hxMin_ge : (-3211 : ℝ) ≤ (if (cs p).leftProbes.isEmpty then -3003 else -3211) := by
    split_ifs <;> norm_num
  have hxMax_le : (if (cs p).rightProbes.isEmpty then (3003 : ℝ) else ((cs p).rightProbeX : ℝ)) ≤ 3210 := by
    have hXr : ((cs p).rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hS.rightProbeX_bounds.2
    split_ifs <;> linarith only [hXr]
  have hH_ge : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  have hdx : |x 0 - y 0| ≤ 6421 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2.1, hy'.1, hy'.2.1, hxMin_ge, hxMax_le]
  have hdy : |x 1 - y 1| ≤ (heightNat W : ℝ) + 39 := by
    rw [abs_le]; constructor <;> linarith only [hx'.2.2.1, hx'.2.2.2, hy'.2.2.1, hy'.2.2.2, hM_eq]
  have hsq : ‖x - y‖ ^ 2 < (8 * (heightNat W : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs]
    have h1 : |x 0 - y 0| ^ 2 ≤ 6421 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have h2 : |x 1 - y 1| ^ 2 ≤ ((heightNat W : ℝ) + 39) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdy 2
    nlinarith only [h1, h2, hH_ge]
  nlinarith only [hsq, norm_nonneg (x - y), hH_ge]

private lemma cardPoly_placed_inward_disk_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : PlaneIsometry) (p : Forcing.PieceId W) (hp : p ≠ .frame)
    (i : ZMod ((M.mapSimplePolygon (piecePoly W hW cs hcs p)).m + 3)) {x : Plane}
    (hx : x ∈ segment ℝ ((M.mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                        ((M.mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1))) :
    EdgeHasInwardDisk (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
      ((M.mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
      ((M.mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1)) x := by
  have hS := hcs.valid p hp
  have hpoly : piecePoly W hW cs hcs p = cardPolySimple (cs p) hS := by
    unfold piecePoly; rw [dif_neg hp]
  let Q := cardPolySimple (cs p) hS
  revert i hx
  rw [hpoly, M.polyInt_mapSimplePolygon]
  intro i hx
  cases hrefl : M.refl
  · revert i hx
    rw [M.mapSimplePolygon_eq_of_refl_false hrefl Q]
    intro i hx
    have hv : ∀ k : ZMod ((M.motion.mapSimplePolygon Q).m + 3),
        (M.motion.mapSimplePolygon Q).poly.vertex k = M.apply (Q.poly.vertex k) := fun k => by
      simp [PlaneIsometry.apply, hrefl, PlaneRigidMotion.mapSimplePolygon,
        PlaneRigidMotion.mapClosedPolygon]
    rw [hv i, hv (i + 1)] at hx ⊢
    rw [← M.image_segment] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    let i' : ZMod (Q.m + 3) := i
    exact (cardPoly_edge_inward_disk_rho hS i' hy).mapIso M
  · revert i hx
    rw [M.mapSimplePolygon_eq_of_refl_true hrefl Q]
    intro i hx
    have hv : ∀ k : ZMod ((M.motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).m + 3),
        (M.motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).poly.vertex k =
          M.apply (Q.poly.vertex k) := fun k => by
      simp [PlaneIsometry.apply, hrefl, PlaneRigidMotion.mapSimplePolygon,
        PlaneRigidMotion.mapClosedPolygon, PlaneIsometry.reflectClosedPolygon]
    rw [hv i, hv (i + 1)] at hx ⊢
    rw [← M.image_segment] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    let i' : ZMod (Q.m + 3) := i
    exact (cardPoly_edge_inward_disk_rho hS i' hy).mapIso M

private lemma near_frame_of_shareSegment_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : PlaneIsometry} {p : Forcing.PieceId W} (hp : p ≠ .frame)
    (hd_p : Disjoint (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt (framePoly W hW).interior)
    (hsh : ShareSegment (M.mapSimplePolygon (piecePoly W hW cs hcs p)) (framePoly W hW).toSimplePolygon) :
    ∃ a ∈ (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion,
      ‖a - c2p gearCenterQ.toComplex‖ < 2 * (W.pieceCount : ℝ) * (heightNat W : ℝ) := by
  let P_real : ℝ := (W.pieceCount : ℝ)
  let H_real : ℝ := (heightNat W : ℝ)
  have hP_ge : (4 : ℝ) ≤ P_real := by dsimp [P_real]; exact_mod_cast Forcing.pieceCount_ge_four W
  have hH_ge : (8000 : ℝ) ≤ H_real := by rw [show H_real = W.height from heightNat_cast W]; exact Forcing.height_ge_8000 W
  obtain ⟨i, j, a, b, hab, hseg⟩ := shareSegment_exists_edge_pair hsh
  obtain ⟨k_ch, hj_eq, hj1_eq⟩ := frame_contact_chamber_edge W hW hd_p
    (fun i' x' hx' => cardPoly_placed_inward_disk_iso W hW cs hcs M p hp i' hx') hab hseg
  have ha_F : a ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k_ch.1, by omega⟩).toComplex)
                            (c2p (frameChamberVertsQ W ⟨k_ch.1 + 1, by omega⟩).toComplex) := by
    rw [← hj_eq, ← hj1_eq]; exact (hseg (left_mem_segment ℝ a b)).2
  have ha_P : a ∈ (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion := by
    apply SimplePolygon.carrier_subset_polyRegion
    rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion]
    exact ⟨i, (hseg (left_mem_segment ℝ a b)).1⟩
  have hb1 := frameChamberVerts_box W ⟨k_ch.1, by omega⟩
  have hb2 := frameChamberVerts_box W ⟨k_ch.1 + 1, by omega⟩
  have ha_box : -3210 ≤ a 0 ∧ a 0 ≤ 3210 ∧ -21 ≤ a 1 ∧ a 1 ≤ P_real * H_real + 21 := by
    rw [segment_eq_image] at ha_F; rcases ha_F with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hPH : ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) = P_real * H_real := by
      dsimp [P_real, H_real, PairedReturnWord.pieceCount]
    rw [hPH] at hb1 hb2
    have hc0 : ∀ z : ℂ, (c2p z) 0 = z.re := fun _ => rfl
    have hc1 : ∀ z : ℂ, (c2p z) 1 = z.im := fun _ => rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1]
    exact ⟨by nlinarith only [hs0, hs1, hb1.1, hb2.1], by nlinarith only [hs0, hs1, hb1.2.1, hb2.2.1],
           by nlinarith only [hs0, hs1, hb1.2.2.1, hb2.2.2.1], by nlinarith only [hs0, hs1, hb1.2.2.2, hb2.2.2.2]⟩
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by dsimp [gearCenterQ]; change ((0 : ℚ) : ℝ) = 0; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by dsimp [gearCenterQ]; change ((-41 / 2 : ℚ) : ℝ) = _; norm_num
  refine ⟨a, ha_P, ?_⟩
  have hsq : ‖a - c2p gearCenterQ.toComplex‖ ^ 2 < (2 * P_real * H_real) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, PiLp.sub_apply, hC0, hC1, Real.norm_eq_abs, sq_abs]
    have h0 : (a 0 - 0) ^ 2 ≤ 3210 ^ 2 := by nlinarith only [ha_box.1, ha_box.2.1]
    have h1 : (a 1 - -41 / 2) ^ 2 ≤ (P_real * H_real + 42) ^ 2 := by
      have hPH_nn : 0 ≤ P_real * H_real := by nlinarith only [hP_ge, hH_ge]
      nlinarith only [ha_box.2.2.1, ha_box.2.2.2, hPH_nn]
    have hPH_ge : 32000 ≤ P_real * H_real := by nlinarith only [hP_ge, hH_ge]
    nlinarith only [h0, h1, hPH_ge]
  have h2PH : 0 ≤ 2 * P_real * H_real := by nlinarith only [hP_ge, hH_ge]
  nlinarith only [hsq, norm_nonneg (a - c2p gearCenterQ.toComplex), h2PH]

/-- Exterior confinement under `PlaneIsometry`: every movable piece lies inside
`frameClosedChamber W ∪ frameClosedSlit`. -/
private lemma all_pieces_inside_chamber_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : Forcing.PieceId W → PlaneIsometry)
    (hM_frame : M .frame = ⟨false, PlaneRigidMotion.id⟩)
    (hdisj : ∀ p q : Forcing.PieceId W, p ≠ q →
      Disjoint ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
               ((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt)
    (hconn : ∀ p : Forcing.PieceId W,
      Relation.ReflTransGen
        (fun u v => u ≠ v ∧
          ShareSegment ((M u).mapSimplePolygon (piecePoly W hW cs hcs u))
                       ((M v).mapSimplePolygon (piecePoly W hW cs hcs v)))
        .frame p) :
    ∀ p : Forcing.PieceId W, p ≠ .frame →
      ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
        frameClosedChamber W ∪ frameClosedSlit := by
  let placed : Forcing.PieceId W → SimplePolygon :=
    fun p => (M p).mapSimplePolygon (piecePoly W hW cs hcs p)
  have hplaced_frame : placed .frame = (framePoly W hW).toSimplePolygon := by
    dsimp [placed]; rw [hM_frame]; unfold piecePoly; rw [dif_pos rfl]
    exact PlaneIsometry.mapSimplePolygon_id_refl_false _
  let C := c2p gearCenterQ.toComplex
  let P_real : ℝ := (W.pieceCount : ℝ)
  let H_real : ℝ := (heightNat W : ℝ)
  have hH_eq : H_real = W.height := heightNat_cast W
  have hP_ge : (4 : ℝ) ≤ P_real := by dsimp [P_real]; exact_mod_cast Forcing.pieceCount_ge_four W
  have hH_ge : (8000 : ℝ) ≤ H_real := by rw [hH_eq]; exact Forcing.height_ge_8000 W
  have hR_eq : (gearRadiusNat W : ℝ) = 16 * P_real * H_real := by
    dsimp [gearRadiusNat, P_real, H_real, PairedReturnWord.pieceCount]; push_cast; ring
  have hnear_frame : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ShareSegment (placed p) (placed .frame) →
      ∃ a ∈ (placed p).polyRegion, ‖a - C‖ < 2 * P_real * H_real := by
    intro p hp hsh
    rw [hplaced_frame] at hsh
    have hd_p : Disjoint (placed p).polyInt (framePoly W hW).interior := by
      have h1 := hdisj p .frame hp
      rwa [show ((M .frame).mapSimplePolygon (piecePoly W hW cs hcs .frame)) =
          (framePoly W hW).toSimplePolygon from hplaced_frame] at h1
    exact near_frame_of_shareSegment_iso W hW cs hcs hp hd_p hsh
  have hdiam : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ∀ x y, x ∈ (placed p).polyRegion → y ∈ (placed p).polyRegion → ‖x - y‖ < 8 * H_real := by
    intro p hp x y hx hy
    rw [PlaneIsometry.polyRegion_mapSimplePolygon] at hx hy
    rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
    rw [← dist_eq_norm, (M p).isometry.dist_eq, dist_eq_norm]
    exact cardPoly_diam_lt_8H_family W hW cs hcs p hp hx' hy'
  classical
  let adj : Forcing.PieceId W → Forcing.PieceId W → Prop := fun u v =>
    u ≠ v ∧ ShareSegment (placed u) (placed v)
  let B : ℕ → Finset (Forcing.PieceId W) :=
    Nat.rec {.frame} (fun _ S => S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, adj u v))
  have hB_mono : ∀ k, B k ⊆ B (k + 1) := fun k => Finset.subset_union_left
  have hB0_frame : .frame ∈ B 0 := Finset.mem_singleton_self _
  have hB_closed : ∀ k, B (k + 1) = B k → ∀ p : Forcing.PieceId W, p ∈ B k := by
    intro k hfix p
    induction hconn p with
    | refl =>
      clear hfix
      induction k with
      | zero => exact hB0_frame
      | succ j ih => exact hB_mono j ih
    | tail _ hstep ih =>
      rw [← hfix]; apply Finset.mem_union_right
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, _, ih, hstep⟩
  have hB_card_or_all : ∀ k, (∀ p : Forcing.PieceId W, p ∈ B k) ∨ k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero => right; simp [B]
    | succ j ih =>
      rcases ih with hall | hcard
      · left; intro p; exact hB_mono j (hall p)
      · rcases eq_or_ne (B (j + 1)) (B j) with hfix | hne
        · left; intro p; exact hB_mono j (hB_closed j hfix p)
        · right
          have hss : B j ⊂ B (j + 1) := ssubset_iff_subset_ne.mpr ⟨hB_mono j, hne.symm⟩
          have hlt := Finset.card_lt_card hss
          omega
  have hB_full : ∀ p : Forcing.PieceId W, p ∈ B W.pieceCount := by
    rcases hB_card_or_all W.pieceCount with hall | hcard
    · exact hall
    · intro p
      have hcard_f : Fintype.card (Forcing.PieceId W) = W.pieceCount + 1 :=
        Forcing.PieceId.card_eq_pieceCount_add_one W
      have heq : B W.pieceCount = Finset.univ :=
        Finset.eq_univ_of_card (B W.pieceCount) (le_antisymm (B W.pieceCount).card_le_univ (by omega))
      rw [heq]; exact Finset.mem_univ p
  have hB_bound : ∀ k (p : Forcing.PieceId W), p ∈ B k → p ≠ .frame →
      ∀ x ∈ (placed p).polyRegion, ‖x - C‖ < 2 * P_real * H_real + (k : ℝ) * (8 * H_real) := by
    intro k
    induction k with
    | zero => intro p hp hnf; simp [B] at hp; exact absurd hp hnf
    | succ j ih =>
      intro p hp hnf x hx
      rw [show B (j + 1) = B j ∪ Finset.univ.filter (fun v => ∃ u ∈ B j, adj u v) from rfl,
          Finset.mem_union] at hp
      rcases hp with hp_old | hp_new
      · have h1 := ih p hp_old hnf x hx
        push_cast; linarith only [h1, hH_ge]
      · rw [Finset.mem_filter] at hp_new
        obtain ⟨_, u, hu_B, hadj⟩ := hp_new
        by_cases hu_f : u = .frame
        · subst hu_f
          obtain ⟨a, ha_p, ha_norm⟩ := hnear_frame p hnf hadj.2.symm
          have hxa := hdiam p hnf x a hx ha_p
          have htri : ‖x - C‖ ≤ ‖x - a‖ + ‖a - C‖ := by
            have : x - C = (x - a) + (a - C) := by abel
            rw [this]; exact norm_add_le _ _
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          push_cast; nlinarith only [htri, hxa, ha_norm, hj_nn, hH_ge]
        · obtain ⟨a, b', _, hseg⟩ := hadj.2
          have ha_u : a ∈ (placed u).polyRegion :=
            SimplePolygon.carrier_subset_polyRegion _ (hseg (left_mem_segment ℝ a b')).1
          have ha_p : a ∈ (placed p).polyRegion :=
            SimplePolygon.carrier_subset_polyRegion _ (hseg (left_mem_segment ℝ a b')).2
          have ha_norm := ih u hu_B hu_f a ha_u
          have hxa := hdiam p hnf x a hx ha_p
          have htri : ‖x - C‖ ≤ ‖x - a‖ + ‖a - C‖ := by
            have : x - C = (x - a) + (a - C) := by abel
            rw [this]; exact norm_add_le _ _
          push_cast; linarith only [htri, hxa, ha_norm]
  have hball : ∀ p : Forcing.PieceId W, p ≠ .frame →
      (placed p).polyRegion ⊆ Metric.ball C ((gearRadiusNat W : ℝ) - d_tooth) := by
    intro p hp x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hx_lt := hB_bound W.pieceCount p (hB_full p) hp x hx
    have hd_lt : d_tooth < 1 := by unfold d_tooth; norm_num
    dsimp only [P_real] at hx_lt ⊢
    nlinarith only [hx_lt, hP_ge, hH_ge, hR_eq, hd_lt]
  intro p hp
  have hint_sub : (placed p).polyInt ⊆ frameClosedChamber W ∪ frameClosedSlit := by
    intro x hx
    by_contra hnot
    have hx_ball : x ∈ Metric.ball C ((gearRadiusNat W : ℝ) - d_tooth) :=
      hball p hp (SimplePolygon.polyInt_subset_polyRegion _ hx)
    have hx_F : x ∈ (framePoly W hW).interior :=
      framePoly_gearBall_subset_interior W hW ⟨hx_ball, hnot⟩
    have hd_p : Disjoint (placed p).polyInt (framePoly W hW).interior := by
      have h1 := hdisj p .frame hp
      rwa [show ((M .frame).mapSimplePolygon (piecePoly W hW cs hcs .frame)) =
          (framePoly W hW).toSimplePolygon from hplaced_frame] at h1
    exact Set.disjoint_left.mp hd_p hx hx_F
  have hclosed : IsClosed (frameClosedChamber W ∪ frameClosedSlit) := by
    have h0 : Continuous (fun q : Plane => q 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun q : Plane => q 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    apply IsClosed.union
    · exact (isClosed_le continuous_const h0).inter
        ((isClosed_le h0 continuous_const).inter
          ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
    · exact (isClosed_le h0 continuous_const).inter
        ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))
  exact closure_minimal hint_sub hclosed

/-- Frame-normalize any `CONNRefl.Accepted` assembly for an instance matching `piecePoly W hW cs hcs`. -/
private lemma normalize_assembly_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (inst : ConnInstance) (hn : inst.n = 2 * W.n + 3)
    (hpieces : ∀ idx : Fin (2 * W.n + 3),
      (inst.pieces (Fin.cast hn.symm idx)).toSimplePolygon =
        piecePoly W hW cs hcs (pieceOfFin W idx))
    (hacc : CONNRefl.Accepted inst) :
    ∃ M : Forcing.PieceId W → PlaneIsometry,
      M .frame = ⟨false, PlaneRigidMotion.id⟩ ∧
      (∀ p q : Forcing.PieceId W, p ≠ q →
        Disjoint ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
                 ((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt) ∧
      (∀ p : Forcing.PieceId W,
        Relation.ReflTransGen
          (fun u v => u ≠ v ∧
            ShareSegment ((M u).mapSimplePolygon (piecePoly W hW cs hcs u))
                         ((M v).mapSimplePolygon (piecePoly W hW cs hcs v)))
          .frame p) ∧
      (∀ p : Forcing.PieceId W, p ≠ .frame →
        ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
          frameClosedChamber W ∪ frameClosedSlit) := by
  rw [CONNRefl.Accepted_iff_contactConnected] at hacc
  rcases hacc with ⟨M₀, hdisj₀, hconn₀⟩
  let M_base : Fin (2 * W.n + 3) → PlaneIsometry := fun j => M₀ (Fin.cast hn.symm j)
  let M_f := M_base (finOfPiece W .frame)
  let M : Forcing.PieceId W → PlaneIsometry := fun p => M_f.inv.comp (M_base (finOfPiece W p))
  have hM_frame : M .frame = ⟨false, PlaneRigidMotion.id⟩ := PlaneIsometry.inv_comp_self M_f
  have hdisj : ∀ p q : Forcing.PieceId W, p ≠ q →
      Disjoint ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
               ((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt := by
    intro p q hpq
    dsimp only [M]
    rw [PlaneIsometry.mapSimplePolygon_comp, PlaneIsometry.mapSimplePolygon_comp,
      PlaneIsometry.polyInt_mapSimplePolygon M_f.inv, PlaneIsometry.polyInt_mapSimplePolygon M_f.inv]
    have hne : finOfPiece W p ≠ finOfPiece W q := fun heq => hpq (by
      have := congrArg (pieceOfFin W) heq
      rwa [pieceOfFin_finOfPiece, pieceOfFin_finOfPiece] at this)
    have hne' : Fin.cast hn.symm (finOfPiece W p) ≠ Fin.cast hn.symm (finOfPiece W q) :=
      fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))
    have hd := hdisj₀ (Fin.cast hn.symm (finOfPiece W p)) (Fin.cast hn.symm (finOfPiece W q)) hne'
    rw [hpieces (finOfPiece W p), hpieces (finOfPiece W q),
      pieceOfFin_finOfPiece, pieceOfFin_finOfPiece] at hd
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [M_f.inv.isometry.injective hxy] at hy
    exact Set.disjoint_left.mp hd hx hy
  have hconn : ∀ p : Forcing.PieceId W,
      Relation.ReflTransGen
        (fun u v => u ≠ v ∧
          ShareSegment ((M u).mapSimplePolygon (piecePoly W hW cs hcs u))
                       ((M v).mapSimplePolygon (piecePoly W hW cs hcs v)))
        .frame p := by
    intro p
    have hpath := hconn₀ (Fin.cast hn.symm (finOfPiece W .frame)) (Fin.cast hn.symm (finOfPiece W p))
    have hlift : ∀ idx1 idx2 : Fin inst.n,
        Relation.ReflTransGen (contactAdj (fun j => (M₀ j).mapSimplePolygon (inst.pieces j).toSimplePolygon))
          idx1 idx2 →
        Relation.ReflTransGen
          (fun u v => u ≠ v ∧
            ShareSegment ((M u).mapSimplePolygon (piecePoly W hW cs hcs u))
                         ((M v).mapSimplePolygon (piecePoly W hW cs hcs v)))
          (pieceOfFin W (Fin.cast hn idx1)) (pieceOfFin W (Fin.cast hn idx2)) := by
      intro idx1 idx2 hpth
      induction hpth with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        apply Relation.ReflTransGen.tail ih
        have hbc : Fin.cast hn b ≠ Fin.cast hn c := fun heq => hstep.1 (Fin.ext (by simpa using congrArg Fin.val heq))
        refine ⟨fun heq => hbc (by
          have := congrArg (finOfPiece W) heq
          rwa [finOfPiece_pieceOfFin, finOfPiece_pieceOfFin] at this), ?_⟩
        dsimp only [M]
        rw [PlaneIsometry.mapSimplePolygon_comp, PlaneIsometry.mapSimplePolygon_comp,
          finOfPiece_pieceOfFin, finOfPiece_pieceOfFin]
        have hs := hstep.2
        dsimp only at hs
        have hb' : Fin.cast hn.symm (Fin.cast hn b) = b := Fin.ext rfl
        have hc' : Fin.cast hn.symm (Fin.cast hn c) = c := Fin.ext rfl
        have hpb := hpieces (Fin.cast hn b)
        have hpc := hpieces (Fin.cast hn c)
        rw [hb'] at hpb; rw [hc'] at hpc
        rw [hpb, hpc] at hs
        change ShareSegment (M_f.inv.mapSimplePolygon ((M_base (Fin.cast hn b)).mapSimplePolygon _))
                            (M_f.inv.mapSimplePolygon ((M_base (Fin.cast hn c)).mapSimplePolygon _))
        exact M_f.inv.shareSegment_map hs
    have hres := hlift _ _ hpath
    have h1 : Fin.cast hn (Fin.cast hn.symm (finOfPiece W .frame)) = finOfPiece W .frame := Fin.ext rfl
    have h2 : Fin.cast hn (Fin.cast hn.symm (finOfPiece W p)) = finOfPiece W p := Fin.ext rfl
    rwa [h1, h2, pieceOfFin_finOfPiece, pieceOfFin_finOfPiece] at hres
  exact ⟨M, hM_frame, hdisj, hconn, all_pieces_inside_chamber_iso W hW cs hcs M hM_frame hdisj hconn⟩

/-! ## 3. Step B: Core-Normalized Placements & Reflection Elimination (Lemma 58) -/

private lemma gCoord_ball_bounds_uv {g : GaussianRat} (hg : g.normSq = 1) {z q : Plane}
    (hq : q ∈ Metric.ball z 1) :
    |gCoordULin g q - gCoordULin g z| < 1 ∧ |gCoordVLin g q - gCoordVLin g z| < 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have h1 : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = 1 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hg
    unfold GaussianRat.normSq at this; push_cast at this; exact this
  set du := gCoordULin g q - gCoordULin g z
  set dv := gCoordVLin g q - gCoordVLin g z
  have hnorm_sq : du ^ 2 + dv ^ 2 = ‖q - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      du, dv, gCoordULin, gCoordVLin, LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith only [h1]
  have hsq : du ^ 2 + dv ^ 2 < 1 := by
    rw [hnorm_sq]; nlinarith [norm_nonneg (q - z)]
  have hdu : |du| < 1 := by
    have : du ^ 2 < 1 := by nlinarith only [hsq, sq_nonneg dv]
    rw [← sq_abs du] at this; nlinarith only [this, abs_nonneg du]
  have hdv : |dv| < 1 := by
    have : dv ^ 2 < 1 := by nlinarith only [hsq, sq_nonneg du]
    rw [← sq_abs dv] at this; nlinarith only [this, abs_nonneg dv]
  exact ⟨hdu, hdv⟩

private lemma card_core_in_chamber_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : PlaneIsometry} {p : Forcing.PieceId W} (hp : p ≠ .frame)
    (hsub : (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit) :
    (∀ x y : ℝ, -2998 < x → x < 2998 → 71 < y → y < (heightNat W : ℝ) - 26 →
      M.effMotion.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W) ∧
    (∀ x : ℝ, -3000 ≤ x → x ≤ 3000 →
      M.effMotion.apply (c2p ⟨x, 2000⟩) ∈ frameClosedChamber W ∧
      M.effMotion.apply (c2p ⟨x, (heightNat W : ℝ) - 6000⟩) ∈ frameClosedChamber W) := by
  have hS := hcs.valid p hp
  have hpoly : piecePoly W hW cs hcs p = cardPolySimple (cs p) hS := by
    unfold piecePoly; rw [dif_neg hp]
  have hM_eq : (8000 * (cs p).M : ℝ) = (heightNat W : ℝ) := by
    rw [hcs.M_eq p hp]; exact_mod_cast (heightNat_eq_8000_mul_halfSlabCount W).symm
  have hM_ge2 : 2 ≤ (cs p).M := hS.M_ge2
  have hball_in : ∀ q : Plane, Metric.ball (condReflectX M.refl q) 1 ⊆ (cardPolySimple (cs p) hS).polyInt →
      M.effMotion.apply q ∈ frameClosedChamber W := by
    intro q hbq
    apply ball_subset_chamber_of_chamber_union_slit W
    intro z hz
    apply hsub
    apply SimplePolygon.polyInt_subset_polyRegion
    rw [hpoly, PlaneIsometry.polyInt_mapSimplePolygon]
    refine ⟨M.inv.apply z, hbq ?_, M.right_inv z⟩
    rw [Metric.mem_ball] at hz ⊢
    rw [← M.isometry.dist_eq, M.right_inv, ← M.effMotion_apply]
    exact hz
  have hcore_open : ∀ x y : ℝ, -2998 < x → x < 2998 → 71 < y → y < (heightNat W : ℝ) - 26 →
      M.effMotion.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W := by
    intro x y hx1 hx2 hy1 hy2
    apply hball_in
    intro z hz
    apply cardPoly_core_subset_interior hS
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 := lt_of_le_of_lt (PiLp.norm_apply_le (z - condReflectX M.refl (c2p ⟨x, y⟩)) 0) hz
    have h1 := lt_of_le_of_lt (PiLp.norm_apply_le (z - condReflectX M.refl (c2p ⟨x, y⟩)) 1) hz
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
    have hcx : (condReflectX M.refl (c2p ⟨x, y⟩)) 0 = if M.refl then -x else x := by
      cases M.refl <;> simp [condReflectX, planeReflectX, c2p]
    have hcy : (condReflectX M.refl (c2p ⟨x, y⟩)) 1 = y := by
      cases M.refl <;> simp [condReflectX, planeReflectX, c2p]
    rw [hcx] at h0; rw [hcy] at h1
    rcases abs_lt.mp h0 with ⟨h0a, h0b⟩; rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
    rw [hM_eq]
    split_ifs at h0a h0b <;>
      exact ⟨by linarith only [hx1, hx2, h0a], by linarith only [hx1, hx2, h0b],
             by linarith only [hy1, h1a], by linarith only [hy2, h1b]⟩
  refine ⟨hcore_open, ?_⟩
  intro x hx1 hx2
  have h_spine_pt : ∀ y : ℝ, 71 < y → y < (heightNat W : ℝ) - 26 →
      M.effMotion.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W := by
    intro y hy1 hy2
    apply hball_in
    intro z hz
    apply cardPoly_spine_subset_interior hS
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 := lt_of_le_of_lt (PiLp.norm_apply_le (z - condReflectX M.refl (c2p ⟨x, y⟩)) 0) hz
    have h1 := lt_of_le_of_lt (PiLp.norm_apply_le (z - condReflectX M.refl (c2p ⟨x, y⟩)) 1) hz
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
    have hcx : (condReflectX M.refl (c2p ⟨x, y⟩)) 0 = if M.refl then -x else x := by
      cases M.refl <;> simp [condReflectX, planeReflectX, c2p]
    have hcy : (condReflectX M.refl (c2p ⟨x, y⟩)) 1 = y := by
      cases M.refl <;> simp [condReflectX, planeReflectX, c2p]
    rw [hcx] at h0; rw [hcy] at h1
    rcases abs_lt.mp h0 with ⟨h0a, h0b⟩; rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
    rw [hM_eq]
    split_ifs at h0a h0b <;>
      exact ⟨by linarith only [hx1, hx2, h0a], by linarith only [hx1, hx2, h0b],
             by linarith only [hy1, h1a], by linarith only [hy2, h1b]⟩
  have hM2 : (2 : ℝ) ≤ ((cs p).M : ℝ) := by exact_mod_cast hM_ge2
  exact ⟨h_spine_pt 2000 (by norm_num) (by linarith only [hM_eq, hM2]),
         h_spine_pt ((heightNat W : ℝ) - 6000) (by linarith only [hM_eq, hM2]) (by linarith only [hM_eq, hM2])⟩

private lemma extract_core_placement_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : PlaneIsometry} {p : Forcing.PieceId W} (hp : p ≠ .frame)
    (hsub : (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit) :
    ∃ cp : Forcing.CoreNormalizedPlacement,
      (∀ x y : ℝ,
        (M.effMotion.apply (c2p ⟨x, y⟩)) 0 = (cp.mapLocal W.height x y).1 ∧
        (M.effMotion.apply (c2p ⟨x, y⟩)) 1 = (cp.mapLocal W.height x y).2) ∧
      (M.effMotion.toForcingRigid.r =
        if cp.cls = .upright then Complex.exp (↑cp.θ * Complex.I) else -Complex.exp (↑cp.θ * Complex.I)) ∧
      |cp.θ| < 422 / W.height ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ W.height → |cp.X - h * Real.sin cp.θ| < 212) ∧
      (M.refl = false → cp.cls = .upright → -22 < cp.Y) := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hH_pos : 0 < W.height := by linarith only [hH_big]
  have ⟨hcore, heven⟩ := card_core_in_chamber_iso W hW cs hcs hp hsub
  rw [hH_eq] at hcore heven
  let M_eff := M.effMotion.toForcingRigid
  have hM_eff_plane : M_eff.toPlaneRigid = M.effMotion :=
    PlaneRigidMotion.toForcingRigid_toPlaneRigid M.effMotion
  have hr_unit : ‖M_eff.r‖ = 1 := M_eff.norm_r
  let cls : Forcing.OrientationClass := if 0 ≤ M_eff.r.re then .upright else .halfTurned
  let r' : ℂ := if 0 ≤ M_eff.r.re then M_eff.r else -M_eff.r
  have hr'_unit : ‖r'‖ = 1 := by dsimp [r']; split_ifs <;> simp [hr_unit]
  have hr'_re : 0 ≤ r'.re := by dsimp [r']; split_ifs with h <;> (simp [h]; try linarith)
  let θ : ℝ := Complex.arg r'
  have hr'_exp : r' = Complex.exp (↑θ * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I r'
    rw [hr'_unit, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  have hcos : r'.re = Real.cos θ := by rw [hr'_exp, Complex.exp_ofReal_mul_I_re]
  have hsin : r'.im = Real.sin θ := by rw [hr'_exp, Complex.exp_ofReal_mul_I_im]
  have hθ_pi : |θ| ≤ Real.pi / 2 := by
    have hlo := Complex.neg_pi_lt_arg r'
    have hhi := Complex.arg_le_pi r'
    rw [abs_le]; constructor
    · by_contra hlt; push Not at hlt
      have hpos : 0 < Real.sin (-θ - Real.pi / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have heq : Real.sin (-θ - Real.pi / 2) = -Real.cos θ := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_neg]; ring
      linarith
    · by_contra hgt; push Not at hgt
      have hpos : 0 < Real.sin (θ - Real.pi / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have heq : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      linarith
  let X : ℝ := if 0 ≤ M_eff.r.re then M_eff.t.re else M_eff.t.re + W.height * Real.sin θ
  let Y : ℝ := if 0 ≤ M_eff.r.re then M_eff.t.im else M_eff.t.im - W.height * Real.cos θ
  let cp : Forcing.CoreNormalizedPlacement := ⟨cls, X, Y, θ⟩
  have hmap : ∀ x y : ℝ,
      (M.effMotion.apply (c2p ⟨x, y⟩)) 0 = (cp.mapLocal W.height x y).1 ∧
      (M.effMotion.apply (c2p ⟨x, y⟩)) 1 = (cp.mapLocal W.height x y).2 := by
    intro x y
    rw [← hM_eff_plane]
    have h0 : (M_eff.toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = M_eff.t.re + x * M_eff.r.re - y * M_eff.r.im := by
      simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, c2p]; ring
    have h1 : (M_eff.toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = M_eff.t.im + x * M_eff.r.im + y * M_eff.r.re := by
      simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, c2p]; ring
    rw [h0, h1]
    dsimp only [cp, Forcing.CoreNormalizedPlacement.mapLocal, Forcing.CoreNormalizedPlacement.mapCore, cls, X, Y]
    by_cases hre : 0 ≤ M_eff.r.re
    · rw [if_pos hre, if_pos hre, if_pos hre]
      have hrc : M_eff.r.re = Real.cos θ := by rw [← hcos]; dsimp [r']; rw [if_pos hre]
      have hrs : M_eff.r.im = Real.sin θ := by rw [← hsin]; dsimp [r']; rw [if_pos hre]
      rw [hrc, hrs]; exact ⟨rfl, rfl⟩
    · rw [if_neg hre, if_neg hre, if_neg hre]
      have hrc : M_eff.r.re = -Real.cos θ := by
        have h1' : (-M_eff.r).re = Real.cos θ := by rw [← hcos]; simp [r', hre]
        simp only [Complex.neg_re] at h1'; linarith only [h1']
      have hrs : M_eff.r.im = -Real.sin θ := by
        have h1' : (-M_eff.r).im = Real.sin θ := by rw [← hsin]; simp [r', hre]
        simp only [Complex.neg_im] at h1'; linarith only [h1']
      rw [hrc, hrs]; constructor <;> (dsimp only; ring)
  have hr_eq : M_eff.r = if cp.cls = .upright then Complex.exp (↑cp.θ * Complex.I) else -Complex.exp (↑cp.θ * Complex.I) := by
    by_cases hre : 0 ≤ M_eff.r.re
    · have hcls : cp.cls = .upright := by dsimp [cp, cls]; exact if_pos hre
      rw [if_pos hcls]; change M_eff.r = Complex.exp (↑θ * Complex.I); rw [← hr'_exp]; simp [r', hre]
    · have hcls : cp.cls ≠ .upright := by dsimp [cp, cls]; rw [if_neg hre]; decide
      rw [if_neg hcls]; change M_eff.r = -Complex.exp (↑θ * Complex.I); rw [← hr'_exp]; simp [r', hre]
  let y1 : ℝ := if 0 ≤ M_eff.r.re then 2000 else 6000
  let y2 : ℝ := if 0 ≤ M_eff.r.re then W.height - 6000 else W.height - 2000
  have hy_diff : y2 - y1 = W.height - 8000 := by dsimp [y1, y2]; split_ifs <;> ring
  have hmc_even : ∀ x' : ℝ, (x' = -3000 ∨ x' = 3000) →
      (-3210 ≤ (cp.mapCore x' y1).1 ∧ (cp.mapCore x' y1).1 ≤ 3210) ∧
      (-3210 ≤ (cp.mapCore x' y2).1 ∧ (cp.mapCore x' y2).1 ≤ 3210) := by
    intro x' hx'
    by_cases hre : 0 ≤ M_eff.r.re
    · have hy1 : y1 = 2000 := if_pos hre
      have hy2 : y2 = W.height - 6000 := if_pos hre
      have h1 := heven x' (by rcases hx' with rfl | rfl <;> norm_num) (by rcases hx' with rfl | rfl <;> norm_num)
      have hm1 := (hmap x' 2000).1; have hm2 := (hmap x' (W.height - 6000)).1
      have hcls : cp.cls = .upright := by dsimp [cp, cls]; exact if_pos hre
      simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls] at hm1 hm2
      rw [hy1, hy2, ← hm1, ← hm2]
      exact ⟨⟨h1.1.1, h1.1.2.1⟩, ⟨h1.2.1, h1.2.2.1⟩⟩
    · have hy1 : y1 = 6000 := if_neg hre
      have hy2 : y2 = W.height - 2000 := if_neg hre
      have h1 := heven (-x') (by rcases hx' with rfl | rfl <;> norm_num) (by rcases hx' with rfl | rfl <;> norm_num)
      have hm1 := (hmap (-x') (W.height - 6000)).1; have hm2 := (hmap (-x') 2000).1
      have hcls : cp.cls = .halfTurned := by dsimp [cp, cls]; exact if_neg hre
      simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, neg_neg] at hm1 hm2
      rw [show W.height - (W.height - 6000) = 6000 by ring] at hm1
      rw [hy1, hy2, ← hm1, ← hm2]
      exact ⟨⟨h1.2.1, h1.2.2.1⟩, ⟨h1.1.1, h1.1.2.1⟩⟩
  have hθ_coarse : |θ| ≤ 4 * Forcing.WCh / W.height := by
    have hc1 := hcore 0 3000 (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_big])
    have hc2 := hcore 0 (W.height - 3000) (by norm_num) (by norm_num) (by linarith only [hH_big]) (by linarith only [hH_big])
    have hm1 := (hmap 0 3000).1; have hm2 := (hmap 0 (W.height - 3000)).1
    have hdiff : |(M.effMotion.apply (c2p ⟨0, 3000⟩)) 0 - (M.effMotion.apply (c2p ⟨0, W.height - 3000⟩)) 0| ≤ Forcing.WCh := by
      unfold Forcing.WCh; rw [abs_le]; constructor <;> linarith only [hc1.1, hc1.2.1, hc2.1, hc2.2.1]
    have hval : |(M.effMotion.apply (c2p ⟨0, 3000⟩)) 0 - (M.effMotion.apply (c2p ⟨0, W.height - 3000⟩)) 0| =
        (W.height - 6000) * |Real.sin θ| := by
      rw [hm1, hm2]; dsimp only [cp, Forcing.CoreNormalizedPlacement.mapLocal, Forcing.CoreNormalizedPlacement.mapCore, cls]
      split_ifs
      · rw [show X + 0 * Real.cos θ - 3000 * Real.sin θ - (X + 0 * Real.cos θ - (W.height - 3000) * Real.sin θ) =
            (W.height - 6000) * Real.sin θ by ring, abs_mul, abs_of_nonneg (by linarith only [hH_big])]
      · rw [show X + -0 * Real.cos θ - (W.height - 3000) * Real.sin θ - (X + -0 * Real.cos θ - (W.height - (W.height - 3000)) * Real.sin θ) =
            -((W.height - 6000) * Real.sin θ) by ring, abs_neg, abs_mul, abs_of_nonneg (by linarith only [hH_big])]
    rw [hval] at hdiff
    exact Forcing.lemma_6_1_step1_tilt_bound (by linarith only [hH_big]) hθ_pi hdiff
  have hbl := (hmc_even (-3000) (Or.inl rfl)).1
  have hbr := (hmc_even 3000 (Or.inr rfl)).1
  have htl := (hmc_even (-3000) (Or.inl rfl)).2
  have htr := (hmc_even 3000 (Or.inr rfl)).2
  dsimp only [cp, Forcing.CoreNormalizedPlacement.mapCore] at hbl hbr htl htr
  have hspan : 6000 * Real.cos θ + (W.height - 8000) * |Real.sin θ| ≤ 6420 := by
    rcases le_or_gt 0 (Real.sin θ) with hs | hs
    · rw [abs_of_nonneg hs]
      have : 6000 * Real.cos θ + (y2 - y1) * Real.sin θ ≤ 6420 := by linarith only [hbr.2, htl.1]
      rwa [hy_diff] at this
    · rw [abs_of_neg hs]
      have : 6000 * Real.cos θ - (y2 - y1) * Real.sin θ ≤ 6420 := by linarith only [htr.2, hbl.1]
      rw [hy_diff] at this; linarith only [this]
  have hθ_ref : |θ| < 422 / W.height := by
    have hθ_small : |θ| < 1 / 10 ^ 10 := by
      have h1 : 4 * Forcing.WCh / W.height < 1 / 10 ^ 10 := by
        unfold Forcing.WCh; rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
      linarith only [hθ_coarse, h1]
    have hsq : θ ^ 2 < 1 / 10 ^ 20 := by
      rw [← sq_abs θ]
      calc |θ| ^ 2 < (1 / 10 ^ 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
        _ = 1 / 10 ^ 20 := by norm_num
    have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by linarith [Forcing.one_sub_cos_le_half_sq θ]
    have hcos_num : (1 - 1 / 10 ^ 10 : ℝ) ≤ Real.cos θ := by linarith only [hcos_ge, hsq]
    have hsin_ge : |θ| * (1 - 1 / 10 ^ 10) ≤ |Real.sin θ| :=
      le_trans (mul_le_mul_of_nonneg_left hcos_num (abs_nonneg θ)) (Forcing.abs_mul_cos_le_abs_sin hθ_pi)
    have hrhs : (W.height - 8000) * (|θ| * (1 - 1 / 10 ^ 10)) ≤ 4205 / 10 := by
      have h1 : 6000 * (1 - θ ^ 2 / 2) ≤ 6000 * Real.cos θ := by linarith only [hcos_ge]
      have h2 : (W.height - 8000) * (|θ| * (1 - 1 / 10 ^ 10)) ≤ (W.height - 8000) * |Real.sin θ| :=
        mul_le_mul_of_nonneg_left hsin_ge (by linarith only [hH_big])
      linarith only [hspan, h1, h2, hsq]
    rw [lt_div_iff₀ hH_pos]
    have hcoeff : (421 / 422 : ℝ) * W.height < (W.height - 8000) * (1 - 1 / 10 ^ 10) := by linarith only [hH_big]
    have hlt : |θ| * ((421 / 422 : ℝ) * W.height) ≤ |θ| * ((W.height - 8000) * (1 - 1 / 10 ^ 10)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hcoeff) (abs_nonneg θ)
    have hcomm : |θ| * ((W.height - 8000) * (1 - 1 / 10 ^ 10)) = (W.height - 8000) * (|θ| * (1 - 1 / 10 ^ 10)) := by ring
    have hmul_eq : |θ| * ((421 / 422 : ℝ) * W.height) = (421 / 422 : ℝ) * (|θ| * W.height) := by ring
    linarith only [hrhs, hlt, hcomm, hmul_eq]
  have hshift : ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |X - h * Real.sin θ| < 212 := by
    intro h hh0 hhH
    have hθ_small : |θ| < 1 / 10 ^ 12 := by
      have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
      linarith only [hθ_ref, this]
    have hsin_small : |Real.sin θ| < 1 / 10 ^ 12 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
    have hcos_ge : 1 - 1 / 10 ^ 10 < Real.cos θ := by
      have hsq : θ ^ 2 < (1 / 10 ^ 12 : ℝ) ^ 2 := by
        rw [← sq_abs θ]; exact pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
      linarith [Forcing.one_sub_cos_le_half_sq θ, hsq, show (1 / 10 ^ 12 : ℝ) ^ 2 / 2 < 1 / 10 ^ 10 by norm_num]
    have h3000 : 2999 < 3000 * Real.cos θ := by linarith only [hcos_ge]
    have hlo1 : -211 < X - y1 * Real.sin θ := by linarith only [hbl.1, h3000]
    have hhi1 : X - y1 * Real.sin θ < 211 := by linarith only [hbr.2, h3000]
    have hlo2 : -211 < X - y2 * Real.sin θ := by linarith only [htl.1, h3000]
    have hhi2 : X - y2 * Real.sin θ < 211 := by linarith only [htr.2, h3000]
    have hy1_b : 0 ≤ y1 ∧ y1 ≤ 6000 := by dsimp [y1]; split_ifs <;> norm_num
    have hy2_b : W.height - 6000 ≤ y2 ∧ y2 ≤ W.height := by dsimp [y2]; split_ifs <;> constructor <;> linarith only [hH_big]
    rw [abs_lt]
    by_cases h1 : h ≤ y1
    · have hd : |(h - y1) * Real.sin θ| < 1 := by
        rw [abs_mul]
        have ha : |h - y1| ≤ 6000 := by rw [abs_le]; constructor <;> linarith only [hh0, h1, hy1_b.1, hy1_b.2]
        nlinarith only [ha, hsin_small, abs_nonneg (h - y1), abs_nonneg (Real.sin θ)]
      rcases abs_lt.mp hd with ⟨hd1, hd2⟩; constructor <;> linarith only [hlo1, hhi1, hd1, hd2]
    · by_cases h2 : y2 ≤ h
      · have hd : |(h - y2) * Real.sin θ| < 1 := by
          rw [abs_mul]
          have ha : |h - y2| ≤ 6000 := by rw [abs_le]; constructor <;> linarith only [hhH, h2, hy2_b.1, hy2_b.2]
          nlinarith only [ha, hsin_small, abs_nonneg (h - y2), abs_nonneg (Real.sin θ)]
        rcases abs_lt.mp hd with ⟨hd1, hd2⟩; constructor <;> linarith only [hlo2, hhi2, hd1, hd2]
      · rcases le_or_gt 0 (Real.sin θ) with hs | hs
        · constructor <;> nlinarith only [hlo1, hhi1, hlo2, hhi2, h1, h2, hs]
        · constructor <;> nlinarith only [hlo1, hhi1, hlo2, hhi2, h1, h2, hs]
  have hY_up : M.refl = false → cp.cls = .upright → -22 < cp.Y := by
    intro hrefl hup
    have hre : 0 ≤ M_eff.r.re := by
      dsimp only [cp, cls] at hup; split_ifs at hup with h
      · exact h
    have hS := hcs.valid p hp
    let S := cs p
    have hpoly : piecePoly W hW cs hcs p = cardPolySimple S hS := by
      unfold piecePoly; rw [dif_neg hp]
    have hin0 : 0 < S.inPorts.length := by
      have hlen : 1 ≤ S.inPorts.length := hS.inPorts_len.1
      omega
    set pt0 := S.inPorts[0]'hin0
    have hpt0 := hS.inPorts_props pt0 (List.getElem_mem hin0)
    have hre_pt0 : (-2200 : ℝ) ≤ (pt0.apex.re : ℝ) ∧ (pt0.apex.re : ℝ) ≤ -1800 :=
      ⟨by exact_mod_cast hpt0.1.1, by exact_mod_cast hpt0.1.2⟩
    have hg := hS.g_unit
    have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS; have him' := abs_le.mp him_le
    let q0 : Plane := c2p ⟨(pt0.apex.re : ℝ) + 15, -10⟩
    have hq0_ch : M.effMotion.apply q0 ∈ frameClosedChamber W := by
      apply ball_subset_chamber_of_chamber_union_slit W
      intro z hz
      apply hsub; apply SimplePolygon.polyInt_subset_polyRegion
      rw [hpoly, PlaneIsometry.polyInt_mapSimplePolygon]
      refine ⟨M.inv.apply z, ?_, M.right_inv z⟩
      apply cardPoly_inStem_subset_interior hS hin0
      have hdist : M.inv.apply z ∈ Metric.ball q0 1 := by
        rw [Metric.mem_ball] at hz ⊢
        rw [← M.isometry.dist_eq, M.right_inv]
        have hMeq : M.effMotion.apply q0 = M.apply q0 := by
          rw [M.effMotion_apply]; simp [condReflectX, hrefl]
        rwa [← hMeq]
      have ⟨hdu, hdv⟩ := gCoord_ball_bounds_uv hg hdist
      have hcu : gCoordULin S.g q0 = (S.g.re : ℝ) * ((pt0.apex.re : ℝ) + 15) + (S.g.im : ℝ) * (-10) := by
        simp [q0, gCoordULin, c2p]
      have hcv : gCoordVLin S.g q0 = (S.g.re : ℝ) * (-10) - (S.g.im : ℝ) * ((pt0.apex.re : ℝ) + 15) := by
        simp [q0, gCoordVLin, c2p]; ring
      have hpu : (gCoordU S.g pt0.apex : ℝ) = (S.g.re : ℝ) * (pt0.apex.re : ℝ) := by
        unfold gCoordU VPort.qdot; rw [hpt0.2.1]; push_cast; ring
      have hpv : (gCoordV S.g pt0.apex : ℝ) = -((S.g.im : ℝ) * (pt0.apex.re : ℝ)) := by
        unfold gCoordV VPort.qdot; rw [hpt0.2.1]; push_cast; ring
      have hvb := vBot0_bounds hS
      rcases abs_lt.mp hdu with ⟨hdu1, hdu2⟩; rcases abs_lt.mp hdv with ⟨hdv1, hdv2⟩
      refine ⟨by nlinarith only [hdu1, hcu, hpu, hre_lo, hre_hi, him'.1, him'.2, hre_pt0.1, hre_pt0.2],
              by nlinarith only [hdu2, hcu, hpu, hre_lo, hre_hi, him'.1, him'.2, hre_pt0.1, hre_pt0.2],
              by nlinarith only [hdv1, hcv, hpv, hre_lo, hre_hi, him'.1, him'.2, hre_pt0.1, hre_pt0.2],
              by nlinarith only [hdv2, hcv, hpv, hre_lo, hre_hi, him'.1, him'.2, hre_pt0.1, hre_pt0.2, hvb.1]⟩
    have hm_y := (hmap ((pt0.apex.re : ℝ) + 15) (-10)).2
    dsimp only [cp, Forcing.CoreNormalizedPlacement.mapLocal, Forcing.CoreNormalizedPlacement.mapCore, cls] at hm_y
    rw [if_pos hre] at hm_y
    have hfl := hq0_ch.2.2.1
    rw [hm_y] at hfl
    have hθ_small : |θ| < 1 / 10 ^ 12 := by
      have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
      linarith only [hθ_ref, this]
    have hsin_b := abs_lt.mp (lt_of_le_of_lt Real.abs_sin_le_abs hθ_small)
    have hcos_gt : 9 / 10 < Real.cos θ := by
      have hsq : θ ^ 2 < 1 / 10 ^ 20 := by
        rw [← sq_abs θ]; exact lt_trans (pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)) (by norm_num)
      linarith [Forcing.one_sub_cos_le_half_sq θ, hsq]
    dsimp only [cp]
    nlinarith only [hfl, hre_pt0.1, hre_pt0.2, hsin_b.1, hsin_b.2, hcos_gt]
  exact ⟨cp, hmap, hr_eq, hθ_ref, hshift, hY_up⟩

private lemma effMotion_mem_polyInt_of_symm (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : PlaneIsometry) {p : Forcing.PieceId W} (hp : p ≠ .frame) {x y : ℝ}
    (hmem : c2p ⟨if M.refl then -x else x, y⟩ ∈ (cardPolySimple (cs p) (hcs.valid p hp)).polyInt) :
    M.effMotion.apply (c2p ⟨x, y⟩) ∈ (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt := by
  rw [PlaneIsometry.effMotion_apply, PlaneIsometry.polyInt_mapSimplePolygon]
  refine ⟨condReflectX M.refl (c2p ⟨x, y⟩), ?_, rfl⟩
  unfold piecePoly; rw [dif_neg hp]
  cases h : M.refl <;> simpa [condReflectX, planeReflectX_c2p, h] using hmem

private lemma slabU_cast_eq (g : GaussianRat) (j : ℕ) :
    (slabU g j : ℝ) = (g.im : ℝ) * (4000 * (j : ℝ) + 2000) := by
  unfold slabU gCoordU slabCenterQ VPort.qdot; push_cast; ring

private lemma slabV_cast_eq (g : GaussianRat) (j : ℕ) :
    (slabV g j : ℝ) = (g.re : ℝ) * (4000 * (j : ℝ) + 2000) := by
  unfold slabV gCoordV slabCenterQ VPort.qdot; push_cast; ring

set_option maxHeartbeats 400000 in
private lemma spine_pt_mem_frameOpenVoid_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : Forcing.PieceId W → PlaneIsometry}
    (hinside : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
        frameClosedChamber W ∪ frameClosedSlit)
    {cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement}
    (hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2)
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    (r : Forcing.PieceId W) (hrf : r ≠ .frame) {x_loc y_loc : ℝ}
    (hx_loc : x_loc = 3001 ∨ x_loc = -3001) (hy_lo : 4049 ≤ y_loc) (hy_hi : y_loc ≤ W.height - 4049) :
    (M r).effMotion.apply (c2p ⟨x_loc, y_loc⟩) ∈ frameOpenVoid W := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hS := hcs.valid r hrf
  set S := cs r
  have hM_eq : (8000 * (S.M : ℝ)) = W.height := by
    rw [hcs.M_eq r hrf, ← hH_eq, heightNat_eq_8000_mul_halfSlabCount W]; push_cast; ring
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have him' := abs_le.mp him_le
  have hθ_small : |(cp r).θ| < 1 / 10 ^ 12 := by
    have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ (by linarith only [hH_big])]; linarith only [hH_big]
    linarith only [hcp_θ r, this]
  have hsin_b := abs_lt.mp (lt_of_le_of_lt Real.abs_sin_le_abs hθ_small)
  have hcos_gt : 99 / 100 < Real.cos (cp r).θ := by
    have hsq : (cp r).θ ^ 2 < 1 / 10 ^ 20 := by
      rw [← sq_abs (cp r).θ]; exact lt_trans (pow_lt_pow_left₀ hθ_small (abs_nonneg _) (by norm_num)) (by norm_num)
    linarith [Forcing.one_sub_cos_le_half_sq (cp r).θ, hsq]
  have hcos_le : Real.cos (cp r).θ ≤ 1 := Real.cos_le_one _
  have hpt_in : ∀ q : Plane, q ∈ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt →
      q ∈ frameClosedChamber W ∪ frameClosedSlit := fun q hq =>
    hinside r hrf (SimplePolygon.polyInt_subset_polyRegion _ hq)
  have hpt_y_ge : ∀ q : Plane, q ∈ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt → -21 ≤ q 1 := by
    intro q hq
    rcases hpt_in q hq with hch | hsl
    · exact hch.2.2.1
    · have hws : (wSlitHalfQ : ℝ) < 1 / 2 := by unfold wSlitHalfQ; norm_num
      linarith only [hsl.2.1, hws]
  have hY_lo : -122 ≤ (cp r).Y := by
    cases hcls : (cp r).cls
    · have hc : (M r).effMotion.apply (c2p ⟨0, 100⟩) ∈
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt := by
        apply effMotion_mem_polyInt_of_symm W hW cs hcs (M r) hrf
        apply cardPoly_core_subset_interior hS
        dsimp only [Set.mem_setOf_eq]
        simp only [c2p_zero_coord, c2p_one_coord, hM_eq, neg_zero, ite_self]
        exact ⟨by norm_num, by norm_num, by norm_num, by linarith only [hH_big]⟩
      have hy := hpt_y_ge _ hc
      have hm := (hcp_map r hrf 0 100).2
      simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, Forcing.CoreNormalizedPlacement.mapCore,
        zero_mul, add_zero] at hm
      nlinarith only [hy, hm, hcos_gt, hcos_le]
    · have hc : (M r).effMotion.apply (c2p ⟨0, W.height - 100⟩) ∈
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt := by
        apply effMotion_mem_polyInt_of_symm W hW cs hcs (M r) hrf
        apply cardPoly_core_subset_interior hS
        dsimp only [Set.mem_setOf_eq]
        simp only [c2p_zero_coord, c2p_one_coord, hM_eq, neg_zero, ite_self]
        exact ⟨by norm_num, by norm_num, by linarith only [hH_big], by linarith only [hH_big]⟩
      have hy := hpt_y_ge _ hc
      have hm := (hcp_map r hrf 0 (W.height - 100)).2
      simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, Forcing.CoreNormalizedPlacement.mapCore,
        neg_zero, zero_mul, add_zero, sub_sub_cancel] at hm
      nlinarith only [hy, hm, hcos_gt, hcos_le]
  have hbot_in : ∀ sx : ℝ, sx = -3001.5 ∨ sx = 3001.5 → c2p ⟨sx, 4040⟩ ∈ (cardPolySimple S hS).polyInt := by
    intro sx hsx
    apply cardPoly_botCollar_subset_interior hS
    have hcu : gCoordULin S.g (c2p ⟨sx, 4040⟩) = (S.g.re : ℝ) * sx + (S.g.im : ℝ) * 4040 := by simp [gCoordULin, c2p]
    have hcv : gCoordVLin S.g (c2p ⟨sx, 4040⟩) = -(S.g.im : ℝ) * sx + (S.g.re : ℝ) * 4040 := by simp [gCoordVLin, c2p]
    have huL : (uL_ev S.g 0 : ℝ) = (S.g.im : ℝ) * 2000 - 300198 / 100 := by unfold uL_ev; push_cast; rw [slabU_cast_eq]; ring
    have huR : (uR_ev S.g 0 : ℝ) = (S.g.im : ℝ) * 2000 + 300198 / 100 := by unfold uR_ev; push_cast; rw [slabU_cast_eq]; ring
    have hvB : (vBot0 S.g : ℝ) = (S.g.re : ℝ) * 2000 - 193198 / 100 := by unfold vBot0; push_cast; rw [slabV_cast_eq]; ring
    have hvT : (vTopEv S.g 0 : ℝ) = (S.g.re : ℝ) * 2000 + 2050 := by unfold vTopEv; push_cast; rw [slabV_cast_eq]; ring
    rcases hsx with rfl | rfl <;>
      exact ⟨by nlinarith only [hcu, huL, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu, huR, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcv, hvB, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcv, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu, hcv, huL, hvB, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu, hcv, huR, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu, hcv, huL, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu, hcv, huR, hvB, hre_lo, hre_hi, him'.1, him'.2]⟩
  have htop_in : ∀ sx : ℝ, sx = -3001.5 ∨ sx = 3001.5 → c2p ⟨sx, W.height - 4040⟩ ∈ (cardPolySimple S hS).polyInt := by
    intro sx hsx
    apply cardPoly_topCollar_subset_interior hS
    have hcu : gCoordULin S.g (c2p ⟨sx, W.height - 4040⟩) = (S.g.re : ℝ) * sx + (S.g.im : ℝ) * (W.height - 4040) := by simp [gCoordULin, c2p]
    have hcv : gCoordVLin S.g (c2p ⟨sx, W.height - 4040⟩) = -(S.g.im : ℝ) * sx + (S.g.re : ℝ) * (W.height - 4040) := by simp [gCoordVLin, c2p]
    have h2M : ((2 * S.M - 1 : ℕ) : ℝ) = 2 * (S.M : ℝ) - 1 := by rw [Nat.cast_sub (by have := hS.M_ge; omega)]; push_cast; ring
    have hslU : (slabU S.g (2 * S.M - 1) : ℝ) = (S.g.im : ℝ) * (W.height - 2000) := by
      rw [slabU_cast_eq, h2M, ← hM_eq]; ring
    have hslV : (slabV S.g (2 * S.M - 1) : ℝ) = (S.g.re : ℝ) * (W.height - 2000) := by
      rw [slabV_cast_eq, h2M, ← hM_eq]; ring
    have huL : (uL_ev S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) - 300198 / 100 := by unfold uL_ev; push_cast; rfl
    have huR : (uR_ev S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) + 300198 / 100 := by unfold uR_ev; push_cast; rfl
    have hvB : (vBotTop S : ℝ) = (slabV S.g (2 * S.M - 1) : ℝ) - 2050 := by unfold vBotTop; push_cast; rfl
    have hvT : (slabV S.g (2 * S.M - 1) : ℝ) + 1900 ≤ (vTopLast S : ℝ) := by unfold vTopLast; split_ifs <;> (push_cast; linarith)
    have hcu_d : gCoordULin S.g (c2p ⟨sx, W.height - 4040⟩) - (slabU S.g (2 * S.M - 1) : ℝ) =
        (S.g.re : ℝ) * sx - 2040 * (S.g.im : ℝ) := by rw [hcu, hslU]; ring
    have hcv_d : gCoordVLin S.g (c2p ⟨sx, W.height - 4040⟩) - (slabV S.g (2 * S.M - 1) : ℝ) =
        -(S.g.im : ℝ) * sx - 2040 * (S.g.re : ℝ) := by rw [hcv, hslV]; ring
    rcases hsx with rfl | rfl <;>
      exact ⟨by nlinarith only [hcu_d, huL, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu_d, huR, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcv_d, hvB, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcv_d, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu_d, hcv_d, huL, hvB, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu_d, hcv_d, huR, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu_d, hcv_d, huL, hvT, hre_lo, hre_hi, him'.1, him'.2],
             by nlinarith only [hcu_d, hcv_d, huR, hvB, hre_lo, hre_hi, him'.1, him'.2]⟩
  have hcorner_ch : ∀ sx' sy' : ℝ, (sx' = -3001.5 ∨ sx' = 3001.5) → (sy' = 4040 ∨ sy' = W.height - 4040) →
      -3210 ≤ ((cp r).mapCore sx' sy').1 ∧ ((cp r).mapCore sx' sy').1 ≤ 3210 ∧
      ((cp r).mapCore sx' sy').2 ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
    intro sx' sy' hsx' hsy'
    have hloc_in : ∃ sx sy : ℝ, (M r).effMotion.apply (c2p ⟨sx, sy⟩) ∈
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt ∧
        ((M r).effMotion.apply (c2p ⟨sx, sy⟩)) 0 = ((cp r).mapCore sx' sy').1 ∧
        ((M r).effMotion.apply (c2p ⟨sx, sy⟩)) 1 = ((cp r).mapCore sx' sy').2 := by
      cases hcls : (cp r).cls
      · refine ⟨sx', sy', ?_, ?_, ?_⟩
        · apply effMotion_mem_polyInt_of_symm W hW cs hcs (M r) hrf
          have hsx_if : (if (M r).refl then -sx' else sx') = -3001.5 ∨
              (if (M r).refl then -sx' else sx') = 3001.5 := by
            cases (M r).refl <;> rcases hsx' with rfl | rfl <;> [left; right; right; left] <;> norm_num
          rcases hsy' with rfl | rfl
          · exact hbot_in _ hsx_if
          · exact htop_in _ hsx_if
        · have h := (hcp_map r hrf sx' sy').1; simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls] at h; exact h
        · have h := (hcp_map r hrf sx' sy').2; simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls] at h; exact h
      · refine ⟨-sx', W.height - sy', ?_, ?_, ?_⟩
        · apply effMotion_mem_polyInt_of_symm W hW cs hcs (M r) hrf
          have hsx_if : (if (M r).refl then -(-sx') else -sx') = -3001.5 ∨
              (if (M r).refl then -(-sx') else -sx') = 3001.5 := by
            cases (M r).refl <;> rcases hsx' with rfl | rfl <;> [right; left; left; right] <;> norm_num
          rcases hsy' with rfl | rfl
          · exact htop_in _ hsx_if
          · rw [sub_sub_cancel]; exact hbot_in _ hsx_if
        · have h := (hcp_map r hrf (-sx') (W.height - sy')).1
          simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, neg_neg, sub_sub_cancel] at h; exact h
        · have h := (hcp_map r hrf (-sx') (W.height - sy')).2
          simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, neg_neg, sub_sub_cancel] at h; exact h
    obtain ⟨sx, sy, hmem, hm0, hm1⟩ := hloc_in
    have hy_pos : 0 < ((cp r).mapCore sx' sy').2 := by
      simp only [Forcing.CoreNormalizedPlacement.mapCore]
      have hsx_b : -3001.5 ≤ sx' ∧ sx' ≤ 3001.5 := by rcases hsx' with rfl | rfl <;> constructor <;> norm_num
      have hsy_lo : 4040 ≤ sy' := by rcases hsy' with rfl | rfl <;> linarith only [hH_big]
      nlinarith only [hY_lo, hsx_b.1, hsx_b.2, hsy_lo, hsin_b.1, hsin_b.2, hcos_gt]
    have hch : (M r).effMotion.apply (c2p ⟨sx, sy⟩) ∈ frameClosedChamber W := by
      rcases hpt_in _ hmem with hch | hsl
      · exact hch
      · exfalso; have hws : (wSlitHalfQ : ℝ) < 1 / 2 := by unfold wSlitHalfQ; norm_num
        linarith only [hsl.2.2, hws, hm1, hy_pos]
    rw [← hm0, ← hm1]; exact ⟨hch.1, hch.2.1, hch.2.2.2⟩
  have hLL := hcorner_ch (-3001.5) 4040 (Or.inl rfl) (Or.inl rfl)
  have hLR := hcorner_ch 3001.5 4040 (Or.inr rfl) (Or.inl rfl)
  have hUL := hcorner_ch (-3001.5) (W.height - 4040) (Or.inl rfl) (Or.inr rfl)
  have hUR := hcorner_ch 3001.5 (W.height - 4040) (Or.inr rfl) (Or.inr rfl)
  let x' : ℝ := if (cp r).cls = .upright then x_loc else -x_loc
  let y' : ℝ := if (cp r).cls = .upright then y_loc else W.height - y_loc
  have hm_a : ((M r).effMotion.apply (c2p ⟨x_loc, y_loc⟩)) 0 = ((cp r).mapCore x' y').1 ∧
      ((M r).effMotion.apply (c2p ⟨x_loc, y_loc⟩)) 1 = ((cp r).mapCore x' y').2 := by
    have h := hcp_map r hrf x_loc y_loc
    cases hcls : (cp r).cls <;> simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, x', y', ↓reduceIte,
      show Forcing.OrientationClass.halfTurned ≠ .upright by decide] at h ⊢ <;> exact h
  have hx'_b : -3001 ≤ x' ∧ x' ≤ 3001 := by
    dsimp [x']; split_ifs <;> rcases hx_loc with rfl | rfl <;> constructor <;> norm_num
  have hy'_b : 4049 ≤ y' ∧ y' ≤ W.height - 4049 := by
    dsimp [y']; split_ifs <;> constructor <;> linarith only [hy_lo, hy_hi]
  let α : ℝ := (x' + 3001.5) / 6003
  let β : ℝ := (y' - 4040) / (W.height - 8080)
  have hα0 : 0 < α := by dsimp [α]; linarith only [hx'_b.1]
  have hα1 : α < 1 := by dsimp [α]; linarith only [hx'_b.2]
  have hβ0 : 0 < β := by dsimp [β]; exact div_pos (by linarith only [hy'_b.1]) (by linarith only [hH_big])
  have hβ1 : β < 1 := by dsimp [β]; rw [div_lt_one (by linarith only [hH_big])]; linarith only [hy'_b.2]
  have hx'_comb : x' = (1 - α) * (-3001.5) + α * 3001.5 := by dsimp [α]; ring
  have hy'_comb : y' = (1 - β) * 4040 + β * (W.height - 4040) := by
    dsimp [β]; have hne : W.height - 8080 ≠ 0 := by linarith only [hH_big]
    field_simp [hne]; ring
  have ha0_comb : ((cp r).mapCore x' y').1 =
      (1 - β) * ((1 - α) * ((cp r).mapCore (-3001.5) 4040).1 + α * ((cp r).mapCore 3001.5 4040).1) +
      β * ((1 - α) * ((cp r).mapCore (-3001.5) (W.height - 4040)).1 + α * ((cp r).mapCore 3001.5 (W.height - 4040)).1) := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; rw [hx'_comb, hy'_comb]; ring
  have ha1_comb : ((cp r).mapCore x' y').2 =
      (1 - α) * ((1 - β) * ((cp r).mapCore (-3001.5) 4040).2 + β * ((cp r).mapCore (-3001.5) (W.height - 4040)).2) +
      α * ((1 - β) * ((cp r).mapCore 3001.5 4040).2 + β * ((cp r).mapCore 3001.5 (W.height - 4040)).2) := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; rw [hx'_comb, hy'_comb]; ring
  have hdx_lo : ((cp r).mapCore (-3001.5) 4040).1 < ((cp r).mapCore 3001.5 4040).1 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; nlinarith only [hcos_gt]
  have hdx_hi : ((cp r).mapCore (-3001.5) (W.height - 4040)).1 < ((cp r).mapCore 3001.5 (W.height - 4040)).1 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; nlinarith only [hcos_gt]
  have hdy_L : ((cp r).mapCore (-3001.5) 4040).2 < ((cp r).mapCore (-3001.5) (W.height - 4040)).2 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; nlinarith only [hcos_gt, hH_big]
  have hdy_R : ((cp r).mapCore 3001.5 4040).2 < ((cp r).mapCore 3001.5 (W.height - 4040)).2 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]; nlinarith only [hcos_gt, hH_big]
  have ha0_lo : -3210 < ((cp r).mapCore x' y').1 := by
    rw [ha0_comb]
    have h1 : -3210 < (1 - α) * ((cp r).mapCore (-3001.5) 4040).1 + α * ((cp r).mapCore 3001.5 4040).1 := by
      nlinarith only [hLL.1, hdx_lo, hα0, hα1]
    have h2 : -3210 < (1 - α) * ((cp r).mapCore (-3001.5) (W.height - 4040)).1 + α * ((cp r).mapCore 3001.5 (W.height - 4040)).1 := by
      nlinarith only [hUL.1, hdx_hi, hα0, hα1]
    nlinarith only [h1, h2, hβ0, hβ1]
  have ha0_hi : ((cp r).mapCore x' y').1 < 3210 := by
    rw [ha0_comb]
    have h1 : (1 - α) * ((cp r).mapCore (-3001.5) 4040).1 + α * ((cp r).mapCore 3001.5 4040).1 < 3210 := by
      nlinarith only [hLR.2.1, hdx_lo, hα0, hα1]
    have h2 : (1 - α) * ((cp r).mapCore (-3001.5) (W.height - 4040)).1 + α * ((cp r).mapCore 3001.5 (W.height - 4040)).1 < 3210 := by
      nlinarith only [hUR.2.1, hdx_hi, hα0, hα1]
    nlinarith only [h1, h2, hβ0, hβ1]
  have ha1_hi : ((cp r).mapCore x' y').2 < ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
    rw [ha1_comb]
    have h1 : (1 - β) * ((cp r).mapCore (-3001.5) 4040).2 + β * ((cp r).mapCore (-3001.5) (W.height - 4040)).2 <
        ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
      nlinarith only [hUL.2.2, hdy_L, hβ0, hβ1]
    have h2 : (1 - β) * ((cp r).mapCore 3001.5 4040).2 + β * ((cp r).mapCore 3001.5 (W.height - 4040)).2 <
        ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
      nlinarith only [hUR.2.2, hdy_R, hβ0, hβ1]
    nlinarith only [h1, h2, hα0, hα1]
  have ha1_lo : 18.5 < ((cp r).mapCore x' y').2 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore]
    nlinarith only [hY_lo, hx'_b.1, hx'_b.2, hy'_b.1, hsin_b.1, hsin_b.2, hcos_gt]
  left; left; left
  dsimp only [Set.mem_setOf_eq]
  rw [hm_a.1, hm_a.2]
  exact ⟨ha0_lo, ha0_hi, ha1_lo, ha1_hi⟩

private lemma spine_center_mem_polyInt_iso (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : Forcing.PieceId W → PlaneIsometry}
    {cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement}
    (hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2)
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    (hcp_shift : ∀ p, p ≠ .frame → ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |(cp p).X - h * Real.sin (cp p).θ| < 212)
    (r : Forcing.PieceId W) (hrf : r ≠ .frame) {a : Plane} {x_loc y_loc : ℝ}
    (hx_loc : x_loc = 3001 ∨ x_loc = -3001) (hy_lo : 4049 ≤ y_loc) (hy_hi : y_loc ≤ W.height - 4049)
    (ha_eq : a = (M r).effMotion.apply (c2p ⟨x_loc, y_loc⟩)) :
    c2p ⟨0, a 1⟩ ∈ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hS := hcs.valid r hrf
  set S := cs r
  have hM_eq : (8000 * (S.M : ℝ)) = W.height := by
    rw [hcs.M_eq r hrf, ← hH_eq, heightNat_eq_8000_mul_halfSlabCount W]; push_cast; ring
  have hθ_small : |(cp r).θ| < 1 / 10 ^ 12 := by
    have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ (by linarith only [hH_big])]; linarith only [hH_big]
    linarith only [hcp_θ r, this]
  have hsin_b := abs_lt.mp (lt_of_le_of_lt Real.abs_sin_le_abs hθ_small)
  have hcos_gt : 99 / 100 < Real.cos (cp r).θ := by
    have hsq : (cp r).θ ^ 2 < 1 / 10 ^ 20 := by
      rw [← sq_abs (cp r).θ]; exact lt_trans (pow_lt_pow_left₀ hθ_small (abs_nonneg _) (by norm_num)) (by norm_num)
    linarith [Forcing.one_sub_cos_le_half_sq (cp r).θ, hsq]
  have hcos_le : Real.cos (cp r).θ ≤ 1 := Real.cos_le_one _
  have hcs_trig : Real.cos (cp r).θ ^ 2 + Real.sin (cp r).θ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  let x' : ℝ := if (cp r).cls = .upright then x_loc else -x_loc
  let y' : ℝ := if (cp r).cls = .upright then y_loc else W.height - y_loc
  have hx'_b : -3001 ≤ x' ∧ x' ≤ 3001 := by
    dsimp [x']; split_ifs <;> rcases hx_loc with rfl | rfl <;> constructor <;> norm_num
  have hy'_b : 4049 ≤ y' ∧ y' ≤ W.height - 4049 := by
    dsimp [y']; split_ifs <;> constructor <;> linarith only [hy_lo, hy_hi]
  have ha1_eq : a 1 = (cp r).Y + x' * Real.sin (cp r).θ + y' * Real.cos (cp r).θ := by
    rw [ha_eq]; have h := (hcp_map r hrf x_loc y_loc).2
    cases hcls : (cp r).cls <;> simp only [Forcing.CoreNormalizedPlacement.mapLocal, Forcing.CoreNormalizedPlacement.mapCore,
      hcls, x', y', ↓reduceIte, show Forcing.OrientationClass.halfTurned ≠ .upright by decide] at h ⊢ <;> exact h
  have hsh' := abs_lt.mp (hcp_shift r hrf y' (by linarith only [hy'_b.1]) (by linarith only [hy'_b.2]))
  let x0' : ℝ := -(cp r).X * Real.cos (cp r).θ + (a 1 - (cp r).Y) * Real.sin (cp r).θ
  let y0' : ℝ := (cp r).X * Real.sin (cp r).θ + (a 1 - (cp r).Y) * Real.cos (cp r).θ
  have hmap0 : ((cp r).mapCore x0' y0').1 = 0 ∧ ((cp r).mapCore x0' y0').2 = a 1 := by
    simp only [Forcing.CoreNormalizedPlacement.mapCore, x0', y0']
    exact ⟨by linear_combination -(cp r).X * hcs_trig, by linear_combination (a 1 - (cp r).Y) * hcs_trig⟩
  have hx0'_eq : x0' = -((cp r).X - y' * Real.sin (cp r).θ) * Real.cos (cp r).θ + x' * Real.sin (cp r).θ ^ 2 := by
    dsimp [x0']; rw [ha1_eq]; ring
  have hy0'_eq : y0' - y' = ((cp r).X - y' * Real.sin (cp r).θ) * Real.sin (cp r).θ +
      x' * Real.sin (cp r).θ * Real.cos (cp r).θ := by
    dsimp [y0']; rw [ha1_eq]; linear_combination y' * hcs_trig
  have hx0'_b : -2999 < x0' ∧ x0' < 2999 := by
    have hsq : Real.sin (cp r).θ ^ 2 < 1 / 10 ^ 20 := by nlinarith only [hsin_b.1, hsin_b.2]
    constructor <;> nlinarith only [hx0'_eq, hsh'.1, hsh'.2, hcos_gt, hcos_le, hx'_b.1, hx'_b.2, hsq, sq_nonneg (Real.sin (cp r).θ)]
  have hy0'_b : 4048 < y0' ∧ y0' < W.height - 4048 := by
    have hxs : |x' * Real.sin (cp r).θ| ≤ 3001 / 10 ^ 12 := by
      rw [abs_mul]
      have hx'a : |x'| ≤ 3001 := abs_le.mpr hx'_b
      have hsb : |Real.sin (cp r).θ| ≤ 1 / 10 ^ 12 := abs_le.mpr ⟨le_of_lt hsin_b.1, le_of_lt hsin_b.2⟩
      nlinarith only [hx'a, hsb, abs_nonneg x', abs_nonneg (Real.sin (cp r).θ)]
    have hxs' := abs_le.mp hxs
    constructor <;> nlinarith only [hy0'_eq, hy'_b.1, hy'_b.2, hsh'.1, hsh'.2, hsin_b.1, hsin_b.2, hxs'.1, hxs'.2, hcos_gt, hcos_le]
  let x0 : ℝ := if (cp r).cls = .upright then x0' else -x0'
  let y0 : ℝ := if (cp r).cls = .upright then y0' else W.height - y0'
  have hm0 : (M r).effMotion.apply (c2p ⟨x0, y0⟩) = c2p ⟨0, a 1⟩ := by
    ext l; fin_cases l
    · have h := (hcp_map r hrf x0 y0).1
      change ((M r).effMotion.apply (c2p ⟨x0, y0⟩)) 0 = (c2p ⟨0, a 1⟩) 0
      cases hcls : (cp r).cls <;>
        simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, x0, y0,
          ↓reduceIte, show Forcing.OrientationClass.halfTurned ≠ .upright by decide, neg_neg, sub_sub_cancel] at h ⊢
      · rw [h, hmap0.1, c2p_zero_coord]
      · rw [h, hmap0.1, c2p_zero_coord]
    · have h := (hcp_map r hrf x0 y0).2
      change ((M r).effMotion.apply (c2p ⟨x0, y0⟩)) 1 = (c2p ⟨0, a 1⟩) 1
      cases hcls : (cp r).cls <;>
        simp only [Forcing.CoreNormalizedPlacement.mapLocal, hcls, x0, y0,
          ↓reduceIte, show Forcing.OrientationClass.halfTurned ≠ .upright by decide, neg_neg, sub_sub_cancel] at h ⊢
      · rw [h, hmap0.2, c2p_one_coord]
      · rw [h, hmap0.2, c2p_one_coord]
  rw [← hm0]
  apply effMotion_mem_polyInt_of_symm W hW cs hcs (M r) hrf
  apply cardPoly_core_subset_interior hS
  dsimp only [Set.mem_setOf_eq]
  simp only [c2p_zero_coord, c2p_one_coord, hM_eq, x0, y0]
  split_ifs <;>
    exact ⟨by linarith only [hx0'_b.1, hx0'_b.2], by linarith only [hx0'_b.1, hx0'_b.2],
           by linarith only [hy0'_b.1, hy0'_b.2], by linarith only [hy0'_b.1, hy0'_b.2]⟩

private lemma cardSpec_outPort_info_family (W : PairedReturnWord)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {p : Forcing.PieceId W} (hp : p ≠ .frame)
    {j : ℕ} (hj : j < (cs p).outPorts.length) :
    let pt := (cs p).outPorts[j]'hj
    ∃ lbl : Forcing.PortLabel W,
      p.hasOutputPort lbl ∧
      pt.a = outPortRotQ W p lbl * tagRotQ W (portTagIdx W lbl) ∧
      pt.apex = outPortApexQ W p lbl := by
  have hout := hcs.outPorts_eq p hp
  have hj' : j < (cardSpecOfPiece W p).outPorts.length := by rwa [← hout]
  have hget : (cs p).outPorts[j]'hj = (cardSpecOfPiece W p).outPorts[j]'hj' := by
    congr 1
  dsimp only
  rw [hget]
  cases p with
  | frame => exact absurd rfl hp
  | terminal => simp [cardSpecOfPiece] at hj'
  | turn =>
    have hj0 : j = 0 := by simp [cardSpecOfPiece] at hj'; omega
    subst hj0
    refine ⟨.B ⟨W.n, by omega⟩, by simp [Forcing.PieceId.hasOutputPort], ?_, rfl⟩
    simp [cardSpecOfPiece, outPortRotQ, portTagIdx]; congr 2; omega
  | card i a =>
    by_cases hev : (i.1 + 1) % 2 = 0
    · have hj2 : j = 0 ∨ j = 1 := by simp [cardSpecOfPiece, hev] at hj'; omega
      rcases hj2 with rfl | rfl
      · refine ⟨.B ⟨i.1, by omega⟩, by simp [Forcing.PieceId.hasOutputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, outPortRotQ, portTagIdx]
        · simp [cardSpecOfPiece, hev, outPortApexQ]
      · refine ⟨.A ⟨i.1 + 1, by omega⟩, by simp [Forcing.PieceId.hasOutputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, outPortRotQ, portTagIdx]
        · simp [cardSpecOfPiece, hev, outPortApexQ]
    · have hj2 : j = 0 ∨ j = 1 := by simp [cardSpecOfPiece, hev] at hj'; omega
      rcases hj2 with rfl | rfl
      · refine ⟨.A ⟨i.1 + 1, by omega⟩, by simp [Forcing.PieceId.hasOutputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, outPortRotQ, portTagIdx]
        · simp [cardSpecOfPiece, hev, outPortApexQ]
      · refine ⟨.B ⟨i.1, by omega⟩, by simp [Forcing.PieceId.hasOutputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, outPortRotQ, portTagIdx]
        · simp [cardSpecOfPiece, hev, outPortApexQ]

private lemma cardSpec_inPort_info_family (W : PairedReturnWord)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {p : Forcing.PieceId W} (hp : p ≠ .frame)
    {j : ℕ} (hj : j < (cs p).inPorts.length) :
    let pt := (cs p).inPorts[j]'hj
    ∃ lbl : Forcing.PortLabel W,
      p.hasInputPort lbl ∧
      pt.a = tagRotQ W (portTagIdx W lbl) ∧
      pt.apex = inPortApexQ W p lbl := by
  have hin := hcs.inPorts_eq p hp
  have hj' : j < (cardSpecOfPiece W p).inPorts.length := by rwa [← hin]
  have hget : (cs p).inPorts[j]'hj = (cardSpecOfPiece W p).inPorts[j]'hj' := by
    congr 1
  dsimp only
  rw [hget]
  cases p with
  | frame => exact absurd rfl hp
  | terminal =>
    have hj0 : j = 0 := by simp [cardSpecOfPiece] at hj'; omega
    subst hj0
    refine ⟨.B ⟨0, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, rfl⟩
    simp [cardSpecOfPiece, portTagIdx]
  | turn =>
    have hj0 : j = 0 := by simp [cardSpecOfPiece] at hj'; omega
    subst hj0
    refine ⟨.A ⟨W.n, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, rfl⟩
    simp [cardSpecOfPiece, portTagIdx]
  | card i a =>
    by_cases hev : (i.1 + 1) % 2 = 0
    · have hj2 : j = 0 ∨ j = 1 := by simp [cardSpecOfPiece, hev] at hj'; omega
      rcases hj2 with rfl | rfl
      · refine ⟨.A ⟨i.1, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, portTagIdx]
        · simp [cardSpecOfPiece, hev, inPortApexQ]
      · refine ⟨.B ⟨i.1 + 1, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, portTagIdx, Nat.add_assoc]
        · simp [cardSpecOfPiece, hev, inPortApexQ]
    · have hj2 : j = 0 ∨ j = 1 := by simp [cardSpecOfPiece, hev] at hj'; omega
      rcases hj2 with rfl | rfl
      · refine ⟨.B ⟨i.1 + 1, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, portTagIdx, Nat.add_assoc]
        · simp [cardSpecOfPiece, hev, inPortApexQ]
      · refine ⟨.A ⟨i.1, by omega⟩, by simp [Forcing.PieceId.hasInputPort], ?_, ?_⟩
        · simp [cardSpecOfPiece, hev, portTagIdx]
        · simp [cardSpecOfPiece, hev, inPortApexQ]

private lemma tagRotQ_unit_ne_zero (W : PairedReturnWord) (k : ℕ) : tagRotQ W k ≠ 0 := by
  intro h0
  have hu : (tagRotQ W k).normSq = 1 := by
    unfold tagRotQ GaussianRat.cayley GaussianRat.normSq; dsimp only
    have hden : (1 + ((k : ℚ) * epsQ W) ^ 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [h0, GaussianRat.normSq_zero] at hu; norm_num at hu

private lemma pieceTagIdx_pos_of_ne_frame (W : PairedReturnWord) {p : Forcing.PieceId W}
    (hp : p ≠ .frame) : 1 ≤ pieceTagIdx W p := by
  have hne : pieceTagIdx W p ≠ pieceTagIdx W .frame := fun h => hp (pieceTagIdx_injective W h)
  change pieceTagIdx W p ≠ 0 at hne
  omega

set_option maxHeartbeats 400000 in
/-- Edge descriptor for any piece `r` whose `PlaneIsometry` has `(M r).refl = false`,
parameterized over `CardFamilySpec W cs`. Used both in reflection elimination (Step B) and in
V-port contact classification (Step C). -/
private lemma edge_desc_nonrefl (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : Forcing.PieceId W → PlaneIsometry)
    (hM_frame : M .frame = ⟨false, PlaneRigidMotion.id⟩)
    (cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement)
    (hcp_frame : cp .frame = ⟨.upright, 0, -W.height, 0⟩)
    (hcp_r : ∀ p, (M p).effMotion.toForcingRigid.r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I))
    (r : Forcing.PieceId W) (hrr : (M r).refl = false)
    {P_other : SimplePolygon}
    (hd_other : r = .frame → Disjoint P_other.polyInt (framePoly W hW).interior)
    (h_inward_other : r = .frame → ∀ (i : ZMod (P_other.m + 3)) (x : Plane),
      x ∈ segment ℝ (P_other.poly.vertex i) (P_other.poly.vertex (i + 1)) →
      EdgeHasInwardDisk P_other.polyInt (P_other.poly.vertex i) (P_other.poly.vertex (i + 1)) x)
    {a b : Plane} (hab : a ≠ b)
    (ir : ZMod (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).m + 3))
    (is_ : ZMod (P_other.m + 3))
    (hseg : segment ℝ a b ⊆
      segment ℝ (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir)
                (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)) ∩
      segment ℝ (P_other.poly.vertex is_) (P_other.poly.vertex (is_ + 1))) :
    (∃ d : Fin 6, EdgeParallel (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir) (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)) (Forcing.tagAngle W (pieceTagIdx W r) + baseDir d + (cp r).θ)) ∨
    (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
      r.hasOutputPort lbl ∧
      EdgeParallel (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir) (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)) (Forcing.tagAngle W (portTagIdx W lbl) +
        (if isUpper then baseDir 5 else baseDir 1) +
        (Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ)) ∧
      (∃ (g : GaussianRat) (_hp : VPort.AdmissibleParams (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g),
        ((M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutUpper (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g ⊆ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt ∧
         (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutLower (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g ⊆ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt) ∧
        (isUpper = true →
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (2 : Fin 7)).toComplex) ∧
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1) = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (3 : Fin 7)).toComplex)) ∧
        (isUpper = false →
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutLower (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (4 : Fin 7)).toComplex) ∧
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1) = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutLower (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (5 : Fin 7)).toComplex)))) ∨
    (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
      r.hasInputPort lbl ∧
      EdgeParallel (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir) (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)) (Forcing.tagAngle W (portTagIdx W lbl) +
        (if isUpper then baseDir 5 else baseDir 1) + (cp r).θ) ∧
      (∃ (g : GaussianRat) (_hp : VPort.AdmissibleParams (tagRotQ W (portTagIdx W lbl)) g),
        ((M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoInUpper (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) g ⊆ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt ∧
         (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoInLower (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) g ⊆ ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).polyInt) ∧
        (isUpper = true →
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lbl)) g (6 : Fin 7)).toComplex) ∧
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1) = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lbl)) g (0 : Fin 7)).toComplex)) ∧
        (isUpper = false →
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lbl)) g (0 : Fin 7)).toComplex) ∧
          ((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1) = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lbl)) g (1 : Fin 7)).toComplex)))) ∨
    (r ≠ .frame ∧
      EdgeParallel (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir) (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)) (Forcing.tagAngle W 0 + baseDir 3 + (cp r).θ) ∧
      ∀ z ∈ segment ℝ (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex ir) (((M r).mapSimplePolygon (piecePoly W hW cs hcs r)).poly.vertex (ir + 1)),
        ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
          4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧
          z = (M r).effMotion.toForcingRigid.toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have heps4_small : 4 * W.eps ^ 4 ≤ 1 / 4 := by
    have h0 := Forcing.eps_pos W
    have h1 : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
    have h2 : W.eps ^ 2 < 1 / 100 := by nlinarith
    nlinarith
  have hr_cases : (M r).effMotion.toForcingRigid.r = Complex.exp (↑(cp r).θ * Complex.I) ∨
      (M r).effMotion.toForcingRigid.r = -Complex.exp (↑(cp r).θ * Complex.I) := by
    have h := hcp_r r; split_ifs at h
    · exact Or.inl h
    · exact Or.inr h
  have hmr_eq : (M r).effMotion.toForcingRigid.toPlaneRigid = (M r).motion := by
    rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid]
    simp [PlaneIsometry.effMotion, hrr]
  by_cases hrf : r = .frame
  · subst hrf
    have hplaced_f : (M .frame).mapSimplePolygon (piecePoly W hW cs hcs .frame) =
        (framePoly W hW).toSimplePolygon := by
      rw [hM_frame]; unfold piecePoly; rw [dif_pos rfl]
      exact PlaneIsometry.mapSimplePolygon_id_refl_false _
    revert ir hseg
    rw [hplaced_f]
    intro ir hseg
    have hsub_f : segment ℝ a b ⊆
        segment ℝ (P_other.poly.vertex is_) (P_other.poly.vertex (is_ + 1)) ∩
        segment ℝ ((framePoly W hW).toSimplePolygon.poly.vertex ir)
                  ((framePoly W hW).toSimplePolygon.poly.vertex (ir + 1)) :=
      fun z hz => ⟨(hseg hz).2, (hseg hz).1⟩
    obtain ⟨k_ch, hv1_eq, hv2_eq⟩ := frame_contact_chamber_edge W hW (hd_other rfl) (h_inward_other rfl) hab hsub_f
    rw [hv1_eq, hv2_eq]
    have hcl := frameChamber_edge_classify W k_ch
    dsimp only at hcl
    have hθ0 : (cp .frame).θ = 0 := by rw [hcp_frame]
    have h1_arg : Complex.arg (1 : GaussianRat).toComplex = 0 := by
      have : (1 : GaussianRat).toComplex = 1 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
      rw [this]; exact Complex.arg_one
    have h1_mul : (1 : GaussianRat) * tagRotQ W 1 = tagRotQ W 1 := by
      apply GaussianRat.ext <;> simp [GaussianRat.mul_re, GaussianRat.mul_im]
    have hid_pt : ∀ z : Plane, (M .frame).effMotion.toForcingRigid.toPlaneRigid.apply z = z := fun z => by
      rw [hmr_eq, hM_frame]; ext l; fin_cases l <;> simp [PlaneRigidMotion.id, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]
    have hcaps := framePoly_rootCap_subset_interior W hW
    have hcaps_img :
        (M .frame).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutUpper rootApexQ (tagRotQ W 1) 1 ⊆ (framePoly W hW).toSimplePolygon.polyInt ∧
        (M .frame).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutLower rootApexQ (tagRotQ W 1) 1 ⊆ (framePoly W hW).toSimplePolygon.polyInt := by
      constructor
      · rintro _ ⟨z, hz, rfl⟩; rw [hid_pt]; exact hcaps.1 hz
      · rintro _ ⟨z, hz, rfl⟩; rw [hid_pt]; exact hcaps.2 hz
    have htag1 : Complex.arg (tagRotQ W 1).toComplex = Forcing.tagAngle W 1 :=
      arg_tagRotQ W (by unfold PairedReturnWord.pieceCount; omega)
    rcases hcl with ⟨d, hd⟩ | ⟨_, hd, h1, h2⟩ | ⟨_, hd, h1, h2⟩
    · left; refine ⟨d, ?_⟩
      rw [pieceTagIdx, Forcing.tagAngle_zero, hθ0, zero_add, add_zero]; exact hd
    · right; left
      refine ⟨.A ⟨0, by omega⟩, false, by simp [Forcing.PieceId.hasOutputPort], ?_, 1, ?_, ?_⟩
      · simp only [portTagIdx, outPortRotQ, hθ0, h1_arg, add_zero, Bool.false_eq_true, ↓reduceIte]; rwa [← htag1]
      · simp only [outPortRotQ, portTagIdx, h1_mul]; exact admissible_root W
      · simp only [outPortRotQ, outPortApexQ, portTagIdx, h1_mul]
        exact ⟨hcaps_img, fun h => Bool.noConfusion h, fun _ => by simp only [hid_pt]; exact ⟨h1, h2⟩⟩
    · right; left
      refine ⟨.A ⟨0, by omega⟩, true, by simp [Forcing.PieceId.hasOutputPort], ?_, 1, ?_, ?_⟩
      · simp only [portTagIdx, outPortRotQ, hθ0, h1_arg, add_zero, ↓reduceIte]; rwa [← htag1]
      · simp only [outPortRotQ, portTagIdx, h1_mul]; exact admissible_root W
      · simp only [outPortRotQ, outPortApexQ, portTagIdx, h1_mul]
        exact ⟨hcaps_img, fun _ => by simp only [hid_pt]; exact ⟨h1, h2⟩, fun h => Bool.noConfusion h⟩
  · have hS := hcs.valid r hrf
    set S := cs r
    have hpoly : piecePoly W hW cs hcs r = cardPolySimple S hS := by
      unfold piecePoly; rw [dif_neg hrf]
    let Q := cardPolySimple S hS
    have hmap_eq : (M r).mapSimplePolygon (piecePoly W hW cs hcs r) =
        (M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q := by
      rw [hpoly, hmr_eq, (M r).mapSimplePolygon_eq_of_refl_false hrr]
    revert ir hseg
    rw [hmap_eq]
    intro ir hseg
    let ir' : ZMod (Q.m + 3) := ir
    have hcl := cardPoly_edge_classify hS ir'
    dsimp only at hcl
    have hv1_eq : ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).poly.vertex ir =
        (M r).effMotion.toForcingRigid.toPlaneRigid.apply (Q.poly.vertex ir') := rfl
    have hv2_eq : ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).poly.vertex (ir + 1) =
        (M r).effMotion.toForcingRigid.toPlaneRigid.apply (Q.poly.vertex (ir' + 1)) := rfl
    rw [hv1_eq, hv2_eq]
    have hSg : S.g = tagRotQ W (pieceTagIdx W r) := by
      dsimp [S]; rw [hcs.g_eq r hrf]
      cases r with
      | frame => exact absurd rfl hrf
      | card _ _ => rfl
      | turn => rfl
      | terminal => rfl
    have hSg_arg : Complex.arg S.g.toComplex = Forcing.tagAngle W (pieceTagIdx W r) := by
      rw [hSg]; exact arg_tagRotQ W (pieceTagIdx_le W r)
    rcases hcl with ⟨d, hd⟩ | ⟨j, hj, hcl_o⟩ | ⟨j, hj, hcl_i⟩ | ⟨hpar_sp, hsp_verts⟩
    · left; refine ⟨d, ?_⟩
      rw [← hSg_arg]; exact edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hd
    · right; left
      obtain ⟨lbl, hhas, ha_eq, hapex_eq⟩ := cardSpec_outPort_info_family W cs hcs hrf hj
      have hcaps := cardPoly_outCap_subset_interior hS hj
      have hcaps_img :
          (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutUpper (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) S.g ⊆
            ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).polyInt ∧
          (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoOutLower (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) S.g ⊆
            ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).polyInt := by
        rw [PlaneRigidMotion.polyInt_mapSimplePolygon, ← hapex_eq, ← ha_eq]
        exact ⟨Set.image_mono hcaps.1, Set.image_mono hcaps.2⟩
      have hrot_p := outPortRotQ_props W hW r lbl
      have htag_le : portTagIdx W lbl ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lbl).2; omega
      have ha_arg : Complex.arg (S.outPorts[j]'hj).a.toComplex =
          Complex.arg (outPortRotQ W r lbl).toComplex + Forcing.tagAngle W (portTagIdx W lbl) := by
        rw [ha_eq, GaussianRat.toComplex_mul, arg_mul_nonzero_small
          (VPort.toComplex_ne_zero_of_ne_zero hrot_p.1) (VPort.toComplex_ne_zero_of_ne_zero (tagRotQ_unit_ne_zero W _))
          (le_trans hrot_p.2 heps4_small)
          (by rw [arg_tagRotQ W htag_le]; have hb := (Forcing.eq12_tag_gaps W).1 _ htag_le; rw [abs_of_nonneg hb.1]; linarith),
          arg_tagRotQ W htag_le]
      rcases hcl_o with ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩
      · refine ⟨lbl, false, hhas, ?_, S.g, by rw [← ha_eq]; exact (hS.outPorts_props _ (List.getElem_mem hj)).2.2,
          hcaps_img, fun h => Bool.noConfusion h, fun _ => ?_⟩
        · have hm := edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hd
          rw [ha_arg] at hm; simp only [Bool.false_eq_true, ↓reduceIte]
          rwa [show Complex.arg (outPortRotQ W r lbl).toComplex + Forcing.tagAngle W (portTagIdx W lbl) + baseDir 1 + (cp r).θ =
              Forcing.tagAngle W (portTagIdx W lbl) + baseDir 1 + (Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ) by ring] at hm
        · rw [← hapex_eq, ← ha_eq]; exact ⟨congrArg _ h1, congrArg _ h2⟩
      · refine ⟨lbl, true, hhas, ?_, S.g, by rw [← ha_eq]; exact (hS.outPorts_props _ (List.getElem_mem hj)).2.2,
          hcaps_img, fun _ => ?_, fun h => Bool.noConfusion h⟩
        · have hm := edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hd
          rw [ha_arg] at hm; simp only [↓reduceIte]
          rwa [show Complex.arg (outPortRotQ W r lbl).toComplex + Forcing.tagAngle W (portTagIdx W lbl) + baseDir 5 + (cp r).θ =
              Forcing.tagAngle W (portTagIdx W lbl) + baseDir 5 + (Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ) by ring] at hm
        · rw [← hapex_eq, ← ha_eq]; exact ⟨congrArg _ h1, congrArg _ h2⟩
    · right; right; left
      obtain ⟨lbl, hhas, ha_eq, hapex_eq⟩ := cardSpec_inPort_info_family W cs hcs hrf hj
      have hcaps := cardPoly_inCap_subset_interior hS hj
      have hcaps_img :
          (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoInUpper (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) S.g ⊆
            ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).polyInt ∧
          (M r).effMotion.toForcingRigid.toPlaneRigid.apply '' capImg VPort.protoInLower (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) S.g ⊆
            ((M r).effMotion.toForcingRigid.toPlaneRigid.mapSimplePolygon Q).polyInt := by
        rw [PlaneRigidMotion.polyInt_mapSimplePolygon, ← hapex_eq, ← ha_eq]
        exact ⟨Set.image_mono hcaps.1, Set.image_mono hcaps.2⟩
      have htag_le : portTagIdx W lbl ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lbl).2; omega
      have ha_arg : Complex.arg (S.inPorts[j]'hj).a.toComplex = Forcing.tagAngle W (portTagIdx W lbl) := by
        rw [ha_eq]; exact arg_tagRotQ W htag_le
      rcases hcl_i with ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩
      · refine ⟨lbl, true, hhas, ?_, S.g, by rw [← ha_eq]; exact (hS.inPorts_props _ (List.getElem_mem hj)).2.2,
          hcaps_img, fun _ => ?_, fun h => Bool.noConfusion h⟩
        · have hm := edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hd; rwa [ha_arg] at hm
        · rw [← hapex_eq, ← ha_eq]; exact ⟨congrArg _ h1, congrArg _ h2⟩
      · refine ⟨lbl, false, hhas, ?_, S.g, by rw [← ha_eq]; exact (hS.inPorts_props _ (List.getElem_mem hj)).2.2,
          hcaps_img, fun h => Bool.noConfusion h, fun _ => ?_⟩
        · have hm := edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hd; rwa [ha_arg] at hm
        · rw [← hapex_eq, ← ha_eq]; exact ⟨congrArg _ h1, congrArg _ h2⟩
    · right; right; right
      refine ⟨hrf, ?_, ?_⟩
      · rw [Forcing.tagAngle_zero, zero_add]; exact edgeParallel_map (M r).effMotion.toForcingRigid hr_cases hpar_sp
      · intro z hz
        have hM_eq : (8000 * (S.M : ℝ)) = W.height := by
          rw [hcs.M_eq r hrf, ← hH_eq, heightNat_eq_8000_mul_halfSlabCount W]; push_cast; ring
        have him_sp := spine_im_bounds hS
        rw [segment_eq_image] at hz
        rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have haff : ∀ u v : Plane, (1 - t) • (M r).effMotion.toForcingRigid.toPlaneRigid.apply u +
              t • (M r).effMotion.toForcingRigid.toPlaneRigid.apply v =
            (M r).effMotion.toForcingRigid.toPlaneRigid.apply ((1 - t) • u + t • v) := fun u v => by
          simp only [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]
          ext l; fin_cases l <;> simp <;> ring
        rcases hsp_verts with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          refine ⟨3001, (1 - t) * ((spineBR S.g).im : ℝ) + t * ((spineTR S).im : ℝ), Or.inl rfl, ?_, ?_, ?_⟩
          · nlinarith only [ht0, ht1, him_sp.1, him_sp.2.2.2.2.1, hM_eq, hH_big]
          · nlinarith only [ht0, ht1, him_sp.2.1, him_sp.2.2.2.2.2.1, hM_eq, hH_big]
          · dsimp only; rw [haff]; congr 1; ext l; fin_cases l <;> (simp [spineBR, spineTR, c2p, GaussianRat.toComplex]; try ring)
        · rw [h1, h2]
          refine ⟨-3001, (1 - t) * ((spineTL S).im : ℝ) + t * ((spineBL S.g).im : ℝ), Or.inr rfl, ?_, ?_, ?_⟩
          · nlinarith only [ht0, ht1, him_sp.2.2.1, him_sp.2.2.2.2.2.2.1, hM_eq, hH_big]
          · nlinarith only [ht0, ht1, him_sp.2.2.2.1, him_sp.2.2.2.2.2.2.2, hM_eq, hH_big]
          · dsimp only; rw [haff]; congr 1; ext l; fin_cases l <;> (simp [spineTL, spineBL, c2p, GaussianRat.toComplex]; try ring)

/-- Edge classification for a reflected piece `p` (`(M p).refl = true`, hence `p ≠ .frame`). -/
private lemma refl_edge_classify (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : Forcing.PieceId W → PlaneIsometry)
    (cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement)
    (hcp_r : ∀ p, (M p).effMotion.toForcingRigid.r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I))
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    (p : Forcing.PieceId W) (hpf : p ≠ .frame) (hp_refl : (M p).refl = true)
    (i : ZMod (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).m + 3)) :
    (∃ (m_p : ℕ) (d_p : Fin 6) (δ_p : ℝ),
      1 ≤ m_p ∧ m_p ≤ 2 * W.pieceCount ∧
      |δ_p| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 ∧
      EdgeParallel (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                   (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1))
                   (-Forcing.tagAngle W m_p + baseDir d_p + δ_p)) ∨
    (EdgeParallel (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                  (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1))
                  (baseDir 3 + (cp p).θ) ∧
      ∀ z ∈ segment ℝ (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                      (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1)),
        ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
          4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧
          z = (M p).effMotion.apply (c2p ⟨x_loc, y_loc⟩)) := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have h422_le : 422 / W.height ≤ 4 * Forcing.WCh / W.height := by
    unfold Forcing.WCh; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH_big])
  have heps4_small : 4 * W.eps ^ 4 ≤ 1 / 4 := by
    have h0 := Forcing.eps_pos W
    have h1 : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
    have h2 : W.eps ^ 2 < 1 / 100 := by nlinarith
    nlinarith
  have hr_cases : (M p).effMotion.toForcingRigid.r = Complex.exp (↑(cp p).θ * Complex.I) ∨
      (M p).effMotion.toForcingRigid.r = -Complex.exp (↑(cp p).θ * Complex.I) := by
    have h := hcp_r p; split_ifs at h
    · exact Or.inl h
    · exact Or.inr h
  have hS := hcs.valid p hpf
  set S := cs p
  have hpoly : piecePoly W hW cs hcs p = cardPolySimple S hS := by
    unfold piecePoly; rw [dif_neg hpf]
  let Q := cardPolySimple S hS
  revert i
  rw [hpoly, (M p).mapSimplePolygon_eq_of_refl_true hp_refl Q]
  intro i
  let i' : ZMod (Q.m + 3) := i
  have hv_eq : ∀ k : ZMod (((M p).motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).m + 3),
      ((M p).motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).poly.vertex k =
        (M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX (Q.poly.vertex k)) := fun k => by
    rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid]
    change (M p).motion.apply (planeReflectY (Q.poly.vertex k)) = _
    rw [← rotPi_apply_planeReflectX, ← (M p).motion.comp_apply rotPi]
    simp [PlaneIsometry.effMotion, hp_refl]
  have hv1 : ((M p).motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).poly.vertex i =
      (M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX (Q.poly.vertex i')) := hv_eq i
  have hv2 : ((M p).motion.mapSimplePolygon ⟨Q.m, PlaneIsometry.reflectClosedPolygon Q.poly⟩).poly.vertex (i + 1) =
      (M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX (Q.poly.vertex (i' + 1))) := hv_eq (i + 1)
  rw [hv1, hv2]
  have hcl := cardPoly_edge_classify hS i'
  dsimp only at hcl
  have hSg : S.g = tagRotQ W (pieceTagIdx W p) := by
    dsimp [S]; rw [hcs.g_eq p hpf]
    cases p with
    | frame => exact absurd rfl hpf
    | card _ _ => rfl
    | turn => rfl
    | terminal => rfl
  have hSg_arg : Complex.arg S.g.toComplex = Forcing.tagAngle W (pieceTagIdx W p) := by
    rw [hSg]; exact arg_tagRotQ W (pieceTagIdx_le W p)
  have hmap_refl : ∀ {u₁ u₂ : Plane} {α : ℝ} (d : Fin 6) {δ : ℝ},
      EdgeParallel u₁ u₂ (α + baseDir d + δ) →
      EdgeParallel ((M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX u₁))
                   ((M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX u₂))
                   (-α + baseDir (negDir d) + ((cp p).θ - δ)) := by
    intro u₁ u₂ α d δ hpar
    have h1 := edgeParallel_map (M p).effMotion.toForcingRigid hr_cases (edgeParallel_reflectX hpar)
    have h2 : -(α + baseDir d + δ) + (cp p).θ = (-α) - baseDir d + ((cp p).θ - δ) := by ring
    rw [h2] at h1
    exact edgeParallel_sub_baseDir d h1
  rcases hcl with ⟨d, hd⟩ | ⟨j, hj, hcl_o⟩ | ⟨j, hj, hcl_i⟩ | ⟨hpar_sp, hsp_verts⟩
  · left
    rw [hSg_arg] at hd
    refine ⟨pieceTagIdx W p, negDir d, (cp p).θ, pieceTagIdx_pos_of_ne_frame W hpf, pieceTagIdx_le W p,
      le_trans (le_of_lt (hcp_θ p)) (by linarith [show (0 : ℝ) ≤ 4 * W.eps ^ 4 by positivity]), ?_⟩
    simpa only [sub_zero] using hmap_refl (α := Forcing.tagAngle W (pieceTagIdx W p)) (δ := 0) d (by simpa using hd)
  · left
    obtain ⟨lbl, _, ha_eq, _⟩ := cardSpec_outPort_info_family W cs hcs hpf hj
    have hrot_p := outPortRotQ_props W hW p lbl
    have htag_le : portTagIdx W lbl ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lbl).2; omega
    have htag_pos : 1 ≤ portTagIdx W lbl := (portTagIdx_bounds W lbl).1
    have ha_arg : Complex.arg (S.outPorts[j]'hj).a.toComplex =
        Complex.arg (outPortRotQ W p lbl).toComplex + Forcing.tagAngle W (portTagIdx W lbl) := by
      rw [ha_eq, GaussianRat.toComplex_mul, arg_mul_nonzero_small
        (VPort.toComplex_ne_zero_of_ne_zero hrot_p.1) (VPort.toComplex_ne_zero_of_ne_zero (tagRotQ_unit_ne_zero W _))
        (le_trans hrot_p.2 heps4_small)
        (by rw [arg_tagRotQ W htag_le]; have hb := (Forcing.eq12_tag_gaps W).1 _ htag_le; rw [abs_of_nonneg hb.1]; linarith),
        arg_tagRotQ W htag_le]
    have hδ_le : |(cp p).θ - Complex.arg (outPortRotQ W p lbl).toComplex| ≤
        4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 :=
      le_trans (abs_sub _ _) (by linarith [hcp_θ p, h422_le, hrot_p.2])
    rcases hcl_o with ⟨hd, _, _⟩ | ⟨hd, _, _⟩
    · rw [ha_arg, show (outPortRotQ W p lbl).toComplex.arg + Forcing.tagAngle W (portTagIdx W lbl) + baseDir 1 =
          Forcing.tagAngle W (portTagIdx W lbl) + baseDir 1 + (outPortRotQ W p lbl).toComplex.arg by ring] at hd
      exact ⟨portTagIdx W lbl, negDir 1, (cp p).θ - Complex.arg (outPortRotQ W p lbl).toComplex,
        htag_pos, htag_le, hδ_le, hmap_refl 1 hd⟩
    · rw [ha_arg, show (outPortRotQ W p lbl).toComplex.arg + Forcing.tagAngle W (portTagIdx W lbl) + baseDir 5 =
          Forcing.tagAngle W (portTagIdx W lbl) + baseDir 5 + (outPortRotQ W p lbl).toComplex.arg by ring] at hd
      exact ⟨portTagIdx W lbl, negDir 5, (cp p).θ - Complex.arg (outPortRotQ W p lbl).toComplex,
        htag_pos, htag_le, hδ_le, hmap_refl 5 hd⟩
  · left
    obtain ⟨lbl, _, ha_eq, _⟩ := cardSpec_inPort_info_family W cs hcs hpf hj
    have htag_le : portTagIdx W lbl ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lbl).2; omega
    have htag_pos : 1 ≤ portTagIdx W lbl := (portTagIdx_bounds W lbl).1
    have ha_arg : Complex.arg (S.inPorts[j]'hj).a.toComplex = Forcing.tagAngle W (portTagIdx W lbl) := by
      rw [ha_eq]; exact arg_tagRotQ W htag_le
    have hδ_le : |(cp p).θ| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 :=
      le_trans (le_of_lt (hcp_θ p)) (by linarith [show (0 : ℝ) ≤ 4 * W.eps ^ 4 by positivity])
    rcases hcl_i with ⟨hd, _, _⟩ | ⟨hd, _, _⟩
    · rw [ha_arg] at hd
      exact ⟨portTagIdx W lbl, negDir 5, (cp p).θ, htag_pos, htag_le, hδ_le,
        by simpa using hmap_refl (δ := 0) 5 (by simpa using hd)⟩
    · rw [ha_arg] at hd
      exact ⟨portTagIdx W lbl, negDir 1, (cp p).θ, htag_pos, htag_le, hδ_le,
        by simpa using hmap_refl (δ := 0) 1 (by simpa using hd)⟩
  · right
    refine ⟨?_, ?_⟩
    · have h1 := hmap_refl (α := 0) (δ := 0) 3 (by simpa using hpar_sp)
      simpa [negDir] using h1
    · intro z hz
      have hM_eq : (8000 * (S.M : ℝ)) = W.height := by
        rw [hcs.M_eq p hpf, ← hH_eq, heightNat_eq_8000_mul_halfSlabCount W]; push_cast; ring
      have him_sp := spine_im_bounds hS
      rw [segment_eq_image] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have haff : ∀ u v : Plane, (1 - t) • (M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX u) +
            t • (M p).effMotion.toForcingRigid.toPlaneRigid.apply (planeReflectX v) =
          (M p).effMotion.apply (planeReflectX ((1 - t) • u + t • v)) := fun u v => by
        rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid]
        simp only [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, planeReflectX]
        ext l; fin_cases l <;> simp <;> ring
      rcases hsp_verts with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        refine ⟨-3001, (1 - t) * ((spineBR S.g).im : ℝ) + t * ((spineTR S).im : ℝ), Or.inr rfl, ?_, ?_, ?_⟩
        · nlinarith only [ht0, ht1, him_sp.1, him_sp.2.2.2.2.1, hM_eq, hH_big]
        · nlinarith only [ht0, ht1, him_sp.2.1, him_sp.2.2.2.2.2.1, hM_eq, hH_big]
        · dsimp only; rw [haff]; congr 1; ext l; fin_cases l <;>
            (simp [planeReflectX, spineBR, spineTR, c2p, GaussianRat.toComplex]; try ring)
      · rw [h1, h2]
        refine ⟨3001, (1 - t) * ((spineTL S).im : ℝ) + t * ((spineBL S.g).im : ℝ), Or.inl rfl, ?_, ?_, ?_⟩
        · nlinarith only [ht0, ht1, him_sp.2.2.1, him_sp.2.2.2.2.2.2.1, hM_eq, hH_big]
        · nlinarith only [ht0, ht1, him_sp.2.2.2.1, him_sp.2.2.2.2.2.2.2, hM_eq, hH_big]
        · dsimp only; rw [haff]; congr 1; ext l; fin_cases l <;>
            (simp [planeReflectX, spineTL, spineBL, c2p, GaussianRat.toComplex]; try ring)

/-- No reflected piece `(M p).refl = true` can share a boundary segment with an unreflected piece
`(M q).refl = false`. -/
private lemma no_refl_contact_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (M : Forcing.PieceId W → PlaneIsometry)
    (hM_frame : M .frame = ⟨false, PlaneRigidMotion.id⟩)
    (hdisj : ∀ p q : Forcing.PieceId W, p ≠ q →
      Disjoint ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
               ((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt)
    (hinside : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
        frameClosedChamber W ∪ frameClosedSlit)
    (cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement)
    (hcp_frame : cp .frame = ⟨.upright, 0, -W.height, 0⟩)
    (hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2)
    (hcp_r : ∀ p, (M p).effMotion.toForcingRigid.r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I))
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    (hcp_shift : ∀ p, p ≠ .frame → ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |(cp p).X - h * Real.sin (cp p).θ| < 212)
    {p q : Forcing.PieceId W} (hpq : p ≠ q)
    (hp_refl : (M p).refl = true) (hq_refl : (M q).refl = false)
    (hsh : ShareSegment ((M p).mapSimplePolygon (piecePoly W hW cs hcs p))
                        ((M q).mapSimplePolygon (piecePoly W hW cs hcs q))) :
    False := by
  have hpf : p ≠ .frame := by intro h; subst h; rw [hM_frame] at hp_refl; cases hp_refl
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hθ_le : ∀ r, |(cp r).θ| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 := fun r => by
    have h1 := hcp_θ r
    have h2 : 422 / W.height ≤ 4 * Forcing.WCh / W.height := by
      unfold Forcing.WCh; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH_big])
    linarith [show (0 : ℝ) ≤ 4 * W.eps ^ 4 by positivity]
  have hout_δ_le : ∀ r lbl, |Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ| ≤
      4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 := fun r lbl => by
    have h1 := (outPortRotQ_props W hW r lbl).2
    have h2 := hcp_θ r
    have h3 : 422 / W.height ≤ 4 * Forcing.WCh / W.height := by
      unfold Forcing.WCh; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH_big])
    exact le_trans (abs_add_le _ _) (by linarith)
  have heps4_small : 4 * W.eps ^ 4 ≤ 1 / 4 := by
    have h0 := Forcing.eps_pos W
    have h1 : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
    have h2 : W.eps ^ 2 < 1 / 100 := by nlinarith
    nlinarith
  have hplaced_frame : (M .frame).mapSimplePolygon (piecePoly W hW cs hcs .frame) =
      (framePoly W hW).toSimplePolygon := by
    rw [hM_frame]; unfold piecePoly; rw [dif_pos rfl]
    exact PlaneIsometry.mapSimplePolygon_id_refl_false _
  obtain ⟨i, j, a, b, hab, hseg⟩ := shareSegment_exists_edge_pair hsh
  have ha_p : a ∈ segment ℝ (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                            (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1)) :=
    (hseg (left_mem_segment ℝ a b)).1
  have ha_q : a ∈ segment ℝ (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex j)
                            (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex (j + 1)) :=
    (hseg (left_mem_segment ℝ a b)).2
  have hdesc_p := refl_edge_classify W hW cs hcs M cp hcp_r hcp_θ p hpf hp_refl i
  have hdesc_q := edge_desc_nonrefl W hW cs hcs M hM_frame cp hcp_frame hcp_r q hq_refl
    (fun hqf => by
      subst hqf
      have h1 := hdisj p .frame hpf
      rwa [hplaced_frame] at h1)
    (fun _ i' x' hx' => cardPoly_placed_inward_disk_iso W hW cs hcs (M p) p hpf i' hx')
    hab j i (fun z hz => ⟨(hseg hz).2, (hseg hz).1⟩)
  have hbase_ite : ∀ b' : Bool, (if b' = true then baseDir 5 else baseDir 1) = baseDir (if b' then 5 else 1) := by
    intro b'; cases b' <;> rfl
  -- From `hdesc_q`, extract either spine info or `(m_q, d_q, δ_q)` with `m_q ≤ 2P` (and `1 ≤ m_q` if `q ≠ .frame` and non-spine).
  rcases hdesc_p with ⟨m_p, d_p, δ_p, hm_p1, hm_p2, hδ_p, hpar_p⟩ | ⟨hpar_sp_p, hsp_p⟩
  · -- Case 1: `p` is non-spine (`-tagAngle m_p + baseDir d_p + δ_p` with `1 ≤ m_p`).
    -- Every edge of `q` has form `tagAngle m_q + baseDir d_q + δ_q` with `0 ≤ m_q ≤ 2P`.
    have hq_edge : ∃ (m_q : ℕ) (d_q : Fin 6) (δ_q : ℝ),
        m_q ≤ 2 * W.pieceCount ∧
        |δ_q| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 ∧
        EdgeParallel (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex j)
                     (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex (j + 1))
                     (Forcing.tagAngle W m_q + baseDir d_q + δ_q) := by
      rcases hdesc_q with ⟨dq, hdq⟩ | ⟨lq, uq, _, hparq, _⟩ | ⟨lq, uq, _, hparq, _⟩ | ⟨_, hparq, _⟩
      · exact ⟨pieceTagIdx W q, dq, (cp q).θ, pieceTagIdx_le W q, hθ_le q, hdq⟩
      · rw [hbase_ite] at hparq
        exact ⟨portTagIdx W lq, if uq then 5 else 1, Complex.arg (outPortRotQ W q lq).toComplex + (cp q).θ,
          by have := (portTagIdx_bounds W lq).2; omega, hout_δ_le q lq, hparq⟩
      · rw [hbase_ite] at hparq
        exact ⟨portTagIdx W lq, if uq then 5 else 1, (cp q).θ,
          by have := (portTagIdx_bounds W lq).2; omega, hθ_le q, hparq⟩
      · exact ⟨0, 3, (cp q).θ, Nat.zero_le _, hθ_le q, hparq⟩
    obtain ⟨m_q, d_q, δ_q, hm_q2, hδ_q, hpar_q⟩ := hq_edge
    obtain ⟨k, hk⟩ := edgeParallel_of_shareSegment hab hseg hpar_p hpar_q
    obtain ⟨s, hs_le, hs_sep⟩ := baseDir_sep d_p d_q
    let d₁' : ℝ := baseDir d_p + (s : ℝ) * Real.pi
    have hd_range : |d₁' - baseDir d_q| ≤ Real.pi / 2 := by
      dsimp [d₁']; rwa [show baseDir d_p + (s : ℝ) * Real.pi - baseDir d_q = baseDir d_p - baseDir d_q + (s : ℝ) * Real.pi by ring]
    obtain ⟨htag_range, htag_sep⟩ := Forcing.eq12_tag_gaps W
    obtain ⟨hα0, hα1⟩ := htag_range m_p hm_p2
    obtain ⟨hβ0, hβ1⟩ := htag_range m_q hm_q2
    have hpert : |δ_p - δ_q| ≤ 8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 := by
      have hsum : (4 * Forcing.WCh / W.height + 4 * W.eps ^ 4) + (4 * Forcing.WCh / W.height + 4 * W.eps ^ 4) =
          8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 := by ring
      calc |δ_p - δ_q| ≤ |δ_p| + |δ_q| := abs_sub δ_p δ_q
        _ ≤ 8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 := by linarith
    have hpert_lt_eps : |δ_p - δ_q| < W.eps := by
      have h100 := Forcing.tag_gap_perturbation_lt_eps W
      have heps := Forcing.eps_pos W
      linarith
    have hpert_small : |δ_p - δ_q| < 1 / 10 ^ 6 := by
      linarith [Forcing.eps_lt_inv_1e7 W, show ((10 ^ 7 : ℝ)⁻¹) < 1 / 10 ^ 6 by norm_num]
    have hks : (-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (d₁' - baseDir d_q) + (δ_p - δ_q) =
        ((k + s : ℤ) : ℝ) * Real.pi := by
      dsimp [d₁']; push_cast; linarith
    have hlhs_lt_pi : |(-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (d₁' - baseDir d_q) + (δ_p - δ_q)| < Real.pi := by
      have htri : |(-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (d₁' - baseDir d_q) + (δ_p - δ_q)| ≤
          |-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q| + |d₁' - baseDir d_q| + |δ_p - δ_q| := by
        calc |(-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (d₁' - baseDir d_q) + (δ_p - δ_q)|
            ≤ |(-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (d₁' - baseDir d_q)| + |δ_p - δ_q| := abs_add_le _ _
          _ ≤ |-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q| + |d₁' - baseDir d_q| + |δ_p - δ_q| := by
              linarith [abs_add_le (-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) (d₁' - baseDir d_q)]
      have hsum_tag : |-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q| ≤ 8 / 10 ^ 7 := by
        rw [abs_le]; constructor <;> linarith
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hks0 : k + s = 0 := by
      by_contra hne
      have habsk : (1 : ℝ) ≤ |((k + s : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hkpi : Real.pi ≤ |((k + s : ℤ) : ℝ) * Real.pi| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      rw [← hks] at hkpi
      linarith
    rw [hks0, Int.cast_zero, zero_mul] at hks
    have hd_eq' : d₁' = baseDir d_q := by
      rcases hs_sep with rfl | hgt
      · dsimp [d₁']
        have hs0 : s = 0 := by
          simp only [sub_self, zero_add] at hs_le
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [abs_mul, abs_of_pos Real.pi_pos] at hs_le; nlinarith [Real.pi_pos]
        simp [hs0]
      · exfalso
        have hsub : d₁' - baseDir d_q = -((-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) + (δ_p - δ_q)) := by linarith
        have hdiff_eq : d₁' - baseDir d_q = baseDir d_p - baseDir d_q + (s : ℝ) * Real.pi := by
          dsimp [d₁']; ring
        rw [← hdiff_eq, hsub, abs_neg] at hgt
        have hsum_tag : |-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q| ≤ 8 / 10 ^ 7 := by
          rw [abs_le]; constructor <;> linarith
        have htri := abs_add_le (-Forcing.tagAngle W m_p - Forcing.tagAngle W m_q) (δ_p - δ_q)
        linarith
    have htag_eq : Forcing.tagAngle W m_p + Forcing.tagAngle W m_q = δ_p - δ_q := by linarith
    have ⟨_, hgap, _⟩ := htag_sep m_p 0 hm_p2 (Nat.zero_le _) (by omega)
    rw [Forcing.tagAngle_zero, sub_zero, abs_of_nonneg hα0] at hgap
    have heps_pos := Forcing.eps_pos W
    have hle_abs : δ_p - δ_q ≤ |δ_p - δ_q| := le_abs_self _
    linarith
  · -- Case 2: `p` is a spine edge (`baseDir 3 + (cp p).θ`, `x_loc = ±3001`).
    obtain ⟨xp, yp, hxp, hyp1, hyp2, hap_eq⟩ := hsp_p a ha_p
    have hsep : ∀ {m₂ : ℕ} {d₂ : Fin 6} {δ₂ : ℝ},
        m₂ ≤ 2 * W.pieceCount →
        |δ₂| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 →
        EdgeParallel (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex j)
                     (((M q).mapSimplePolygon (piecePoly W hW cs hcs q)).poly.vertex (j + 1))
                     (Forcing.tagAngle W m₂ + baseDir d₂ + δ₂) →
        0 = m₂ := by
      intro m₂ d₂ δ₂ hm₂ hδ₂ hp2
      have hp1 : EdgeParallel (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex i)
                              (((M p).mapSimplePolygon (piecePoly W hW cs hcs p)).poly.vertex (i + 1))
                              (Forcing.tagAngle W 0 + baseDir 3 + (cp p).θ) := by
        rwa [Forcing.tagAngle_zero, zero_add]
      obtain ⟨k, hk⟩ := edgeParallel_of_shareSegment hab hseg hp1 hp2
      obtain ⟨s, hs_le, hs_sep⟩ := baseDir_sep 3 d₂
      let d₁' : ℝ := baseDir 3 + (s : ℝ) * Real.pi
      have hd_range : |d₁' - baseDir d₂| ≤ Real.pi / 2 := by
        dsimp [d₁']; rwa [show baseDir 3 + (s : ℝ) * Real.pi - baseDir d₂ = baseDir 3 - baseDir d₂ + (s : ℝ) * Real.pi by ring]
      have hd_sep : d₁' = baseDir d₂ ∨ (32 / 100 : ℝ) < |d₁' - baseDir d₂| := by
        rcases hs_sep with rfl | hgt
        · left; dsimp [d₁']
          have hs0 : s = 0 := by
            simp only [sub_self, zero_add] at hs_le
            by_contra hne
            have h1 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hne
            rw [abs_mul, abs_of_pos Real.pi_pos] at hs_le; nlinarith [Real.pi_pos]
          simp [hs0]
        · right; dsimp [d₁']; rwa [show baseDir 3 + (s : ℝ) * Real.pi - baseDir d₂ = baseDir 3 - baseDir d₂ + (s : ℝ) * Real.pi by ring]
      have hpar : ∃ k' : ℤ, Forcing.tagAngle W 0 + d₁' + (cp p).θ - (Forcing.tagAngle W m₂ + baseDir d₂ + δ₂) =
          (k' : ℝ) * Real.pi := ⟨k + s, by dsimp [d₁']; push_cast; linarith⟩
      exact (Forcing.lemma_6_1_step2_tag_separation W (Nat.zero_le _) hm₂ hd_range hd_sep (hθ_le p) hδ₂ hpar).1
    rcases hdesc_q with ⟨dq, hdq⟩ | ⟨lq, uq, _, hparq, _⟩ | ⟨lq, uq, _, hparq, _⟩ | ⟨hqf, _, hsp_q⟩
    · by_cases hqf : q = .frame
      · subst hqf
        have ha_void : a ∈ frameOpenVoid W := by
          rw [hap_eq]
          exact spine_pt_mem_frameOpenVoid_iso W hW cs hcs hinside hcp_map hcp_θ p hpf hxp hyp1 hyp2
        have ha_out : a ∈ Schoenflies.outside (framePoly W hW).poly.carrier :=
          frameOpenVoid_subset_outside W hW ha_void
        have ha_car : a ∈ (framePoly W hW).poly.carrier := by
          have h1 : a ∈ ((M .frame).mapSimplePolygon (piecePoly W hW cs hcs .frame)).poly.carrier :=
            Set.mem_iUnion.mpr ⟨j, ha_q⟩
          rwa [hplaced_frame] at h1
        have hcc := (framePoly W hW).poly.isSeparating_carrier.connectedComponentIn_eq_outside ha_out
        have hmem_cc : a ∈ connectedComponentIn (framePoly W hW).poly.carrierᶜ a := by rw [hcc]; exact ha_out
        exact (connectedComponentIn_subset _ _ hmem_cc) ha_car
      · have hm := hsep (pieceTagIdx_le W q) (hθ_le q) hdq
        have hpos := pieceTagIdx_pos_of_ne_frame W hqf
        omega
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have hm := hsep hmq (hout_δ_le q lq) hparq
      have hpos := (portTagIdx_bounds W lq).1; omega
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have hm := hsep hmq (hθ_le q) hparq
      have hpos := (portTagIdx_bounds W lq).1; omega
    · obtain ⟨xq, yq, hxq, hyq1, hyq2, haq_eq⟩ := hsp_q a ha_q
      have haq_eff : a = (M q).effMotion.apply (c2p ⟨xq, yq⟩) := by
        rw [haq_eq, PlaneRigidMotion.toForcingRigid_toPlaneRigid]
      exact Set.disjoint_left.mp (hdisj p q hpq)
        (spine_center_mem_polyInt_iso W hW cs hcs hcp_map hcp_θ hcp_shift p hpf hxp hyp1 hyp2 hap_eq)
        (spine_center_mem_polyInt_iso W hW cs hcs hcp_map hcp_θ hcp_shift q hqf hxq hyq1 hyq2 haq_eff)

/-- **Lemma 58 (Reflection Elimination)** for any `CONNRefl.Accepted` assembly of a `CardFamilySpec`:
every piece has `refl = false`, yielding proper rigid motions `m : PieceId W → Forcing.RigidMotion`
with `m .frame = ⟨0, 1⟩`, exterior confinement, and core-normalized placements `cp` (including `-22 < cp.Y`). -/
private lemma elim_reflections_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (inst : ConnInstance) (hn : inst.n = 2 * W.n + 3)
    (hpieces : ∀ idx : Fin (2 * W.n + 3),
      (inst.pieces (Fin.cast hn.symm idx)).toSimplePolygon =
        piecePoly W hW cs hcs (pieceOfFin W idx))
    (hacc : CONNRefl.Accepted inst) :
    ∃ (m : Forcing.PieceId W → Forcing.RigidMotion) (cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement),
      m .frame = ⟨0, 1, by simp⟩ ∧
      (∀ p q : Forcing.PieceId W, p ≠ q →
        Disjoint ((m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
                 ((m q).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt) ∧
      (∀ p : Forcing.PieceId W,
        Relation.ReflTransGen
          (fun u v => u ≠ v ∧
            ShareSegment ((m u).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs u))
                         ((m v).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs v)))
          .frame p) ∧
      (∀ p : Forcing.PieceId W, p ≠ .frame →
        ((m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
          frameClosedChamber W ∪ frameClosedSlit) ∧
      cp .frame = ⟨.upright, 0, -W.height, 0⟩ ∧
      (∀ p, p ≠ .frame → ∀ x y : ℝ,
        ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
        ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2) ∧
      (∀ p, (m p).r =
        if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I)) ∧
      (∀ p, |(cp p).θ| < 422 / W.height) ∧
      (∀ p, p ≠ .frame → ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |(cp p).X - h * Real.sin (cp p).θ| < 212) ∧
      (∀ p, p ≠ .frame → (cp p).cls = .upright → -22 < (cp p).Y) := by
  obtain ⟨M, hM_frame, hdisj, hconn, hinside⟩ :=
    normalize_assembly_iso W hW cs hcs inst hn hpieces hacc
  classical
  have hex_cp : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ∃ cp : Forcing.CoreNormalizedPlacement,
        (∀ x y : ℝ,
          ((M p).effMotion.apply (c2p ⟨x, y⟩)) 0 = (cp.mapLocal W.height x y).1 ∧
          ((M p).effMotion.apply (c2p ⟨x, y⟩)) 1 = (cp.mapLocal W.height x y).2) ∧
        ((M p).effMotion.toForcingRigid.r =
          if cp.cls = .upright then Complex.exp (↑cp.θ * Complex.I) else -Complex.exp (↑cp.θ * Complex.I)) ∧
        |cp.θ| < 422 / W.height ∧
        (∀ h : ℝ, 0 ≤ h → h ≤ W.height → |cp.X - h * Real.sin cp.θ| < 212) ∧
        ((M p).refl = false → cp.cls = .upright → -22 < cp.Y) :=
    fun p hp => extract_core_placement_iso W hW cs hcs hp (hinside p hp)
  let cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement := fun p =>
    if hp : p = .frame then ⟨.upright, 0, -W.height, 0⟩ else Classical.choose (hex_cp p hp)
  have hcp_frame : cp .frame = ⟨.upright, 0, -W.height, 0⟩ := dif_pos rfl
  have hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((M p).effMotion.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2 := fun p hp => by
    dsimp only [cp]; rw [dif_neg hp]; exact (Classical.choose_spec (hex_cp p hp)).1
  have hcp_r : ∀ p, (M p).effMotion.toForcingRigid.r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I) := by
    intro p; by_cases hp : p = .frame
    · subst hp
      have heff_f : (M .frame).effMotion = PlaneRigidMotion.id := by
        rw [hM_frame]; simp [PlaneIsometry.effMotion]
      have hf_r : (M .frame).effMotion.toForcingRigid.r = 1 := by
        rw [heff_f]; apply Complex.ext <;> simp [PlaneRigidMotion.toForcingRigid, PlaneRigidMotion.id]
      rw [hf_r, hcp_frame]; simp
    · simp only [cp, dif_neg hp]; exact (Classical.choose_spec (hex_cp p hp)).2.1
  have hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height := by
    intro p; by_cases hp : p = .frame
    · subst hp; rw [hcp_frame]; simp only [abs_zero]
      have hH_pos : 0 < W.height := lt_of_lt_of_le (by norm_num) (Forcing.height_ge_8000 W)
      exact div_pos (by norm_num) hH_pos
    · dsimp only [cp]; rw [dif_neg hp]; exact (Classical.choose_spec (hex_cp p hp)).2.2.1
  have hcp_shift : ∀ p, p ≠ .frame → ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |(cp p).X - h * Real.sin (cp p).θ| < 212 := by
    intro p hp; dsimp only [cp]; rw [dif_neg hp]; exact (Classical.choose_spec (hex_cp p hp)).2.2.2.1
  have hall_nonrefl : ∀ p : Forcing.PieceId W, (M p).refl = false := by
    intro p
    induction hconn p with
    | refl => rw [hM_frame]
    | tail _ hstep ih =>
      by_contra htrue
      have hrefl : (M _).refl = true := Bool.eq_true_of_not_eq_false htrue
      exact no_refl_contact_family W hW cs hcs M hM_frame hdisj hinside cp hcp_frame
        hcp_map hcp_r hcp_θ hcp_shift hstep.1.symm hrefl ih hstep.2.symm
  let m : Forcing.PieceId W → Forcing.RigidMotion := fun p => (M p).effMotion.toForcingRigid
  have hm_poly : ∀ p, (m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p) =
      (M p).mapSimplePolygon (piecePoly W hW cs hcs p) := fun p => by
    dsimp only [m]
    rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid, (M p).mapSimplePolygon_eq_of_refl_false (hall_nonrefl p)]
    simp [PlaneIsometry.effMotion, hall_nonrefl p]
  have hm_frame : m .frame = ⟨0, 1, by simp⟩ := by
    dsimp only [m]
    have heff_f : (M .frame).effMotion = PlaneRigidMotion.id := by
      rw [hM_frame]; simp [PlaneIsometry.effMotion]
    rw [heff_f]
    have ht : (PlaneRigidMotion.id.toForcingRigid).t = 0 := by
      apply Complex.ext <;> simp [PlaneRigidMotion.toForcingRigid, PlaneRigidMotion.id, p2c]
    have hr : (PlaneRigidMotion.id.toForcingRigid).r = 1 := by
      apply Complex.ext <;> simp [PlaneRigidMotion.toForcingRigid, PlaneRigidMotion.id, p2c]
    cases hm0 : PlaneRigidMotion.id.toForcingRigid
    simp only [hm0] at ht hr
    subst ht; subst hr; rfl
  refine ⟨m, cp, hm_frame, ?_, ?_, ?_, hcp_frame, ?_, hcp_r, hcp_θ, hcp_shift, ?_⟩
  · intro p q hpq; rw [hm_poly p, hm_poly q]; exact hdisj p q hpq
  · intro p
    induction hconn p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      apply Relation.ReflTransGen.tail ih
      refine ⟨hstep.1, ?_⟩
      rw [hm_poly _, hm_poly _]
      exact hstep.2
  · intro p hp; rw [hm_poly p]; exact hinside p hp
  · intro p hp x y
    dsimp only [m]; rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid]
    exact hcp_map p hp x y
  · intro p hp
    dsimp only [cp]; rw [dif_neg hp]
    exact (Classical.choose_spec (hex_cp p hp)).2.2.2.2 (hall_nonrefl p)

/-! ## 4. Step C: Soundness of `pairedWordToConn` and `pairedWordToConnEta` -/

/-- **Theorem 1 (Reflection soundness for `pairedWordToConn`)**:
If `pairedWordToConn W hW` is accepted by `CONNRefl`, then `W` accepts at height `W.height`. -/
theorem pairedWordToConn_refl_sound (W : PairedReturnWord) (hW : PairedDataSetting W)
    (hacc : CONNRefl.Accepted (pairedWordToConn W hW)) :
    W.Accepted W.height := by
  let cs := cardSpecOfPiece W
  let hcs := cardSpecOfPiece_cardFamilySpec W hW
  have hpieces : ∀ idx : Fin (2 * W.n + 3),
      ((pairedWordToConn W hW).pieces (Fin.cast rfl idx)).toSimplePolygon =
        piecePoly W hW cs hcs (pieceOfFin W idx) := fun idx =>
    pairedWordToConn_piece_toSimplePolygon W hW idx
  obtain ⟨m, _, _, hdisj, hconn, _, _⟩ :=
    elim_reflections_family W hW cs hcs (pairedWordToConn W hW) rfl hpieces hacc
  apply pairedWordToConn_sound W hW
  rw [CONN.Accepted_iff_contactConnected]
  refine ⟨fun idx => (m (pieceOfFin W idx)).toPlaneRigid, ?_, ?_⟩
  · intro i j hij
    have hne : pieceOfFin W i ≠ pieceOfFin W j := fun heq => hij (by
      have := congrArg (finOfPiece W) heq
      rwa [finOfPiece_pieceOfFin, finOfPiece_pieceOfFin] at this)
    rw [pairedWordToConn_piece_toSimplePolygon, pairedWordToConn_piece_toSimplePolygon]
    exact hdisj _ _ hne
  · intro i j
    have hi : Relation.ReflTransGen (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
          ((pairedWordToConn W hW).pieces k).toSimplePolygon)) (finOfPiece W .frame) i := by
      have hLift : ∀ p : Forcing.PieceId W,
          Relation.ReflTransGen
            (fun u v => u ≠ v ∧
              ShareSegment ((m u).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs u))
                           ((m v).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs v)))
            .frame p →
          Relation.ReflTransGen
            (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
              ((pairedWordToConn W hW).pieces k).toSimplePolygon))
            (finOfPiece W .frame) (finOfPiece W p) := by
        intro p hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          apply Relation.ReflTransGen.tail ih
          refine ⟨fun heq => hstep.1 (by
            have := congrArg (pieceOfFin W) heq
            rwa [pieceOfFin_finOfPiece, pieceOfFin_finOfPiece] at this), ?_⟩
          dsimp only [contactAdj]
          have hpc := pairedWordToConn_piece_toSimplePolygon W hW (finOfPiece W c)
          have hpb := pairedWordToConn_piece_toSimplePolygon W hW (finOfPiece W b)
          rw [pieceOfFin_finOfPiece] at hpb hpc
          rw [hpb, hpc, pieceOfFin_finOfPiece, pieceOfFin_finOfPiece]
          exact hstep.2
      simpa [finOfPiece_pieceOfFin] using hLift (pieceOfFin W i) (hconn (pieceOfFin W i))
    have hj : Relation.ReflTransGen (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
          ((pairedWordToConn W hW).pieces k).toSimplePolygon)) (finOfPiece W .frame) j := by
      have hLift : ∀ p : Forcing.PieceId W,
          Relation.ReflTransGen
            (fun u v => u ≠ v ∧
              ShareSegment ((m u).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs u))
                           ((m v).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs v)))
            .frame p →
          Relation.ReflTransGen
            (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
              ((pairedWordToConn W hW).pieces k).toSimplePolygon))
            (finOfPiece W .frame) (finOfPiece W p) := by
        intro p hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          apply Relation.ReflTransGen.tail ih
          refine ⟨fun heq => hstep.1 (by
            have := congrArg (pieceOfFin W) heq
            rwa [pieceOfFin_finOfPiece, pieceOfFin_finOfPiece] at this), ?_⟩
          dsimp only [contactAdj]
          have hpc := pairedWordToConn_piece_toSimplePolygon W hW (finOfPiece W c)
          have hpb := pairedWordToConn_piece_toSimplePolygon W hW (finOfPiece W b)
          rw [pieceOfFin_finOfPiece] at hpb hpc
          rw [hpb, hpc, pieceOfFin_finOfPiece, pieceOfFin_finOfPiece]
          exact hstep.2
      simpa [finOfPiece_pieceOfFin] using hLift (pieceOfFin W j) (hconn (pieceOfFin W j))
    have hsymm : ∀ a b,
        Relation.ReflTransGen (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
          ((pairedWordToConn W hW).pieces k).toSimplePolygon)) a b →
        Relation.ReflTransGen (contactAdj (fun k => (m (pieceOfFin W k)).toPlaneRigid.mapSimplePolygon
          ((pairedWordToConn W hW).pieces k).toSimplePolygon)) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨hxy.1.symm, hxy.2.symm⟩) ih
    exact Relation.ReflTransGen.trans (hsymm _ _ hi) hj

private def IsVPortJoint (W : PairedReturnWord)
    (m : Forcing.PieceId W → Forcing.RigidMotion) (u v : Forcing.PieceId W) : Prop :=
  ∃ (lbl : Forcing.PortLabel W) (δ : ℂ),
    u.hasOutputPort lbl ∧
    v.hasInputPort lbl ∧
    (m v).r = (m u).r * VPort.unitFrame (outPortRotQ W u lbl) ∧
    |δ.im| ≤ δ.re ∧
    ‖δ‖ ≤ 44 ∧
    ((m v).t + (m v).r * (inPortApexQ W v lbl).toComplex) -
      ((m u).t + (m u).r * (outPortApexQ W u lbl).toComplex) =
      ((m u).r * VPort.unitFrame (outPortRotQ W u lbl * tagRotQ W (portTagIdx W lbl))) * δ

private lemma card_core_in_chamber_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M : PlaneRigidMotion} {p : Forcing.PieceId W} (hp : p ≠ .frame)
    (hsub : (M.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit) :
    ∀ x y : ℝ, -2998 < x → x < 2998 → 71 < y → y < (heightNat W : ℝ) - 26 →
      M.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W := by
  have hsub' : ((PlaneIsometry.ofRigid M).mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit := by
    rwa [PlaneIsometry.mapSimplePolygon_eq_of_refl_false _ rfl]
  have h := (card_core_in_chamber_iso W hW cs hcs (M := PlaneIsometry.ofRigid M) hp hsub').1
  simpa [PlaneIsometry.effMotion, PlaneIsometry.ofRigid] using h

private lemma no_branching_of_core_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    {M₁ M₂ : Forcing.RigidMotion} {p₁ p₂ : Forcing.PieceId W}
    (hp₁ : p₁ ≠ .frame) (hp₂ : p₂ ≠ .frame)
    (hdisj : Disjoint (M₁.toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p₁)).polyInt
                      (M₂.toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p₂)).polyInt)
    (hsub₁ : (M₁.toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p₁)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit)
    (hsub₂ : (M₂.toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p₂)).polyRegion ⊆
      frameClosedChamber W ∪ frameClosedSlit)
    {cp₁ cp₂ : Forcing.CoreNormalizedPlacement}
    (hup₁ : cp₁.cls = .upright) (hup₂ : cp₂.cls = .upright)
    (hmap₁ : ∀ x y : ℝ,
      (M₁.toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = (cp₁.mapLocal W.height x y).1 ∧
      (M₁.toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = (cp₁.mapLocal W.height x y).2)
    (hmap₂ : ∀ x y : ℝ,
      (M₂.toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = (cp₂.mapLocal W.height x y).1 ∧
      (M₂.toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = (cp₂.mapLocal W.height x y).2)
    (hθ₁ : |cp₁.θ| < 422 / W.height) (hθ₂ : |cp₂.θ| < 422 / W.height)
    (hY : |cp₁.Y - cp₂.Y| < 166) :
    False := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hH_pos : 0 < W.height := by linarith only [hH_big]
  have hcore₁ := card_core_in_chamber_family W hW cs hcs hp₁ hsub₁
  have hcore₂ := card_core_in_chamber_family W hW cs hcs hp₂ hsub₂
  rw [hH_eq] at hcore₁ hcore₂
  let h : ℝ := (cp₁.Y + cp₂.Y) / 2 + W.height / 2
  have hslice : ∀ (cp : Forcing.CoreNormalizedPlacement) (M : Forcing.RigidMotion) (p : Forcing.PieceId W) (hp : p ≠ .frame),
      cp.cls = .upright → |cp.θ| < 422 / W.height → |h - cp.Y - W.height / 2| < 83 →
      (∀ x y : ℝ,
        (M.toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = (cp.mapLocal W.height x y).1 ∧
        (M.toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = (cp.mapLocal W.height x y).2) →
      (∀ x y : ℝ, -2998 < x → x < 2998 → 71 < y → y < W.height - 26 →
        M.toPlaneRigid.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W) →
      let c := cp.X - (h - cp.Y) * (Real.sin cp.θ / Real.cos cp.θ)
      0 < Real.cos cp.θ ∧ Real.cos cp.θ ≤ 1 ∧
      -3210 ≤ c - 2997 / Real.cos cp.θ ∧ c + 2997 / Real.cos cp.θ ≤ 3210 ∧
      ∀ u : ℝ, c - 2997 / Real.cos cp.θ < u → u < c + 2997 / Real.cos cp.θ →
        c2p ⟨u, h⟩ ∈ (M.toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt := by
    intro cp M p hp hup hθ hYh hmap hch c
    have hθ_small : |cp.θ| < 1 / 10 ^ 12 := by
      have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
      linarith only [hθ, this]
    have hsin_small : |Real.sin cp.θ| < 1 / 10 ^ 12 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
    have hcos_gt : 99 / 100 < Real.cos cp.θ := by
      have hsq : cp.θ ^ 2 < 1 / 10 ^ 20 := by
        rw [← sq_abs cp.θ]; exact lt_trans (pow_lt_pow_left₀ hθ_small (abs_nonneg cp.θ) (by norm_num)) (by norm_num)
      linarith [Forcing.one_sub_cos_le_half_sq cp.θ, hsq]
    have hcos_pos : 0 < Real.cos cp.θ := by linarith only [hcos_gt]
    have hcos_ne : Real.cos cp.θ ≠ 0 := ne_of_gt hcos_pos
    have hpt_ok : ∀ x : ℝ, -2997 ≤ x → x ≤ 2997 →
        let y := (h - cp.Y - x * Real.sin cp.θ) / Real.cos cp.θ
        71 < y ∧ y < W.height - 26 ∧
        M.toPlaneRigid.apply (c2p ⟨x, y⟩) = c2p ⟨c + x / Real.cos cp.θ, h⟩ := by
      intro x hx1 hx2 y
      have hYh' := abs_lt.mp hYh
      have hxsin : |x * Real.sin cp.θ| < 1 := by
        rw [abs_mul]; have hx' : |x| ≤ 2997 := abs_le.mpr ⟨hx1, hx2⟩
        nlinarith only [hx', hsin_small, abs_nonneg x, abs_nonneg (Real.sin cp.θ)]
      have hxsin' := abs_lt.mp hxsin
      have hHcos : (W.height / 2) * (1 - Real.cos cp.θ) < 1 := by
        have hθ2 : cp.θ ^ 2 ≤ (422 / W.height) ^ 2 := by
          rw [← sq_abs cp.θ]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hθ) 2
        have hcalc : (W.height / 2) * ((422 / W.height) ^ 2 / 2) = 422 ^ 2 / (4 * W.height) := by
          field_simp [ne_of_gt hH_pos]; ring
        have hsmall : 422 ^ 2 / (4 * W.height) < 1 := by rw [div_lt_iff₀ (by linarith only [hH_big])]; linarith only [hH_big]
        nlinarith [Forcing.one_sub_cos_le_half_sq cp.θ, hθ2, hcalc, hsmall, hH_pos]
      have hy_lo : 71 < y := by dsimp [y]; rw [lt_div_iff₀ hcos_pos]; nlinarith only [hYh'.1, hxsin'.2, hcos_gt, hH_big, Real.cos_le_one cp.θ]
      have hy_hi : y < W.height - 26 := by dsimp [y]; rw [div_lt_iff₀ hcos_pos]; nlinarith only [hYh'.2, hxsin'.1, hHcos, hcos_gt, hH_big, Real.cos_le_one cp.θ]
      refine ⟨hy_lo, hy_hi, ?_⟩
      ext idx; fin_cases idx
      · change (M.toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = (c2p ⟨c + x / Real.cos cp.θ, h⟩) 0
        rw [(hmap x y).1]; simp only [Forcing.CoreNormalizedPlacement.mapLocal, hup, Forcing.CoreNormalizedPlacement.mapCore, c2p, Matrix.cons_val_zero]
        dsimp only [c, y]; field_simp [hcos_ne]
        have hsc := Real.sin_sq_add_cos_sq cp.θ; linear_combination x * hsc
      · change (M.toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = (c2p ⟨c + x / Real.cos cp.θ, h⟩) 1
        rw [(hmap x y).2]; simp only [Forcing.CoreNormalizedPlacement.mapLocal, hup, Forcing.CoreNormalizedPlacement.mapCore]
        change cp.Y + x * Real.sin cp.θ + y * Real.cos cp.θ = h
        dsimp only [y]; field_simp [hcos_ne]; ring
    have hleft := hpt_ok (-2997) (by norm_num) (by norm_num)
    have hright := hpt_ok 2997 (by norm_num) (by norm_num)
    have hch_l := hch (-2997) _ (by norm_num) (by norm_num) hleft.1 hleft.2.1
    have hch_r := hch 2997 _ (by norm_num) (by norm_num) hright.1 hright.2.1
    have hl_eq : M.toPlaneRigid.apply (c2p ⟨-2997, (h - cp.Y - (-2997) * Real.sin cp.θ) / Real.cos cp.θ⟩) =
        c2p ⟨c + (-2997) / Real.cos cp.θ, h⟩ := hleft.2.2
    have hr_eq : M.toPlaneRigid.apply (c2p ⟨2997, (h - cp.Y - 2997 * Real.sin cp.θ) / Real.cos cp.θ⟩) =
        c2p ⟨c + 2997 / Real.cos cp.θ, h⟩ := hright.2.2
    rw [hl_eq] at hch_l; rw [hr_eq] at hch_r
    have hneg_div : c + (-2997 : ℝ) / Real.cos cp.θ = c - 2997 / Real.cos cp.θ := by ring
    refine ⟨hcos_pos, Real.cos_le_one cp.θ, by simpa [c2p, hneg_div] using hch_l.1, by simpa [c2p] using hch_r.2.1, ?_⟩
    intro u hu1 hu2
    let x := (u - c) * Real.cos cp.θ
    have hx_lo : -2997 ≤ x := by
      dsimp [x]; have h1 := mul_lt_mul_of_pos_right hu1 hcos_pos
      have h2 : (c - 2997 / Real.cos cp.θ) * Real.cos cp.θ = c * Real.cos cp.θ - 2997 := by field_simp [hcos_ne]
      linarith only [h1, h2]
    have hx_hi : x ≤ 2997 := by
      dsimp [x]; have h1 := mul_lt_mul_of_pos_right hu2 hcos_pos
      have h2 : (c + 2997 / Real.cos cp.θ) * Real.cos cp.θ = c * Real.cos cp.θ + 2997 := by field_simp [hcos_ne]
      linarith only [h1, h2]
    have hpt := hpt_ok x hx_lo hx_hi
    have hu_eq : c + x / Real.cos cp.θ = u := by dsimp [x]; field_simp [hcos_ne]; ring
    rw [hu_eq] at hpt
    rw [PlaneRigidMotion.polyInt_mapSimplePolygon]
    refine ⟨c2p ⟨x, (h - cp.Y - x * Real.sin cp.θ) / Real.cos cp.θ⟩, ?_, hpt.2.2⟩
    have hS := hcs.valid p hp
    have hpoly : piecePoly W hW cs hcs p = cardPolySimple (cs p) hS := by
      unfold piecePoly; rw [dif_neg hp]
    rw [hpoly]; apply cardPoly_core_subset_interior hS
    have hM_eq : (8000 * (cs p).M : ℝ) = W.height := by
      rw [hcs.M_eq p hp, ← hH_eq]; exact_mod_cast (heightNat_eq_8000_mul_halfSlabCount W).symm
    rw [hM_eq]
    refine ⟨by simp [c2p]; linarith only [hx_lo], by simp [c2p]; linarith only [hx_hi],
            by simp [c2p]; linarith only [hpt.1], by simp [c2p]; linarith only [hpt.2.1]⟩
  have hY₁ : |h - cp₁.Y - W.height / 2| < 83 := by
    have : h - cp₁.Y - W.height / 2 = (cp₂.Y - cp₁.Y) / 2 := by dsimp [h]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]; linarith only [hY]
  have hY₂ : |h - cp₂.Y - W.height / 2| < 83 := by
    have : h - cp₂.Y - W.height / 2 = (cp₁.Y - cp₂.Y) / 2 := by dsimp [h]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hY]
  obtain ⟨hc1_pos, hc1_le, hL1, hR1, hin1⟩ := hslice cp₁ M₁ p₁ hp₁ hup₁ hθ₁ hY₁ hmap₁ hcore₁
  obtain ⟨hc2_pos, hc2_le, hL2, hR2, hin2⟩ := hslice cp₂ M₂ p₂ hp₂ hup₂ hθ₂ hY₂ hmap₂ hcore₂
  let c₁ := cp₁.X - (h - cp₁.Y) * (Real.sin cp₁.θ / Real.cos cp₁.θ)
  let c₂ := cp₂.X - (h - cp₂.Y) * (Real.sin cp₂.θ / Real.cos cp₂.θ)
  let L₁ := c₁ - 2997 / Real.cos cp₁.θ; let R₁ := c₁ + 2997 / Real.cos cp₁.θ
  let L₂ := c₂ - 2997 / Real.cos cp₂.θ; let R₂ := c₂ + 2997 / Real.cos cp₂.θ
  have hlen₁ : 5994 ≤ R₁ - L₁ := by
    dsimp [L₁, R₁]; have : (2997 : ℝ) ≤ 2997 / Real.cos cp₁.θ := by rw [le_div_iff₀ hc1_pos]; nlinarith only [hc1_le]
    linarith only [this]
  have hlen₂ : 5994 ≤ R₂ - L₂ := by
    dsimp [L₂, R₂]; have : (2997 : ℝ) ≤ 2997 / Real.cos cp₂.θ := by rw [le_div_iff₀ hc2_pos]; nlinarith only [hc2_le]
    linarith only [this]
  have hsep : R₁ ≤ L₂ ∨ R₂ ≤ L₁ := by
    by_contra hnot
    have h1 : L₂ < R₁ := lt_of_not_ge (fun hle => hnot (Or.inl hle))
    have h2 : L₁ < R₂ := lt_of_not_ge (fun hle => hnot (Or.inr hle))
    let u := (max L₁ L₂ + min R₁ R₂) / 2
    have hlt : max L₁ L₂ < min R₁ R₂ := lt_min (max_lt (by linarith only [hlen₁]) h1) (max_lt h2 (by linarith only [hlen₂]))
    have hu1 : L₁ < u := lt_of_le_of_lt (le_max_left L₁ L₂) (by dsimp [u]; linarith only [hlt])
    have hu2 : u < R₁ := lt_of_lt_of_le (by dsimp [u]; linarith only [hlt]) (min_le_left R₁ R₂)
    have hu3 : L₂ < u := lt_of_le_of_lt (le_max_right L₁ L₂) (by dsimp [u]; linarith only [hlt])
    have hu4 : u < R₂ := lt_of_lt_of_le (by dsimp [u]; linarith only [hlt]) (min_le_right R₁ R₂)
    exact Set.disjoint_left.mp hdisj (hin1 u hu1 hu2) (hin2 u hu3 hu4)
  rcases hsep with h12 | h21
  · linarith only [hL1, hR1, hL2, hR2, hlen₁, hlen₂, h12]
  · linarith only [hL1, hR1, hL2, hR2, hlen₁, hlen₂, h21]

set_option maxHeartbeats 600000 in
private lemma classify_contact_vport_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    (cs : Forcing.PieceId W → CardSpec) (hcs : CardFamilySpec W cs)
    (m : Forcing.PieceId W → Forcing.RigidMotion)
    (hm_frame_id : (m .frame).toPlaneRigid = PlaneRigidMotion.id)
    (hdisj : ∀ p q : Forcing.PieceId W, p ≠ q →
      Disjoint ((m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p)).polyInt
               ((m q).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs q)).polyInt)
    (hinside : ∀ p : Forcing.PieceId W, p ≠ .frame →
      ((m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p)).polyRegion ⊆
        frameClosedChamber W ∪ frameClosedSlit)
    (cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement)
    (hcp_frame : cp .frame = ⟨.upright, 0, -W.height, 0⟩)
    (hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2)
    (hcp_r : ∀ p, (m p).r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I))
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    (hcp_shift : ∀ p, p ≠ .frame → ∀ h : ℝ, 0 ≤ h → h ≤ W.height → |(cp p).X - h * Real.sin (cp p).θ| < 212)
    {p q : Forcing.PieceId W} (hpq : p ≠ q)
    (hsh : ShareSegment ((m p).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs p))
                        ((m q).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs q))) :
    (cp p).cls = (cp q).cls ∧ (IsVPortJoint W m p q ∨ IsVPortJoint W m q p) := by
  let M : Forcing.PieceId W → PlaneIsometry := fun r => PlaneIsometry.ofRigid (m r).toPlaneRigid
  have hM_refl : ∀ r, (M r).refl = false := fun _ => rfl
  have hM_frame : M .frame = ⟨false, PlaneRigidMotion.id⟩ := by
    simp [M, PlaneIsometry.ofRigid, hm_frame_id]
  have hM_eff_r : ∀ r, (M r).effMotion.toForcingRigid = m r := fun r => by
    simp only [M, PlaneIsometry.effMotion, PlaneIsometry.ofRigid, Bool.false_eq_true, ↓reduceIte]
    have heq := PlaneRigidMotion.toForcingRigid_toPlaneRigid (m r).toPlaneRigid
    have ht : (m r).toPlaneRigid.toForcingRigid.t = (m r).t := by
      have h := congrArg (fun R : PlaneRigidMotion => p2c R.trans) heq
      simp [PlaneRigidMotion.toForcingRigid, Forcing.RigidMotion.toPlaneRigid, p2c, c2p]
    have hr : (m r).toPlaneRigid.toForcingRigid.r = (m r).r := by
      have h := congrArg (fun R : PlaneRigidMotion => p2c R.rot) heq
      simp [PlaneRigidMotion.toForcingRigid, Forcing.RigidMotion.toPlaneRigid, p2c, c2p]
    cases hm1 : (m r).toPlaneRigid.toForcingRigid
    cases hm2 : m r
    simp only [hm1] at ht hr
    simp only [hm2] at ht hr
    subst ht; subst hr; rfl
  have hM_poly : ∀ r, (M r).mapSimplePolygon (piecePoly W hW cs hcs r) =
      (m r).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs r) := fun r =>
    (M r).mapSimplePolygon_eq_of_refl_false (hM_refl r) _
  let placed : Forcing.PieceId W → SimplePolygon :=
    fun r => (m r).toPlaneRigid.mapSimplePolygon (piecePoly W hW cs hcs r)
  have hplaced_frame : placed .frame = (framePoly W hW).toSimplePolygon := by
    dsimp [placed]; rw [hm_frame_id]; unfold piecePoly; rw [dif_pos rfl]
    exact mapSimplePolygon_id_eq _
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have htag_ne : ∀ k, tagRotQ W k ≠ 0 := tagRotQ_unit_ne_zero W
  have hmul_ne : ∀ u v : GaussianRat, u ≠ 0 → v ≠ 0 → u * v ≠ 0 := fun u v hu hv h0 => by
    have hc := congrArg GaussianRat.toComplex h0
    rw [GaussianRat.toComplex_mul, GaussianRat.toComplex_zero] at hc
    exact (mul_eq_zero.mp hc).elim (VPort.toComplex_ne_zero_of_ne_zero hu) (VPort.toComplex_ne_zero_of_ne_zero hv)
  have heps4_small : 4 * W.eps ^ 4 ≤ 1 / 4 := by
    have h0 := Forcing.eps_pos W
    have h1 : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
    have h2 : W.eps ^ 2 < 1 / 100 := by nlinarith
    nlinarith
  obtain ⟨i, j, a, b, hab, hseg⟩ := shareSegment_exists_edge_pair hsh
  have hedge_desc : ∀ (r s : Forcing.PieceId W) (hrs : r ≠ s)
      (ir : ZMod ((placed r).m + 3)) (is_ : ZMod ((placed s).m + 3)),
      segment ℝ a b ⊆ segment ℝ ((placed r).poly.vertex ir) ((placed r).poly.vertex (ir + 1)) ∩
                      segment ℝ ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1)) →
      let v₁ := (placed r).poly.vertex ir
      let v₂ := (placed r).poly.vertex (ir + 1)
      (∃ d : Fin 6, EdgeParallel v₁ v₂ (Forcing.tagAngle W (pieceTagIdx W r) + baseDir d + (cp r).θ)) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        r.hasOutputPort lbl ∧
        EdgeParallel v₁ v₂ (Forcing.tagAngle W (portTagIdx W lbl) +
          (if isUpper then baseDir 5 else baseDir 1) +
          (Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ)) ∧
        (∃ (g : GaussianRat) (_hp : VPort.AdmissibleParams (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g),
          ((m r).toPlaneRigid.apply '' capImg VPort.protoOutUpper (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g ⊆ (placed r).polyInt ∧
           (m r).toPlaneRigid.apply '' capImg VPort.protoOutLower (outPortApexQ W r lbl) (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g ⊆ (placed r).polyInt) ∧
          (isUpper = true →
            v₁ = (m r).toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (2 : Fin 7)).toComplex) ∧
            v₂ = (m r).toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (3 : Fin 7)).toComplex)) ∧
          (isUpper = false →
            v₁ = (m r).toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutLower (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (4 : Fin 7)).toComplex) ∧
            v₂ = (m r).toPlaneRigid.apply (c2p (outPortApexQ W r lbl + VPort.tunedVert VPort.protoOutLower (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)) g (5 : Fin 7)).toComplex)))) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        r.hasInputPort lbl ∧
        EdgeParallel v₁ v₂ (Forcing.tagAngle W (portTagIdx W lbl) +
          (if isUpper then baseDir 5 else baseDir 1) + (cp r).θ) ∧
        (∃ (g : GaussianRat) (_hp : VPort.AdmissibleParams (tagRotQ W (portTagIdx W lbl)) g),
          ((m r).toPlaneRigid.apply '' capImg VPort.protoInUpper (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) g ⊆ (placed r).polyInt ∧
           (m r).toPlaneRigid.apply '' capImg VPort.protoInLower (inPortApexQ W r lbl) (tagRotQ W (portTagIdx W lbl)) g ⊆ (placed r).polyInt) ∧
          (isUpper = true →
            v₁ = (m r).toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lbl)) g (6 : Fin 7)).toComplex) ∧
            v₂ = (m r).toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lbl)) g (0 : Fin 7)).toComplex)) ∧
          (isUpper = false →
            v₁ = (m r).toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lbl)) g (0 : Fin 7)).toComplex) ∧
            v₂ = (m r).toPlaneRigid.apply (c2p (inPortApexQ W r lbl + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lbl)) g (1 : Fin 7)).toComplex)))) ∨
      (r ≠ .frame ∧
        EdgeParallel v₁ v₂ (Forcing.tagAngle W 0 + baseDir 3 + (cp r).θ) ∧
        ∀ z ∈ segment ℝ v₁ v₂,
          ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
            4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧
            z = (m r).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) := by
    intro r s hrs ir is_ hsub_rs
    have hdesc := edge_desc_nonrefl W hW cs hcs M hM_frame cp hcp_frame
      (fun q => by rw [hM_eff_r q]; exact hcp_r q) r (hM_refl r)
      (P_other := placed s)
      (fun hrf => by
        subst hrf
        have h1 := hdisj s .frame hrs.symm
        change Disjoint (placed s).polyInt (placed .frame).polyInt at h1
        rw [hplaced_frame] at h1
        exact h1)
      (fun hrf i' x' hx' => by
        have hsf : s ≠ .frame := by subst hrf; exact hrs.symm
        exact cardPoly_placed_inward_disk_iso W hW cs hcs (M s) s hsf i' hx')
      hab ir is_ hsub_rs
    simp only [hM_eff_r r] at hdesc
    exact hdesc
  have hsep : ∀ {m₁ m₂ : ℕ} {d₁ d₂ : Fin 6} {δ₁ δ₂ : ℝ},
      m₁ ≤ 2 * W.pieceCount → m₂ ≤ 2 * W.pieceCount →
      |δ₁| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 →
      |δ₂| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 →
      EdgeParallel ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1)) (Forcing.tagAngle W m₁ + baseDir d₁ + δ₁) →
      EdgeParallel ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1)) (Forcing.tagAngle W m₂ + baseDir d₂ + δ₂) →
      m₁ = m₂ ∧ d₁ = d₂ ∧ δ₁ = δ₂ := by
    intro m₁ m₂ d₁ d₂ δ₁ δ₂ hm₁ hm₂ hδ₁ hδ₂ hp1 hp2
    obtain ⟨k, hk⟩ := edgeParallel_of_shareSegment hab hseg hp1 hp2
    obtain ⟨s, hs_le, hs_sep⟩ := baseDir_sep d₁ d₂
    let d₁' : ℝ := baseDir d₁ + (s : ℝ) * Real.pi
    have hd_range : |d₁' - baseDir d₂| ≤ Real.pi / 2 := by
      dsimp [d₁']; rwa [show baseDir d₁ + (s : ℝ) * Real.pi - baseDir d₂ = baseDir d₁ - baseDir d₂ + (s : ℝ) * Real.pi by ring]
    have hd_sep : d₁' = baseDir d₂ ∨ (32 / 100 : ℝ) < |d₁' - baseDir d₂| := by
      rcases hs_sep with rfl | hgt
      · left; dsimp [d₁']
        have hs0 : s = 0 := by
          simp only [sub_self, zero_add] at hs_le
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [abs_mul, abs_of_pos Real.pi_pos] at hs_le; nlinarith [Real.pi_pos]
        simp [hs0]
      · right; dsimp [d₁']; rwa [show baseDir d₁ + (s : ℝ) * Real.pi - baseDir d₂ = baseDir d₁ - baseDir d₂ + (s : ℝ) * Real.pi by ring]
    have hpar : ∃ k' : ℤ, Forcing.tagAngle W m₁ + d₁' + δ₁ - (Forcing.tagAngle W m₂ + baseDir d₂ + δ₂) = (k' : ℝ) * Real.pi :=
      ⟨k + s, by dsimp [d₁']; push_cast; linarith⟩
    have ⟨hm_eq, hd_eq'⟩ := Forcing.lemma_6_1_step2_tag_separation W hm₁ hm₂ hd_range hd_sep hδ₁ hδ₂ hpar
    have hd_eq : d₁ = d₂ := by
      rcases hs_sep with heq | hgt
      · exact heq
      · exfalso
        have h0 : d₁' - baseDir d₂ = 0 := sub_eq_zero.mpr hd_eq'
        dsimp [d₁'] at h0
        rw [show baseDir d₁ - baseDir d₂ + (s : ℝ) * Real.pi = d₁' - baseDir d₂ by dsimp [d₁']; ring, h0, abs_zero] at hgt
        linarith
    rw [hm_eq, hd_eq] at hk
    have hδ_diff : δ₁ - δ₂ = (k : ℝ) * Real.pi := by linarith
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hkpi : Real.pi ≤ |δ₁ - δ₂| := by rw [hδ_diff, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      have hpert : |δ₁ - δ₂| ≤ 8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 := by
        have hsum : (4 * Forcing.WCh / W.height + 4 * W.eps ^ 4) + (4 * Forcing.WCh / W.height + 4 * W.eps ^ 4) =
            8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 := by ring
        linarith [abs_sub δ₁ δ₂]
      have hsmall : 8 * Forcing.WCh / W.height + 8 * W.eps ^ 4 < 1 := by
        have h1' : 8 * Forcing.WCh / W.height < 1 / 2 := by
          unfold Forcing.WCh; rw [div_lt_iff₀ (by linarith only [hH_big])]; linarith only [hH_big]
        linarith only [h1', heps4_small]
      linarith [Real.pi_gt_three]
    rw [hk0, Int.cast_zero, zero_mul] at hδ_diff
    exact ⟨hm_eq, hd_eq, by linarith⟩
  have hθ_le : ∀ r, |(cp r).θ| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 := fun r => by
    have h1 := hcp_θ r
    have h2 : 422 / W.height ≤ 4 * Forcing.WCh / W.height := by
      unfold Forcing.WCh; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH_big])
    linarith [show (0 : ℝ) ≤ 4 * W.eps ^ 4 by positivity]
  have hout_δ_le : ∀ r lbl, |Complex.arg (outPortRotQ W r lbl).toComplex + (cp r).θ| ≤
      4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 := fun r lbl => by
    have h1 := (outPortRotQ_props W hW r lbl).2
    have h2 := hcp_θ r
    have h3 : 422 / W.height ≤ 4 * Forcing.WCh / W.height := by
      unfold Forcing.WCh; exact div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH_big])
    exact le_trans (abs_add_le _ _) (by linarith)
  have hport_band_sign : ∀ (r : Forcing.PieceId W) (P : VPort.Prototype7) (apex a_p g : GaussianRat)
      (_hp : VPort.AdmissibleParams a_p g),
      (r = .frame → apex = rootApexQ) →
      (r ≠ .frame → (-2201 : ℝ) ≤ (apex.re : ℝ) ∧ (apex.re : ℝ) ≤ -1799 ∧
        (|(apex.im : ℝ) - 0| ≤ 1 / 10 ^ 6 ∨ |(apex.im : ℝ) - W.height| ≤ 1 / 10 ^ 6)) →
      a ∈ segment ℝ ((m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g P.desigIdx).toComplex))
                    ((m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex)) →
      ((cp r).cls = .upright → a 0 < 0) ∧ ((cp r).cls = .halfTurned → 0 < a 0) := by
    intro r P apex a_p g hp hfr hmov ha_seg
    rw [segment_eq_image] at ha_seg
    rcases ha_seg with ⟨lam, ⟨hl0, hl1⟩, hxeq⟩
    set w : ℂ := apex.toComplex + ((1 - lam) • (VPort.tunedVert P a_p g P.desigIdx).toComplex +
        lam • (VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex)
    have ha_w : a = (m r).toPlaneRigid.apply (c2p w) := by
      have hM : ∀ z : ℂ, p2c ((m r).toPlaneRigid.apply (c2p z)) = (m r).t + (m r).r * z := fun z => by
        apply Complex.ext <;> simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply,
          PlaneRigidMotion.rotApply, p2c, c2p] <;> ring
      rw [← c2p_p2c a, ← hxeq]
      have hlin : p2c ((1 - lam) • (m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g P.desigIdx).toComplex) +
          lam • (m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex)) =
          (1 - lam) • p2c ((m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g P.desigIdx).toComplex)) +
          lam • p2c ((m r).toPlaneRigid.apply (c2p (apex + VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex)) := by
        apply Complex.ext <;> simp [p2c]
      rw [← c2p_p2c ((m r).toPlaneRigid.apply (c2p w)), hlin, hM, hM, hM, GaussianRat.toComplex_add, GaussianRat.toComplex_add]
      congr 1; dsimp [w]; apply Complex.ext <;> simp <;> ring
    have htv_norm : ‖(1 - lam) • (VPort.tunedVert P a_p g P.desigIdx).toComplex +
        lam • (VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex‖ ≤ 22 := by
      have h1 := tunedVert_norm_le_22 P hp P.desigIdx
      have h2 := tunedVert_norm_le_22 P hp (VPort.next7 P.desigIdx)
      calc _ ≤ ‖(1 - lam) • (VPort.tunedVert P a_p g P.desigIdx).toComplex‖ +
               ‖lam • (VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex‖ := norm_add_le _ _
        _ = (1 - lam) * ‖(VPort.tunedVert P a_p g P.desigIdx).toComplex‖ +
            lam * ‖(VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hl0]
        _ ≤ 22 := by nlinarith
    have hre_d : |w.re - (apex.re : ℝ)| ≤ 22 := by
      have : w.re - (apex.re : ℝ) = ((1 - lam) • (VPort.tunedVert P a_p g P.desigIdx).toComplex +
          lam • (VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex).re := by dsimp [w]; simp [GaussianRat.toComplex]
      rw [this]; exact le_trans (Complex.abs_re_le_norm _) htv_norm
    have him_d : |w.im - (apex.im : ℝ)| ≤ 22 := by
      have : w.im - (apex.im : ℝ) = ((1 - lam) • (VPort.tunedVert P a_p g P.desigIdx).toComplex +
          lam • (VPort.tunedVert P a_p g (VPort.next7 P.desigIdx)).toComplex).im := by dsimp [w]; simp [GaussianRat.toComplex]
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) htv_norm
    by_cases hrf : r = .frame
    · subst hrf
      have hap : apex = rootApexQ := hfr rfl
      have ha0 : a 0 = w.re := by
        rw [ha_w, hm_frame_id]; simp [PlaneRigidMotion.id, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, c2p]
      have hre_r : (apex.re : ℝ) = -2000 := by rw [hap]; unfold rootApexQ; norm_num
      have hcls_f : (cp .frame).cls = .upright := by rw [hcp_frame]
      refine ⟨fun _ => ?_, fun h => by rw [hcls_f] at h; cases h⟩
      rw [ha0]; linarith [(abs_le.mp hre_d).2, hre_r]
    · have ⟨hre_lo, hre_hi, him_h⟩ := hmov hrf
      have hwx : -2241 ≤ w.re ∧ w.re ≤ -1759 := by
        have h := abs_le.mp hre_d; constructor <;> linarith
      have ha0_eq : a 0 = ((cp r).mapLocal W.height w.re w.im).1 := by
        rw [ha_w]; exact (hcp_map r hrf w.re w.im).1
      rcases him_h with hh0 | hhH
      · have hband := Forcing.lemma_6_1_step3_port_bands hH_big (hcp_θ r) (hcp_shift r hrf 0 le_rfl (by linarith only [hH_big]))
          hwx (le_trans (abs_sub_le w.im (apex.im : ℝ) 0) (by linarith))
        rw [ha0_eq]
        refine ⟨fun hup => ?_, fun hht => ?_⟩
        · simp only [Forcing.CoreNormalizedPlacement.mapLocal, hup, Forcing.CoreNormalizedPlacement.mapCore]; linarith [hband.1.2]
        · simp only [Forcing.CoreNormalizedPlacement.mapLocal, hht, Forcing.CoreNormalizedPlacement.mapCore]
          have h2 := hband.2 (by rw [sub_zero]; exact hcp_shift r hrf W.height (by linarith only [hH_big]) le_rfl)
          linarith [h2.1]
      · have hband := Forcing.lemma_6_1_step3_port_bands hH_big (hcp_θ r) (hcp_shift r hrf W.height (by linarith only [hH_big]) le_rfl)
          hwx (le_trans (abs_sub_le w.im (apex.im : ℝ) W.height) (by linarith))
        rw [ha0_eq]
        refine ⟨fun hup => ?_, fun hht => ?_⟩
        · simp only [Forcing.CoreNormalizedPlacement.mapLocal, hup, Forcing.CoreNormalizedPlacement.mapCore]; linarith [hband.1.2]
        · simp only [Forcing.CoreNormalizedPlacement.mapLocal, hht, Forcing.CoreNormalizedPlacement.mapCore]
          have h2 := hband.2 (by rw [sub_self]; exact hcp_shift r hrf 0 le_rfl (by linarith only [hH_big]))
          linarith [h2.1]
  have hout_apex_bounds : ∀ r lbl, r ≠ .frame → r.hasOutputPort lbl →
      (-2201 : ℝ) ≤ ((outPortApexQ W r lbl).re : ℝ) ∧ ((outPortApexQ W r lbl).re : ℝ) ≤ -1799 ∧
      (|((outPortApexQ W r lbl).im : ℝ) - 0| ≤ 1 / 10 ^ 6 ∨ |((outPortApexQ W r lbl).im : ℝ) - W.height| ≤ 1 / 10 ^ 6) := by
    intro r lbl hrf hhas
    have hd_norm : ∀ i a, ‖(W.fwd i a).d.toComplex‖ < 1 / 10 ^ 6 := fun i a => by
      have hsum := hW.offset_sum
      have hle : max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ ≤
          ∑ k : Fin W.n, max ‖(W.fwd k false).d.toComplex‖ ‖(W.fwd k true).d.toComplex‖ :=
        Finset.single_le_sum (f := fun k : Fin W.n => max ‖(W.fwd k false).d.toComplex‖ ‖(W.fwd k true).d.toComplex‖)
          (fun k _ => le_trans (norm_nonneg _) (le_max_left _ _)) (Finset.mem_univ i)
      have ha_le : ‖(W.fwd i a).d.toComplex‖ ≤ max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ := by
        cases a <;> [exact le_max_left _ _; exact le_max_right _ _]
      linarith [Forcing.eps_lt_inv_1e7 W, show (10 ^ 7 : ℝ)⁻¹ < 1 / 10 ^ 6 by norm_num]
    cases r with
    | frame => exact absurd rfl hrf
    | terminal => simp [Forcing.PieceId.hasOutputPort] at hhas
    | turn =>
      simp only [outPortApexQ, Rat.cast_natCast, hH_eq, sub_self, abs_zero]
      exact ⟨by norm_num, by norm_num, Or.inr (by norm_num)⟩
    | card i a =>
      cases lbl with
      | A _ =>
        have hre : |((W.fwd i a).d.re : ℝ)| ≤ 1 / 10 ^ 6 :=
          le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm (W.fwd i a).d.toComplex) (hd_norm i a))
        have him : |((W.fwd i a).d.im : ℝ)| ≤ 1 / 10 ^ 6 :=
          le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm (W.fwd i a).d.toComplex) (hd_norm i a))
        have hre' := abs_le.mp hre
        simp only [outPortApexQ, GaussianRat.add_re, GaussianRat.add_im, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat,
          Rat.cast_natCast, hH_eq]
        refine ⟨by linarith, by linarith, Or.inr (by simpa using him)⟩
      | B _ =>
        have hs : (sShiftQ (i.1 + 1) : ℝ) = 200 ∨ (sShiftQ (i.1 + 1) : ℝ) = -200 := by
          unfold sShiftQ; split_ifs <;> [left; right] <;> norm_num
        simp only [outPortApexQ, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast, hH_eq, sub_self, abs_zero]
        rcases hs with hs | hs <;> rw [hs] <;> exact ⟨by norm_num, by norm_num, Or.inr (by norm_num)⟩
  have hin_apex_bounds : ∀ r lbl, r ≠ .frame → r.hasInputPort lbl →
      (-2201 : ℝ) ≤ ((inPortApexQ W r lbl).re : ℝ) ∧ ((inPortApexQ W r lbl).re : ℝ) ≤ -1799 ∧
      (|((inPortApexQ W r lbl).im : ℝ) - 0| ≤ 1 / 10 ^ 6 ∨ |((inPortApexQ W r lbl).im : ℝ) - W.height| ≤ 1 / 10 ^ 6) := by
    intro r lbl hrf _
    cases r with
    | frame => exact absurd rfl hrf
    | turn => simp only [inPortApexQ]; exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
    | terminal => simp only [inPortApexQ]; exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
    | card i a =>
      cases lbl with
      | A _ => simp only [inPortApexQ]; exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
      | B _ =>
        have hs : (sShiftQ (i.1 + 1) : ℝ) = 200 ∨ (sShiftQ (i.1 + 1) : ℝ) = -200 := by
          unfold sShiftQ; split_ifs <;> [left; right] <;> norm_num
        simp only [inPortApexQ, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
        rcases hs with hs | hs <;> rw [hs] <;> exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
  have hglobal_frame : ∀ {r₁ r₂ : Forcing.PieceId W} {a₁ a₂ : GaussianRat} {lbl : Forcing.PortLabel W}
      {δ₁ δ₂ : ℝ},
      (cp r₁).cls = (cp r₂).cls →
      a₁ ≠ 0 → a₂ ≠ 0 →
      Complex.arg a₁.toComplex + (cp r₁).θ = Forcing.tagAngle W (portTagIdx W lbl) + δ₁ →
      Complex.arg a₂.toComplex + (cp r₂).θ = Forcing.tagAngle W (portTagIdx W lbl) + δ₂ →
      δ₁ = δ₂ →
      (m r₁).r * VPort.unitFrame a₁ = (m r₂).r * VPort.unitFrame a₂ := by
    intro r₁ r₂ a₁ a₂ lbl δ₁ δ₂ hcls ha₁ ha₂ h1 h2 hδ
    have hu_exp : ∀ z : GaussianRat, z ≠ 0 → VPort.unitFrame z = Complex.exp (↑(Complex.arg z.toComplex) * Complex.I) := fun z hz => by
      unfold VPort.unitFrame
      have h := Complex.norm_mul_exp_arg_mul_I z.toComplex
      have hn0 : (‖z.toComplex‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (VPort.toComplex_ne_zero_of_ne_zero hz))
      rw [div_eq_iff hn0, mul_comm]; exact h.symm
    have hsum : Complex.arg a₁.toComplex + (cp r₁).θ = Complex.arg a₂.toComplex + (cp r₂).θ := by linarith
    rw [hcp_r r₁, hcp_r r₂, hcls, hu_exp a₁ ha₁, hu_exp a₂ ha₂]
    split_ifs
    · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have ha1_eq : ↑(cp r₁).θ * Complex.I + ↑(Complex.arg a₁.toComplex) * Complex.I =
          ↑(Complex.arg a₁.toComplex + (cp r₁).θ) * Complex.I := by push_cast; ring
      have ha2_eq : ↑(cp r₂).θ * Complex.I + ↑(Complex.arg a₂.toComplex) * Complex.I =
          ↑(Complex.arg a₂.toComplex + (cp r₂).θ) * Complex.I := by push_cast; ring
      rw [ha1_eq, ha2_eq, hsum]
    · rw [neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 2
      have ha1_eq : ↑(cp r₁).θ * Complex.I + ↑(Complex.arg a₁.toComplex) * Complex.I =
          ↑(Complex.arg a₁.toComplex + (cp r₁).θ) * Complex.I := by push_cast; ring
      have ha2_eq : ↑(cp r₂).θ * Complex.I + ↑(Complex.arg a₂.toComplex) * Complex.I =
          ↑(Complex.arg a₂.toComplex + (cp r₂).θ) * Complex.I := by push_cast; ring
      rw [ha1_eq, ha2_eq, hsum]
  have hdesc_p := hedge_desc p q hpq i j hseg
  have hdesc_q := hedge_desc q p hpq.symm j i (fun z hz => ⟨(hseg hz).2, (hseg hz).1⟩)
  dsimp only at hdesc_p hdesc_q
  have ha_p : a ∈ segment ℝ ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1)) :=
    (hseg (left_mem_segment ℝ a b)).1
  have ha_q : a ∈ segment ℝ ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1)) :=
    (hseg (left_mem_segment ℝ a b)).2
  have hout_arg : ∀ (r : Forcing.PieceId W) (lbl : Forcing.PortLabel W),
      Complex.arg (outPortRotQ W r lbl * tagRotQ W (portTagIdx W lbl)).toComplex =
        Complex.arg (outPortRotQ W r lbl).toComplex + Forcing.tagAngle W (portTagIdx W lbl) := fun r lbl => by
    have hrot := outPortRotQ_props W hW r lbl
    have hle : portTagIdx W lbl ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lbl).2; omega
    rw [GaussianRat.toComplex_mul, arg_mul_nonzero_small
      (VPort.toComplex_ne_zero_of_ne_zero hrot.1) (VPort.toComplex_ne_zero_of_ne_zero (htag_ne _))
      (le_trans hrot.2 heps4_small)
      (by rw [arg_tagRotQ W hle]; have hb := (Forcing.eq12_tag_gaps W).1 _ hle; rw [abs_of_nonneg hb.1]; linarith),
      arg_tagRotQ W hle]
  have hbase_ite : ∀ b : Bool, (if b = true then baseDir 5 else baseDir 1) = baseDir (if b then 5 else 1) := by
    intro b; cases b <;> rfl
  have hspine_mem_void : ∀ (r : Forcing.PieceId W) (hrf : r ≠ .frame) {x_loc y_loc : ℝ},
      (x_loc = 3001 ∨ x_loc = -3001) → 4049 ≤ y_loc → y_loc ≤ W.height - 4049 →
      (m r).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩) ∈ frameOpenVoid W := by
    intro r hrf x_loc y_loc hx_loc hy_lo hy_hi
    have h1 := spine_pt_mem_frameOpenVoid_iso W hW cs hcs
      (M := M) (fun r' hr' => by rw [hM_poly r']; exact hinside r' hr')
      (fun r' hr' x y => by
        rw [← PlaneRigidMotion.toForcingRigid_toPlaneRigid (M r').effMotion, hM_eff_r r']
        exact hcp_map r' hr' x y)
      hcp_θ r hrf hx_loc hy_lo hy_hi
    rwa [← PlaneRigidMotion.toForcingRigid_toPlaneRigid (M r).effMotion, hM_eff_r r] at h1
  have hspine_center : ∀ (r : Forcing.PieceId W) (hrf : r ≠ .frame) {a' : Plane} {x_loc y_loc : ℝ},
      (x_loc = 3001 ∨ x_loc = -3001) → 4049 ≤ y_loc → y_loc ≤ W.height - 4049 →
      a' = (m r).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩) →
      c2p ⟨0, a' 1⟩ ∈ (placed r).polyInt := by
    intro r hrf a' x_loc y_loc hx_loc hy_lo hy_hi ha_eq
    have h1 := spine_center_mem_polyInt_iso W hW cs hcs
      (M := M) (fun r' hr' x y => by
        rw [← PlaneRigidMotion.toForcingRigid_toPlaneRigid (M r').effMotion, hM_eff_r r']
        exact hcp_map r' hr' x y)
      hcp_θ hcp_shift r hrf (a := a') hx_loc hy_lo hy_hi (by
        have heq := congrArg (fun R : Forcing.RigidMotion => R.toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) (hM_eff_r r)
        rw [PlaneRigidMotion.toForcingRigid_toPlaneRigid] at heq
        rw [ha_eq, ← heq])
    rwa [hM_poly r] at h1
  have hnot_spine : ∀ (r s : Forcing.PieceId W) (hrs : r ≠ s)
      (ir : ZMod ((placed r).m + 3)) (is_ : ZMod ((placed s).m + 3))
      (ha_r : a ∈ segment ℝ ((placed r).poly.vertex ir) ((placed r).poly.vertex (ir + 1)))
      (ha_s : a ∈ segment ℝ ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1)))
      (hpar_fun : ∀ {m₁ m₂ : ℕ} {d₁ d₂ : Fin 6} {δ₁ δ₂ : ℝ},
        m₁ ≤ 2 * W.pieceCount → m₂ ≤ 2 * W.pieceCount →
        |δ₁| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 →
        |δ₂| ≤ 4 * Forcing.WCh / W.height + 4 * W.eps ^ 4 →
        EdgeParallel ((placed r).poly.vertex ir) ((placed r).poly.vertex (ir + 1)) (Forcing.tagAngle W m₁ + baseDir d₁ + δ₁) →
        EdgeParallel ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1)) (Forcing.tagAngle W m₂ + baseDir d₂ + δ₂) →
        m₁ = m₂)
      (hds : (∃ d : Fin 6, EdgeParallel ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1))
          (Forcing.tagAngle W (pieceTagIdx W s) + baseDir d + (cp s).θ)) ∨
        (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
          s.hasOutputPort lbl ∧
          EdgeParallel ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1))
            (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) +
              (Complex.arg (outPortRotQ W s lbl).toComplex + (cp s).θ)) ∧ True) ∨
        (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
          s.hasInputPort lbl ∧
          EdgeParallel ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1))
            (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) + (cp s).θ) ∧ True) ∨
        (s ≠ .frame ∧
          EdgeParallel ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1)) (Forcing.tagAngle W 0 + baseDir 3 + (cp s).θ) ∧
          ∀ z ∈ segment ℝ ((placed s).poly.vertex is_) ((placed s).poly.vertex (is_ + 1)),
            ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
              4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧ z = (m s).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩))),
      ¬ (r ≠ .frame ∧
        EdgeParallel ((placed r).poly.vertex ir) ((placed r).poly.vertex (ir + 1)) (Forcing.tagAngle W 0 + baseDir 3 + (cp r).θ) ∧
        ∀ z ∈ segment ℝ ((placed r).poly.vertex ir) ((placed r).poly.vertex (ir + 1)),
          ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
            4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧ z = (m r).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) := by
    rintro r s hrs ir is_ ha_r ha_s hpar_fun hds ⟨hrf, hpar_r, hsp_r⟩
    obtain ⟨xr, yr, hxr, hyr1, hyr2, har_eq⟩ := hsp_r a ha_r
    rcases hds with ⟨ds, hds_ep⟩ | ⟨ls, us, _, hpars, _⟩ | ⟨ls, us, _, hpars, _⟩ | ⟨hsf, _, hsp_s⟩
    · by_cases hsf : s = .frame
      · subst hsf
        have ha_void : a ∈ frameOpenVoid W := by rw [har_eq]; exact hspine_mem_void r hrf hxr hyr1 hyr2
        have ha_out : a ∈ Schoenflies.outside (framePoly W hW).poly.carrier := frameOpenVoid_subset_outside W hW ha_void
        have ha_car : a ∈ (framePoly W hW).poly.carrier := by
          have h1 : a ∈ (placed .frame).poly.carrier := Set.mem_iUnion.mpr ⟨is_, ha_s⟩
          rwa [hplaced_frame] at h1
        have hcc := (framePoly W hW).poly.isSeparating_carrier.connectedComponentIn_eq_outside ha_out
        have hmem_cc : a ∈ connectedComponentIn (framePoly W hW).poly.carrierᶜ a := by rw [hcc]; exact ha_out
        exact (connectedComponentIn_subset _ _ hmem_cc) ha_car
      · have hm := hpar_fun (Nat.zero_le _) (pieceTagIdx_le W s) (hθ_le r) (hθ_le s) hpar_r hds_ep
        have h0f : pieceTagIdx W .frame = 0 := rfl
        rw [← h0f] at hm
        exact hsf (pieceTagIdx_injective W hm).symm
    · rw [hbase_ite] at hpars
      have hms : portTagIdx W ls ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W ls).2; omega
      have hm := hpar_fun (Nat.zero_le _) hms (hθ_le r) (hout_δ_le s ls) hpar_r hpars
      have hpos := (portTagIdx_bounds W ls).1; omega
    · rw [hbase_ite] at hpars
      have hms : portTagIdx W ls ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W ls).2; omega
      have hm := hpar_fun (Nat.zero_le _) hms (hθ_le r) (hθ_le s) hpar_r hpars
      have hpos := (portTagIdx_bounds W ls).1; omega
    · obtain ⟨xs, ys, hxs, hys1, hys2, has_eq⟩ := hsp_s a ha_s
      exact Set.disjoint_left.mp (hdisj r s hrs)
        (hspine_center r hrf hxr hyr1 hyr2 har_eq)
        (hspine_center s hsf hxs hys1 hys2 has_eq)
  have hds_q : (∃ d : Fin 6, EdgeParallel ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1))
        (Forcing.tagAngle W (pieceTagIdx W q) + baseDir d + (cp q).θ)) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        q.hasOutputPort lbl ∧
        EdgeParallel ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1))
          (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) +
            (Complex.arg (outPortRotQ W q lbl).toComplex + (cp q).θ)) ∧ True) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        q.hasInputPort lbl ∧
        EdgeParallel ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1))
          (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) + (cp q).θ) ∧ True) ∨
      (q ≠ .frame ∧
        EdgeParallel ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1)) (Forcing.tagAngle W 0 + baseDir 3 + (cp q).θ) ∧
        ∀ z ∈ segment ℝ ((placed q).poly.vertex j) ((placed q).poly.vertex (j + 1)),
          ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
            4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧ z = (m q).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) := by
    rcases hdesc_q with h | ⟨lbl, u, hhas, hpar, _⟩ | ⟨lbl, u, hhas, hpar, _⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨lbl, u, hhas, hpar, trivial⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨lbl, u, hhas, hpar, trivial⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  have hds_p : (∃ d : Fin 6, EdgeParallel ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1))
        (Forcing.tagAngle W (pieceTagIdx W p) + baseDir d + (cp p).θ)) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        p.hasOutputPort lbl ∧
        EdgeParallel ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1))
          (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) +
            (Complex.arg (outPortRotQ W p lbl).toComplex + (cp p).θ)) ∧ True) ∨
      (∃ (lbl : Forcing.PortLabel W) (isUpper : Bool),
        p.hasInputPort lbl ∧
        EdgeParallel ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1))
          (Forcing.tagAngle W (portTagIdx W lbl) + (if isUpper then baseDir 5 else baseDir 1) + (cp p).θ) ∧ True) ∨
      (p ≠ .frame ∧
        EdgeParallel ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1)) (Forcing.tagAngle W 0 + baseDir 3 + (cp p).θ) ∧
        ∀ z ∈ segment ℝ ((placed p).poly.vertex i) ((placed p).poly.vertex (i + 1)),
          ∃ x_loc y_loc : ℝ, (x_loc = 3001 ∨ x_loc = -3001) ∧
            4049 ≤ y_loc ∧ y_loc ≤ W.height - 4049 ∧ z = (m p).toPlaneRigid.apply (c2p ⟨x_loc, y_loc⟩)) := by
    rcases hdesc_p with h | ⟨lbl, u, hhas, hpar, _⟩ | ⟨lbl, u, hhas, hpar, _⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨lbl, u, hhas, hpar, trivial⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨lbl, u, hhas, hpar, trivial⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  have hnot_spine_p := hnot_spine p q hpq i j ha_p ha_q (fun hm1 hm2 hd1 hd2 ep1 ep2 => (hsep hm1 hm2 hd1 hd2 ep1 ep2).1) hds_q
  have hnot_spine_q := hnot_spine q p hpq.symm j i ha_q ha_p (fun hm1 hm2 hd1 hd2 ep1 ep2 => (hsep hm2 hm1 hd2 hd1 ep2 ep1).1.symm) hds_p
  rcases hdesc_p with ⟨dp, hdp⟩ | ⟨lp, up, hhasp, hparp, gp, hpp, hcapsp, hup_p, hlo_p⟩ | ⟨lp, up, hhasp, hparp, gp, hpp, hcapsp, hup_p, hlo_p⟩ | hsp_p
  · rcases hdesc_q with ⟨dq, hdq⟩ | ⟨lq, uq, _, hparq, _⟩ | ⟨lq, uq, _, hparq, _⟩ | hsp_q
    · have ⟨hm, _, _⟩ := hsep (pieceTagIdx_le W p) (pieceTagIdx_le W q) (hθ_le p) (hθ_le q) hdp hdq
      exact absurd (pieceTagIdx_injective W hm) hpq
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, _, _⟩ := hsep (pieceTagIdx_le W p) hmq (hθ_le p) (hout_δ_le q lq) hdp hparq
      exact absurd hm (pieceTagIdx_ne_portTagIdx W p lq)
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, _, _⟩ := hsep (pieceTagIdx_le W p) hmq (hθ_le p) (hθ_le q) hdp hparq
      exact absurd hm (pieceTagIdx_ne_portTagIdx W p lq)
    · exact absurd hsp_q hnot_spine_q
  · rw [hbase_ite] at hparp
    have hmp : portTagIdx W lp ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lp).2; omega
    rcases hdesc_q with ⟨dq, hdq⟩ | ⟨lq, uq, hhasq, hparq, gq, hpq_a, hcapsq, hup_q, hlo_q⟩ | ⟨lq, uq, hhasq, hparq, gq, hpq_a, hcapsq, hup_q, hlo_q⟩ | hsp_q
    · have ⟨hm, _, _⟩ := hsep hmp (pieceTagIdx_le W q) (hout_δ_le p lp) (hθ_le q) hparp hdq
      exact absurd hm.symm (pieceTagIdx_ne_portTagIdx W q lp)
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, hd, hδ⟩ := hsep hmp hmq (hout_δ_le p lp) (hout_δ_le q lq) hparp hparq
      have hl_eq : lp = lq := portTagIdx_injective W hm
      subst hl_eq
      have hu_eq : up = uq := by cases up <;> cases uq <;> simp at hd ⊢
      subst hu_eq
      have hsign_p : ((cp p).cls = .upright → a 0 < 0) ∧ ((cp p).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_p rfl
          exact hport_band_sign p VPort.protoOutLower _ _ _ hpp (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
        · obtain ⟨h1, h2⟩ := hup_p rfl
          exact hport_band_sign p VPort.protoOutUpper _ _ _ hpp (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
      have hsign_q : ((cp q).cls = .upright → a 0 < 0) ∧ ((cp q).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_q rfl
          exact hport_band_sign q VPort.protoOutLower _ _ _ hpq_a (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
        · obtain ⟨h1, h2⟩ := hup_q rfl
          exact hport_band_sign q VPort.protoOutUpper _ _ _ hpq_a (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
      have hcls : (cp p).cls = (cp q).cls := by
        cases h1 : (cp p).cls <;> cases h2 : (cp q).cls
        · rfl
        · linarith [hsign_p.1 h1, hsign_q.2 h2]
        · linarith [hsign_p.2 h1, hsign_q.1 h2]
        · rfl
      have hfr := hglobal_frame hcls
        (hmul_ne _ _ (outPortRotQ_props W hW p lp).1 (htag_ne _))
        (hmul_ne _ _ (outPortRotQ_props W hW q lp).1 (htag_ne _))
        (by rw [hout_arg p lp]; ring) (by rw [hout_arg q lp]; ring) hδ
      exfalso
      cases up
      · obtain ⟨h1p, h2p⟩ := hlo_p rfl; obtain ⟨h1q, h2q⟩ := hlo_q rfl
        exact same_polarity_cap_disjoint_absurd VPort.protoOutLower hpp hpq_a (hdisj p q hpq)
          hcapsp.2 hcapsq.2 hfr (x := a) (by rw [h1p, h2p] at ha_p; exact ha_p) (by rw [h1q, h2q] at ha_q; exact ha_q)
      · obtain ⟨h1p, h2p⟩ := hup_p rfl; obtain ⟨h1q, h2q⟩ := hup_q rfl
        exact same_polarity_cap_disjoint_absurd VPort.protoOutUpper hpp hpq_a (hdisj p q hpq)
          hcapsp.1 hcapsq.1 hfr (x := a) (by rw [h1p, h2p] at ha_p; exact ha_p) (by rw [h1q, h2q] at ha_q; exact ha_q)
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, hd, hδ⟩ := hsep hmp hmq (hout_δ_le p lp) (hθ_le q) hparp hparq
      have hl_eq : lp = lq := portTagIdx_injective W hm
      subst hl_eq
      have hu_eq : up = uq := by cases up <;> cases uq <;> simp at hd ⊢
      subst hu_eq
      have hsign_p : ((cp p).cls = .upright → a 0 < 0) ∧ ((cp p).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_p rfl
          exact hport_band_sign p VPort.protoOutLower _ _ _ hpp (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
        · obtain ⟨h1, h2⟩ := hup_p rfl
          exact hport_band_sign p VPort.protoOutUpper _ _ _ hpp (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
      have hsign_q : ((cp q).cls = .upright → a 0 < 0) ∧ ((cp q).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_q rfl
          exact hport_band_sign q VPort.protoInLower _ _ _ hpq_a (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasq)
            (fun h => hin_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
        · obtain ⟨h1, h2⟩ := hup_q rfl
          exact hport_band_sign q VPort.protoInUpper _ _ _ hpq_a (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasq)
            (fun h => hin_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
      have hcls : (cp p).cls = (cp q).cls := by
        cases h1 : (cp p).cls <;> cases h2 : (cp q).cls
        · rfl
        · linarith [hsign_p.1 h1, hsign_q.2 h2]
        · linarith [hsign_p.2 h1, hsign_q.1 h2]
        · rfl
      have htag_le : portTagIdx W lp ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lp).2; omega
      have hfr := hglobal_frame hcls
        (hmul_ne _ _ (outPortRotQ_props W hW p lp).1 (htag_ne _))
        (htag_ne _)
        (by rw [hout_arg p lp]; ring) (by rw [arg_tagRotQ W htag_le]) hδ
      have hcontact :
          (a ∈ segment ℝ ((m p).toPlaneRigid.apply (c2p (outPortApexQ W p lp + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W p lp * tagRotQ W (portTagIdx W lp)) gp (2 : Fin 7)).toComplex))
                         ((m p).toPlaneRigid.apply (c2p (outPortApexQ W p lp + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W p lp * tagRotQ W (portTagIdx W lp)) gp (3 : Fin 7)).toComplex)) ∧
           a ∈ segment ℝ ((m q).toPlaneRigid.apply (c2p (inPortApexQ W q lp + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lp)) gq (6 : Fin 7)).toComplex))
                         ((m q).toPlaneRigid.apply (c2p (inPortApexQ W q lp + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lp)) gq (0 : Fin 7)).toComplex))) ∨
          (a ∈ segment ℝ ((m p).toPlaneRigid.apply (c2p (outPortApexQ W p lp + VPort.tunedVert VPort.protoOutLower (outPortRotQ W p lp * tagRotQ W (portTagIdx W lp)) gp (4 : Fin 7)).toComplex))
                         ((m p).toPlaneRigid.apply (c2p (outPortApexQ W p lp + VPort.tunedVert VPort.protoOutLower (outPortRotQ W p lp * tagRotQ W (portTagIdx W lp)) gp (5 : Fin 7)).toComplex)) ∧
           a ∈ segment ℝ ((m q).toPlaneRigid.apply (c2p (inPortApexQ W q lp + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lp)) gq (0 : Fin 7)).toComplex))
                         ((m q).toPlaneRigid.apply (c2p (inPortApexQ W q lp + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lp)) gq (1 : Fin 7)).toComplex))) := by
        cases up
        · right; obtain ⟨h1p, h2p⟩ := hlo_p rfl; obtain ⟨h1q, h2q⟩ := hlo_q rfl
          exact ⟨by rwa [← h1p, ← h2p], by rwa [← h1q, ← h2q]⟩
        · left; obtain ⟨h1p, h2p⟩ := hup_p rfl; obtain ⟨h1q, h2q⟩ := hup_q rfl
          exact ⟨by rwa [← h1p, ← h2p], by rwa [← h1q, ← h2q]⟩
      have hsc := vport_sliding_cone_of_caps hpp hpq_a (hdisj p q hpq) hcapsp hcapsq hfr hcontact
      dsimp only at hsc
      have hr_eq : (m q).r = (m p).r * VPort.unitFrame (outPortRotQ W p lp) := by
        rw [unitFrame_mul _ _ (outPortRotQ_props W hW p lp).1 (htag_ne _), ← mul_assoc] at hfr
        have hne : VPort.unitFrame (tagRotQ W (portTagIdx W lp)) ≠ 0 := by
          intro h0; have := VPort.norm_unitFrame (htag_ne (portTagIdx W lp)); rw [h0, norm_zero] at this; norm_num at this
        exact (mul_right_cancel₀ hne hfr).symm
      set F := (m p).r * VPort.unitFrame (outPortRotQ W p lp * tagRotQ W (portTagIdx W lp))
      have hF_norm : ‖F‖ = 1 := by
        dsimp [F]; rw [norm_mul, (m p).norm_r, VPort.norm_unitFrame (hmul_ne _ _ (outPortRotQ_props W hW p lp).1 (htag_ne _)), one_mul]
      refine ⟨hcls, Or.inl ⟨lp, starRingEnd ℂ F * (((m q).t + (m q).r * (inPortApexQ W q lp).toComplex) -
          ((m p).t + (m p).r * (outPortApexQ W p lp).toComplex)), hhasp, hhasq, hr_eq, hsc.1, hsc.2, ?_⟩⟩
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hF_norm]; norm_num
    · exact absurd hsp_q hnot_spine_q
  · rw [hbase_ite] at hparp
    have hmp : portTagIdx W lp ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lp).2; omega
    rcases hdesc_q with ⟨dq, hdq⟩ | ⟨lq, uq, hhasq, hparq, gq, hpq_a, hcapsq, hup_q, hlo_q⟩ | ⟨lq, uq, hhasq, hparq, gq, hpq_a, hcapsq, hup_q, hlo_q⟩ | hsp_q
    · have ⟨hm, _, _⟩ := hsep hmp (pieceTagIdx_le W q) (hθ_le p) (hθ_le q) hparp hdq
      exact absurd hm.symm (pieceTagIdx_ne_portTagIdx W q lp)
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, hd, hδ⟩ := hsep hmp hmq (hθ_le p) (hout_δ_le q lq) hparp hparq
      have hl_eq : lp = lq := portTagIdx_injective W hm
      subst hl_eq
      have hu_eq : up = uq := by cases up <;> cases uq <;> simp at hd ⊢
      subst hu_eq
      have hsign_p : ((cp p).cls = .upright → a 0 < 0) ∧ ((cp p).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_p rfl
          exact hport_band_sign p VPort.protoInLower _ _ _ hpp (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasp)
            (fun h => hin_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
        · obtain ⟨h1, h2⟩ := hup_p rfl
          exact hport_band_sign p VPort.protoInUpper _ _ _ hpp (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasp)
            (fun h => hin_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
      have hsign_q : ((cp q).cls = .upright → a 0 < 0) ∧ ((cp q).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_q rfl
          exact hport_band_sign q VPort.protoOutLower _ _ _ hpq_a (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
        · obtain ⟨h1, h2⟩ := hup_q rfl
          exact hport_band_sign q VPort.protoOutUpper _ _ _ hpq_a (fun h => by subst h; rfl)
            (fun h => hout_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
      have hcls : (cp p).cls = (cp q).cls := by
        cases h1 : (cp p).cls <;> cases h2 : (cp q).cls
        · rfl
        · linarith [hsign_p.1 h1, hsign_q.2 h2]
        · linarith [hsign_p.2 h1, hsign_q.1 h2]
        · rfl
      have htag_le : portTagIdx W lp ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lp).2; omega
      have hfr := hglobal_frame hcls.symm
        (hmul_ne _ _ (outPortRotQ_props W hW q lp).1 (htag_ne _))
        (htag_ne _)
        (by rw [hout_arg q lp]; ring) (by rw [arg_tagRotQ W htag_le]) hδ.symm
      have hcontact :
          (a ∈ segment ℝ ((m q).toPlaneRigid.apply (c2p (outPortApexQ W q lp + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W q lp * tagRotQ W (portTagIdx W lp)) gq (2 : Fin 7)).toComplex))
                         ((m q).toPlaneRigid.apply (c2p (outPortApexQ W q lp + VPort.tunedVert VPort.protoOutUpper (outPortRotQ W q lp * tagRotQ W (portTagIdx W lp)) gq (3 : Fin 7)).toComplex)) ∧
           a ∈ segment ℝ ((m p).toPlaneRigid.apply (c2p (inPortApexQ W p lp + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lp)) gp (6 : Fin 7)).toComplex))
                         ((m p).toPlaneRigid.apply (c2p (inPortApexQ W p lp + VPort.tunedVert VPort.protoInUpper (tagRotQ W (portTagIdx W lp)) gp (0 : Fin 7)).toComplex))) ∨
          (a ∈ segment ℝ ((m q).toPlaneRigid.apply (c2p (outPortApexQ W q lp + VPort.tunedVert VPort.protoOutLower (outPortRotQ W q lp * tagRotQ W (portTagIdx W lp)) gq (4 : Fin 7)).toComplex))
                         ((m q).toPlaneRigid.apply (c2p (outPortApexQ W q lp + VPort.tunedVert VPort.protoOutLower (outPortRotQ W q lp * tagRotQ W (portTagIdx W lp)) gq (5 : Fin 7)).toComplex)) ∧
           a ∈ segment ℝ ((m p).toPlaneRigid.apply (c2p (inPortApexQ W p lp + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lp)) gp (0 : Fin 7)).toComplex))
                         ((m p).toPlaneRigid.apply (c2p (inPortApexQ W p lp + VPort.tunedVert VPort.protoInLower (tagRotQ W (portTagIdx W lp)) gp (1 : Fin 7)).toComplex))) := by
        cases up
        · right; obtain ⟨h1p, h2p⟩ := hlo_p rfl; obtain ⟨h1q, h2q⟩ := hlo_q rfl
          exact ⟨by rwa [← h1q, ← h2q], by rwa [← h1p, ← h2p]⟩
        · left; obtain ⟨h1p, h2p⟩ := hup_p rfl; obtain ⟨h1q, h2q⟩ := hup_q rfl
          exact ⟨by rwa [← h1q, ← h2q], by rwa [← h1p, ← h2p]⟩
      have hsc := vport_sliding_cone_of_caps hpq_a hpp (hdisj q p hpq.symm) hcapsq hcapsp hfr hcontact
      dsimp only at hsc
      have hr_eq : (m p).r = (m q).r * VPort.unitFrame (outPortRotQ W q lp) := by
        rw [unitFrame_mul _ _ (outPortRotQ_props W hW q lp).1 (htag_ne _), ← mul_assoc] at hfr
        have hne : VPort.unitFrame (tagRotQ W (portTagIdx W lp)) ≠ 0 := by
          intro h0; have := VPort.norm_unitFrame (htag_ne (portTagIdx W lp)); rw [h0, norm_zero] at this; norm_num at this
        exact (mul_right_cancel₀ hne hfr).symm
      set F := (m q).r * VPort.unitFrame (outPortRotQ W q lp * tagRotQ W (portTagIdx W lp))
      have hF_norm : ‖F‖ = 1 := by
        dsimp [F]; rw [norm_mul, (m q).norm_r, VPort.norm_unitFrame (hmul_ne _ _ (outPortRotQ_props W hW q lp).1 (htag_ne _)), one_mul]
      refine ⟨hcls, Or.inr ⟨lp, starRingEnd ℂ F * (((m p).t + (m p).r * (inPortApexQ W p lp).toComplex) -
          ((m q).t + (m q).r * (outPortApexQ W q lp).toComplex)), hhasq, hhasp, hr_eq, hsc.1, hsc.2, ?_⟩⟩
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hF_norm]; norm_num
    · rw [hbase_ite] at hparq
      have hmq : portTagIdx W lq ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lq).2; omega
      have ⟨hm, hd, hδ⟩ := hsep hmp hmq (hθ_le p) (hθ_le q) hparp hparq
      have hl_eq : lp = lq := portTagIdx_injective W hm
      subst hl_eq
      have hu_eq : up = uq := by cases up <;> cases uq <;> simp at hd ⊢
      subst hu_eq
      have hsign_p : ((cp p).cls = .upright → a 0 < 0) ∧ ((cp p).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_p rfl
          exact hport_band_sign p VPort.protoInLower _ _ _ hpp (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasp)
            (fun h => hin_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
        · obtain ⟨h1, h2⟩ := hup_p rfl
          exact hport_band_sign p VPort.protoInUpper _ _ _ hpp (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasp)
            (fun h => hin_apex_bounds p lp h hhasp) (by rw [h1, h2] at ha_p; exact ha_p)
      have hsign_q : ((cp q).cls = .upright → a 0 < 0) ∧ ((cp q).cls = .halfTurned → 0 < a 0) := by
        cases up
        · obtain ⟨h1, h2⟩ := hlo_q rfl
          exact hport_band_sign q VPort.protoInLower _ _ _ hpq_a (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasq)
            (fun h => hin_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
        · obtain ⟨h1, h2⟩ := hup_q rfl
          exact hport_band_sign q VPort.protoInUpper _ _ _ hpq_a (fun h => by subst h; simp [Forcing.PieceId.hasInputPort] at hhasq)
            (fun h => hin_apex_bounds q lp h hhasq) (by rw [h1, h2] at ha_q; exact ha_q)
      have hcls : (cp p).cls = (cp q).cls := by
        cases h1 : (cp p).cls <;> cases h2 : (cp q).cls
        · rfl
        · linarith [hsign_p.1 h1, hsign_q.2 h2]
        · linarith [hsign_p.2 h1, hsign_q.1 h2]
        · rfl
      have htag_le : portTagIdx W lp ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W lp).2; omega
      have hfr := hglobal_frame hcls (htag_ne _) (htag_ne _)
        (by rw [arg_tagRotQ W htag_le]) (by rw [arg_tagRotQ W htag_le]) hδ
      exfalso
      cases up
      · obtain ⟨h1p, h2p⟩ := hlo_p rfl; obtain ⟨h1q, h2q⟩ := hlo_q rfl
        exact same_polarity_cap_disjoint_absurd VPort.protoInLower hpp hpq_a (hdisj p q hpq)
          hcapsp.2 hcapsq.2 hfr (x := a) (by rw [h1p, h2p] at ha_p; exact ha_p) (by rw [h1q, h2q] at ha_q; exact ha_q)
      · obtain ⟨h1p, h2p⟩ := hup_p rfl; obtain ⟨h1q, h2q⟩ := hup_q rfl
        exact same_polarity_cap_disjoint_absurd VPort.protoInUpper hpp hpq_a (hdisj p q hpq)
          hcapsp.1 hcapsq.1 hfr (x := a) (by rw [h1p, h2p] at ha_p; exact ha_p) (by rw [h1q, h2q] at ha_q; exact ha_q)
    · exact absurd hsp_q hnot_spine_q
  · exact absurd hsp_p hnot_spine_p

private lemma isVPortJoint_height_step_family (W : PairedReturnWord) (hW : PairedDataSetting W)
    {m : Forcing.PieceId W → Forcing.RigidMotion}
    (hm_frame : m .frame = ⟨0, 1, by simp⟩)
    {cp : Forcing.PieceId W → Forcing.CoreNormalizedPlacement}
    (hcp_frame : cp .frame = ⟨.upright, 0, -W.height, 0⟩)
    (hcp_map : ∀ p, p ≠ .frame → ∀ x y : ℝ,
      ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 = ((cp p).mapLocal W.height x y).1 ∧
      ((m p).toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 = ((cp p).mapLocal W.height x y).2)
    (hcp_r : ∀ p, (m p).r =
      if (cp p).cls = .upright then Complex.exp (↑(cp p).θ * Complex.I) else -Complex.exp (↑(cp p).θ * Complex.I))
    (hcp_θ : ∀ p, |(cp p).θ| < 422 / W.height)
    {u v : Forcing.PieceId W}
    (hup_u : (cp u).cls = .upright) (hup_v : (cp v).cls = .upright)
    (hjoint : IsVPortJoint W m u v) :
    |(cp v).Y - ((cp u).Y + W.height)| < 50 := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hH_pos : 0 < W.height := by linarith only [hH_big]
  rcases hjoint with ⟨lbl, δ, hhas_u, hhas_v, _, _, hδ_norm, hapex_eq⟩
  have hvf : v ≠ .frame := by intro h; subst h; simp [Forcing.PieceId.hasInputPort] at hhas_v
  have htag_ne := tagRotQ_unit_ne_zero W (portTagIdx W lbl)
  have hF_ne : outPortRotQ W u lbl * tagRotQ W (portTagIdx W lbl) ≠ 0 := by
    intro h0
    have hc := congrArg GaussianRat.toComplex h0
    rw [GaussianRat.toComplex_mul, GaussianRat.toComplex_zero] at hc
    exact (mul_eq_zero.mp hc).elim (VPort.toComplex_ne_zero_of_ne_zero (outPortRotQ_props W hW u lbl).1)
      (VPort.toComplex_ne_zero_of_ne_zero htag_ne)
  have hF_norm : ‖(m u).r * VPort.unitFrame (outPortRotQ W u lbl * tagRotQ W (portTagIdx W lbl))‖ = 1 := by
    rw [norm_mul, (m u).norm_r, VPort.norm_unitFrame hF_ne, one_mul]
  have hdiff_im : |((m v).t + (m v).r * (inPortApexQ W v lbl).toComplex).im -
      ((m u).t + (m u).r * (outPortApexQ W u lbl).toComplex).im| ≤ 44 := by
    have h1 := congrArg Complex.im hapex_eq
    simp only [Complex.sub_im] at h1
    rw [h1]
    calc _ ≤ ‖((m u).r * VPort.unitFrame (outPortRotQ W u lbl * tagRotQ W (portTagIdx W lbl))) * δ‖ := Complex.abs_im_le_norm _
      _ = ‖δ‖ := by rw [norm_mul, hF_norm, one_mul]
      _ ≤ 44 := hδ_norm
  have ht_im_eq : ∀ p, p ≠ .frame → (cp p).cls = .upright → (m p).t.im = (cp p).Y := fun p hpf hup => by
    have h := (hcp_map p hpf 0 0).2
    simp only [Forcing.CoreNormalizedPlacement.mapLocal, hup, Forcing.CoreNormalizedPlacement.mapCore,
      zero_mul, add_zero] at h
    have h0 : ((m p).toPlaneRigid.apply (c2p ⟨0, 0⟩)) 1 = (m p).t.im := by
      simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, c2p]
    linarith
  have hsin_lt : ∀ p, |Real.sin (cp p).θ| < 422 / W.height := fun p =>
    lt_of_le_of_lt Real.abs_sin_le_abs (hcp_θ p)
  have h1cos_lt : ∀ p, 0 ≤ 1 - Real.cos (cp p).θ ∧ 1 - Real.cos (cp p).θ < (422 / W.height) ^ 2 := fun p => by
    have hc := Forcing.one_sub_cos_le_half_sq (cp p).θ
    have hsq : (cp p).θ ^ 2 < (422 / W.height) ^ 2 := by
      rw [← sq_abs (cp p).θ]; exact pow_lt_pow_left₀ (hcp_θ p) (abs_nonneg _) (by norm_num)
    exact ⟨by linarith [Real.cos_le_one (cp p).θ], by linarith [sq_nonneg (cp p).θ]⟩
  have hv_im : |((m v).t + (m v).r * (inPortApexQ W v lbl).toComplex).im - (cp v).Y| < 1 := by
    have htv := ht_im_eq v hvf hup_v
    have hrv : (m v).r = Complex.exp (↑(cp v).θ * Complex.I) := by rw [hcp_r v, if_pos hup_v]
    have hre_in : |((inPortApexQ W v lbl).re : ℝ)| ≤ 2201 := by
      cases v with
      | frame => exact absurd rfl hvf
      | turn => simp [inPortApexQ]; norm_num
      | terminal => simp [inPortApexQ]; norm_num
      | card i a =>
        cases lbl with
        | A _ => simp [inPortApexQ]; norm_num
        | B _ =>
          have hs : (sShiftQ (i.1 + 1) : ℝ) = 200 ∨ (sShiftQ (i.1 + 1) : ℝ) = -200 := by
            unfold sShiftQ; split_ifs <;> [left; right] <;> norm_num
          simp only [inPortApexQ, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
          rcases hs with hs | hs <;> rw [hs] <;> norm_num
    have him_in : ((inPortApexQ W v lbl).im : ℝ) = 0 := by
      cases v with
      | frame => exact absurd rfl hvf
      | turn => simp [inPortApexQ]
      | terminal => simp [inPortApexQ]
      | card i a => cases lbl <;> simp [inPortApexQ]
    have hrew : ((m v).t + (m v).r * (inPortApexQ W v lbl).toComplex).im - (cp v).Y =
        Real.sin (cp v).θ * ((inPortApexQ W v lbl).re : ℝ) := by
      rw [Complex.add_im, Complex.mul_im, htv, hrv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp only [GaussianRat.toComplex, him_in]; ring
    rw [hrew, abs_mul]
    have hs := hsin_lt v
    have h422 : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
    nlinarith only [hs, h422, hre_in, abs_nonneg (Real.sin (cp v).θ), abs_nonneg ((inPortApexQ W v lbl).re : ℝ)]
  have hu_im : |((m u).t + (m u).r * (outPortApexQ W u lbl).toComplex).im - ((cp u).Y + W.height)| < 2 := by
    by_cases huf : u = .frame
    · subst huf
      rw [hm_frame, hcp_frame]; simp only [outPortApexQ, rootApexQ, GaussianRat.toComplex]
      norm_num
    · have htu := ht_im_eq u huf hup_u
      have hru : (m u).r = Complex.exp (↑(cp u).θ * Complex.I) := by rw [hcp_r u, if_pos hup_u]
      have hd_norm : ∀ i a, ‖(W.fwd i a).d.toComplex‖ < 1 / 10 ^ 6 := fun i a => by
        have hsum := hW.offset_sum
        have hle : max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ ≤
            ∑ k : Fin W.n, max ‖(W.fwd k false).d.toComplex‖ ‖(W.fwd k true).d.toComplex‖ :=
          Finset.single_le_sum (f := fun k : Fin W.n => max ‖(W.fwd k false).d.toComplex‖ ‖(W.fwd k true).d.toComplex‖)
            (fun k _ => le_trans (norm_nonneg _) (le_max_left _ _)) (Finset.mem_univ i)
        have ha_le : ‖(W.fwd i a).d.toComplex‖ ≤ max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ := by
          cases a <;> [exact le_max_left _ _; exact le_max_right _ _]
        linarith [Forcing.eps_lt_inv_1e7 W, show (10 ^ 7 : ℝ)⁻¹ < 1 / 10 ^ 6 by norm_num]
      have hap_b : |((outPortApexQ W u lbl).re : ℝ)| ≤ 2201 ∧ |((outPortApexQ W u lbl).im : ℝ) - W.height| ≤ 1 / 10 ^ 6 := by
        cases u with
        | frame => exact absurd rfl huf
        | terminal => simp [Forcing.PieceId.hasOutputPort] at hhas_u
        | turn => simp only [outPortApexQ, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast, hH_eq, sub_self, abs_zero]; norm_num
        | card i a =>
          cases lbl with
          | A _ =>
            have hre : |((W.fwd i a).d.re : ℝ)| ≤ 1 / 10 ^ 6 :=
              le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm (W.fwd i a).d.toComplex) (hd_norm i a))
            have him : |((W.fwd i a).d.im : ℝ)| ≤ 1 / 10 ^ 6 :=
              le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm (W.fwd i a).d.toComplex) (hd_norm i a))
            have hre' := abs_le.mp hre
            simp only [outPortApexQ, GaussianRat.add_re, GaussianRat.add_im, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat,
              Rat.cast_natCast, hH_eq]
            exact ⟨by rw [abs_le]; constructor <;> linarith, by simpa using him⟩
          | B _ =>
            have hs : (sShiftQ (i.1 + 1) : ℝ) = 200 ∨ (sShiftQ (i.1 + 1) : ℝ) = -200 := by
              unfold sShiftQ; split_ifs <;> [left; right] <;> norm_num
            simp only [outPortApexQ, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast, hH_eq, sub_self, abs_zero]
            rcases hs with hs | hs <;> rw [hs] <;> norm_num
      have hrew : ((m u).t + (m u).r * (outPortApexQ W u lbl).toComplex).im - ((cp u).Y + W.height) =
          Real.sin (cp u).θ * ((outPortApexQ W u lbl).re : ℝ) +
          Real.cos (cp u).θ * (((outPortApexQ W u lbl).im : ℝ) - W.height) -
          W.height * (1 - Real.cos (cp u).θ) := by
        rw [Complex.add_im, Complex.mul_im, htu, hru, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        simp only [GaussianRat.toComplex]; ring
      rw [hrew]
      have h1 : |Real.sin (cp u).θ * ((outPortApexQ W u lbl).re : ℝ)| < 1 / 2 := by
        rw [abs_mul]
        have hs := hsin_lt u
        have h422 : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
        nlinarith only [hs, h422, hap_b.1, abs_nonneg (Real.sin (cp u).θ), abs_nonneg ((outPortApexQ W u lbl).re : ℝ)]
      have h2 : |Real.cos (cp u).θ * (((outPortApexQ W u lbl).im : ℝ) - W.height)| ≤ 1 / 10 ^ 6 := by
        rw [abs_mul]
        calc _ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul (Real.abs_cos_le_one _) hap_b.2 (abs_nonneg _) (by norm_num)
          _ = 1 / 10 ^ 6 := one_mul _
      have h3 : |W.height * (1 - Real.cos (cp u).θ)| < 1 / 2 := by
        have ⟨hc0, hc1⟩ := h1cos_lt u
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hH_pos) hc0)]
        have hcalc : W.height * (422 / W.height) ^ 2 = 422 ^ 2 / W.height := by field_simp [ne_of_gt hH_pos]
        have hlt1 : W.height * (1 - Real.cos (cp u).θ) < 422 ^ 2 / W.height := by
          rw [← hcalc]; exact mul_lt_mul_of_pos_left hc1 hH_pos
        have hlt2 : 422 ^ 2 / W.height < 1 / 2 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
        linarith
      have htri := abs_sub (Real.sin (cp u).θ * ((outPortApexQ W u lbl).re : ℝ) +
          Real.cos (cp u).θ * (((outPortApexQ W u lbl).im : ℝ) - W.height)) (W.height * (1 - Real.cos (cp u).θ))
      have htri2 := abs_add_le (Real.sin (cp u).θ * ((outPortApexQ W u lbl).re : ℝ))
          (Real.cos (cp u).θ * (((outPortApexQ W u lbl).im : ℝ) - W.height))
      linarith
  have h1 := abs_lt.mp hv_im; have h2 := abs_lt.mp hu_im; have h3 := abs_le.mp hdiff_im
  rw [abs_lt]; constructor <;> linarith

/-- **Theorem 2 (Reflection soundness for `pairedWordToConnEta`)**:
If `pairedWordToConnEta W hW` is accepted by `CONNRefl`, then `W` accepts at height `W.height`. -/
theorem pairedWordToConnEta_refl_sound (W : PairedReturnWord) (hW : PairedDataSetting W)
    (hacc : CONNRefl.Accepted (pairedWordToConnEta W hW)) :
    W.Accepted W.height := by
  have hH_eq : (heightNat W : ℝ) = W.height := heightNat_cast W
  have hH_big : 4 * 10 ^ 15 ≤ W.height := by
    have h1 := heightNat_eq_8000_mul_halfSlabCount W
    have h2 : 25 * 10 ^ 10 * 2 ≤ halfSlabCount W := by unfold halfSlabCount; have := W.hn; omega
    have h3 : 4 * 10 ^ 15 ≤ heightNat W := by omega
    rw [← hH_eq]; exact_mod_cast h3
  have hH_pos : 0 < W.height := by linarith only [hH_big]
  let cs := cardSpecOfPieceEta W
  let hcs := cardSpecOfPieceEta_cardFamilySpec W hW
  have hpieces : ∀ idx : Fin (2 * W.n + 3),
      ((pairedWordToConnEta W hW).pieces (Fin.cast rfl idx)).toSimplePolygon =
        piecePoly W hW cs hcs (pieceOfFin W idx) := fun idx =>
    pairedWordToConnEta_piece_toSimplePolygon W hW idx
  obtain ⟨m, cp, hm_frame, hdisj, hconn, hinside, hcp_frame, hcp_map, hcp_r, hcp_θ, hcp_shift, hcp_Y_up⟩ :=
    elim_reflections_family W hW cs hcs (pairedWordToConnEta W hW) rfl hpieces hacc
  have hm_frame_id : (m .frame).toPlaneRigid = PlaneRigidMotion.id := by
    have hr : (m .frame).r = 1 := congrArg Forcing.RigidMotion.r hm_frame
    have ht : (m .frame).t = 0 := congrArg Forcing.RigidMotion.t hm_frame
    unfold Forcing.RigidMotion.toPlaneRigid PlaneRigidMotion.id
    congr 1 <;> (ext k; fin_cases k <;> simp [c2p, hr, ht])
  let E : Forcing.PieceId W → Forcing.PieceId W → Prop := IsVPortJoint W m
  have hE_conn : ∀ p : Forcing.PieceId W, Relation.ReflTransGen (fun a b => E a b ∨ E b a) .frame p := by
    intro p
    induction hconn p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      have hcl := classify_contact_vport_family W hW cs hcs m hm_frame_id hdisj hinside cp
        hcp_frame hcp_map hcp_r hcp_θ hcp_shift hstep.1 hstep.2
      exact Relation.ReflTransGen.tail ih hcl.2
  have hall_up : ∀ p : Forcing.PieceId W, (cp p).cls = .upright := by
    intro p
    induction hconn p with
    | refl => rw [hcp_frame]
    | tail _ hstep ih =>
      have hcl := classify_contact_vport_family W hW cs hcs m hm_frame_id hdisj hinside cp
        hcp_frame hcp_map hcp_r hcp_θ hcp_shift hstep.1 hstep.2
      rw [← hcl.1, ih]
  have hY_step : ∀ u v, E u v → |(cp v).Y - ((cp u).Y + W.height)| < 50 := fun u v huv =>
    isVPortJoint_height_step_family W hW hm_frame hcp_frame hcp_map hcp_r hcp_θ (hall_up u) (hall_up v) huv
  have hheight_step : ∀ u v, E u v → (cp u).Y < (cp v).Y := fun u v huv => by
    have h := abs_lt.mp (hY_step u v huv); linarith only [h.1, hH_big]
  have hno_out_branch : ∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    by_contra hne
    have hv1f : v₁ ≠ .frame := by
      rcases h1 with ⟨_, _, _, hv, _⟩; intro h; subst h; simp [Forcing.PieceId.hasInputPort] at hv
    have hv2f : v₂ ≠ .frame := by
      rcases h2 with ⟨_, _, _, hv, _⟩; intro h; subst h; simp [Forcing.PieceId.hasInputPort] at hv
    have hs1 := abs_lt.mp (hY_step u v₁ h1)
    have hs2 := abs_lt.mp (hY_step u v₂ h2)
    have hY_diff : |(cp v₁).Y - (cp v₂).Y| < 166 := by rw [abs_lt]; constructor <;> linarith
    exact no_branching_of_core_family W hW cs hcs hv1f hv2f (hdisj v₁ v₂ hne) (hinside v₁ hv1f) (hinside v₂ hv2f)
      (hall_up v₁) (hall_up v₂) (hcp_map v₁ hv1f) (hcp_map v₂ hv2f) (hcp_θ v₁) (hcp_θ v₂) hY_diff
  have hno_in_branch : ∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    by_contra hne
    have hs1 := abs_lt.mp (hY_step u₁ v h1)
    have hs2 := abs_lt.mp (hY_step u₂ v h2)
    have hY_diff : |(cp u₁).Y - (cp u₂).Y| < 166 := by rw [abs_lt]; constructor <;> linarith
    by_cases hu1f : u₁ = .frame
    · subst hu1f
      have hu2f : u₂ ≠ .frame := Ne.symm hne
      have hY1 : (cp .frame).Y = -W.height := by rw [hcp_frame]
      have hY2 := hcp_Y_up u₂ hu2f (hall_up u₂)
      have hlt := abs_lt.mp hY_diff
      linarith only [hY1, hY2, hlt.1, hH_big]
    · by_cases hu2f : u₂ = .frame
      · subst hu2f
        have hY2 : (cp .frame).Y = -W.height := by rw [hcp_frame]
        have hY1 := hcp_Y_up u₁ hu1f (hall_up u₁)
        have hlt := abs_lt.mp hY_diff
        linarith only [hY1, hY2, hlt.2, hH_big]
      · exact no_branching_of_core_family W hW cs hcs hu1f hu2f (hdisj u₁ u₂ hne) (hinside u₁ hu1f) (hinside u₂ hu2f)
          (hall_up u₁) (hall_up u₂) (hcp_map u₁ hu1f) (hcp_map u₂ hu2f) (hcp_θ u₁) (hcp_θ u₂) hY_diff
  have hframe_indeg : ∀ u, ¬ E u .frame := by
    intro u ⟨_, _, _, hv, _⟩; simp [Forcing.PieceId.hasInputPort] at hv
  have hterm_outdeg : ∀ v, ¬ E .terminal v := by
    intro v ⟨_, _, hu, _, _⟩; simp [Forcing.PieceId.hasOutputPort] at hu
  obtain ⟨_, chain, hch_start, hch_end, hch_edge⟩ :=
    Forcing.lemma_6_1_one_chain W E (fun p => (cp p).cls) (fun p => (cp p).Y)
      (by rw [hcp_frame]) hE_conn (fun u v _ => by rw [hall_up u, hall_up v])
      hheight_step hno_out_branch hno_in_branch hframe_indeg hterm_outdeg
  let lbl : Fin (2 * W.n + 2) → Forcing.PortLabel W := fun k =>
    Classical.choose (hch_edge k.1 (by omega))
  let δ : Fin (2 * W.n + 2) → ℂ := fun k =>
    Classical.choose (Classical.choose_spec (hch_edge k.1 (by omega)))
  have hjoint_spec : ∀ k : Fin (2 * W.n + 2),
      let u := chain ⟨k.1, by omega⟩
      let v := chain ⟨k.1 + 1, by omega⟩
      u.hasOutputPort (lbl k) ∧
      v.hasInputPort (lbl k) ∧
      (m v).r = (m u).r * VPort.unitFrame (outPortRotQ W u (lbl k)) ∧
      |(δ k).im| ≤ (δ k).re ∧
      ‖δ k‖ ≤ 44 ∧
      ((m v).t + (m v).r * (inPortApexQ W v (lbl k)).toComplex) -
        ((m u).t + (m u).r * (outPortApexQ W u (lbl k)).toComplex) =
        ((m u).r * VPort.unitFrame (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k)))) * δ k :=
    fun k => Classical.choose_spec (Classical.choose_spec (hch_edge k.1 (by omega)))
  obtain ⟨hturn_pos, b, hb_fwd, hb_ret, hlbl_A, hlbl_B⟩ :=
    Forcing.lemma_6_2_cut_count W chain hch_start hch_end lbl
      (fun k => (hjoint_spec k).1) (fun k => (hjoint_spec k).2.1)
  have hfwd_r : ∀ (k : ℕ) (hk : k ≤ W.n),
      (m (chain ⟨k + 1, by omega⟩)).r = (W.fwdState W.height b k hk).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := (hjoint_spec ⟨0, by omega⟩).2.2.1
      rw [hch_start, hm_frame] at h0
      have h1 : VPort.unitFrame (1 : GaussianRat) = 1 := by
        unfold VPort.unitFrame; have : (1 : GaussianRat).toComplex = 1 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
        rw [this]; simp
      simp only [outPortRotQ, h1, mul_one] at h0
      rw [h0]; simp [PairedReturnWord.fwdState, execMotions]
    | succ j ih =>
      intro hj
      have hstep := (hjoint_spec ⟨j + 1, by omega⟩).2.2.1
      have hch_j : chain ⟨j + 1, by omega⟩ = .card ⟨j, by omega⟩ (b ⟨j, by omega⟩) := hb_fwd ⟨j, by omega⟩
      have hlbl_j : lbl ⟨j + 1, by omega⟩ = .A ⟨j + 1, by omega⟩ := hlbl_A ⟨j + 1, by omega⟩
      rw [hstep, ih (by omega), hch_j, hlbl_j]
      simp only [outPortRotQ, VPort.unitFrame]
      unfold PairedReturnWord.fwdState execMotions
      have htake : (List.finRange W.n).take (j + 1) = (List.finRange W.n).take j ++ [⟨j, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.map_append, List.foldl_append]
      simp [RatMotion.act]
  have hfull_r : ∀ (k : ℕ) (hk : k ≤ W.n),
      (m (chain ⟨W.n + 2 + k, by omega⟩)).r =
        (execMotions W.height (((List.finRange W.n).map (fun i => W.fwd i (b i)) ++ [W.turnMotion]) ++
          ((List.finRange W.n).reverse.take k).map (fun i => W.retMotion i (!(b i)))) (0, 1)).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hstep := (hjoint_spec ⟨W.n + 1, by omega⟩).2.2.1
      rw [hstep, hfwd_r W.n le_rfl, hturn_pos]
      simp only [outPortRotQ, VPort.unitFrame, List.take_zero, List.map_nil, List.append_nil]
      unfold PairedReturnWord.fwdState execMotions
      rw [List.take_of_length_le (by simp), List.foldl_append]
      simp [RatMotion.act]
    | succ j ih =>
      intro hj
      have hstep := (hjoint_spec ⟨W.n + 2 + j, by omega⟩).2.2.1
      have hidx_eq : (⟨W.n + 2 + j, by omega⟩ : Fin (2 * W.n + 3)) = ⟨2 * W.n + 1 - (W.n - 1 - j), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hch_j : chain ⟨W.n + 2 + j, by omega⟩ = .card ⟨W.n - 1 - j, by omega⟩ (!(b ⟨W.n - 1 - j, by omega⟩)) := by
        rw [hidx_eq]; exact hb_ret ⟨W.n - 1 - j, by omega⟩
      have hlbl_idx : (⟨W.n + 2 + j, by omega⟩ : Fin (2 * W.n + 2)) = ⟨2 * W.n + 1 - (W.n - 1 - j), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hlbl_j : lbl ⟨W.n + 2 + j, by omega⟩ = .B ⟨W.n - 1 - j, by omega⟩ := by
        rw [hlbl_idx]; exact hlbl_B ⟨W.n - 1 - j, by omega⟩
      have hnext_eq : (⟨W.n + 2 + j + 1, by omega⟩ : Fin (2 * W.n + 3)) = ⟨W.n + 2 + (j + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hnext_eq, hstep, ih (by omega), hch_j, hlbl_j]
      simp only [outPortRotQ, VPort.unitFrame]
      have hrev_get : (List.finRange W.n).reverse[j]'(by simp; omega) = ⟨W.n - 1 - j, by omega⟩ := by
        rw [List.getElem_reverse]; simp [List.getElem_finRange]
      have htake : (List.finRange W.n).reverse.take (j + 1) =
          (List.finRange W.n).reverse.take j ++ [⟨W.n - 1 - j, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [hrev_get]
      rw [htake, List.map_append, ← List.append_assoc]
      unfold execMotions
      rw [List.foldl_append]
      simp [RatMotion.act]
  have hterm_r_eq : (m .terminal).r = (W.terminalState W.height b).2 := by
    have h := hfull_r W.n le_rfl
    have hidx : (⟨W.n + 2 + W.n, by omega⟩ : Fin (2 * W.n + 3)) = ⟨2 * W.n + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hch_end, List.take_of_length_le (by simp)] at h
    simpa [PairedReturnWord.terminalState, PairedReturnWord.fullSeq] using h
  have hterm_nf : (Forcing.PieceId.terminal : Forcing.PieceId W) ≠ .frame := by intro h; cases h
  have hterm_S := hcs.valid .terminal hterm_nf
  have hterm_poly : piecePoly W hW cs hcs .terminal = cardPolySimple (cs .terminal) hterm_S := by
    unfold piecePoly; rw [dif_neg hterm_nf]
  have hterm_tip_box : ∀ x y : ℝ,
      c2p ⟨x, y⟩ ∈ (cardPolySimple (cs .terminal) hterm_S).polyRegion →
      |x| ≤ 3212 → 3000 ≤ y → y ≤ 4000 →
      -3210 ≤ (cp .terminal).X + x * Real.cos (cp .terminal).θ - y * Real.sin (cp .terminal).θ ∧
      (cp .terminal).X + x * Real.cos (cp .terminal).θ - y * Real.sin (cp .terminal).θ ≤ 3210 := by
    intro x y hmem hx hy0 hy1
    have hq_in : (m .terminal).toPlaneRigid.apply (c2p ⟨x, y⟩) ∈ frameClosedChamber W ∪ frameClosedSlit := by
      apply hinside .terminal hterm_nf
      rw [hterm_poly, PlaneRigidMotion.polyRegion_mapSimplePolygon]
      exact ⟨c2p ⟨x, y⟩, hmem, rfl⟩
    have hm_xy := hcp_map .terminal hterm_nf x y
    simp only [Forcing.CoreNormalizedPlacement.mapLocal, hall_up .terminal, Forcing.CoreNormalizedPlacement.mapCore] at hm_xy
    have hY_gt := hcp_Y_up .terminal hterm_nf (hall_up .terminal)
    have hθ_lt := hcp_θ .terminal
    have hθ_small : |(cp .terminal).θ| < 1 / 10 ^ 12 := by
      have : 422 / W.height < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
      linarith only [hθ_lt, this]
    have hsin_b := abs_lt.mp (lt_of_le_of_lt Real.abs_sin_le_abs hθ_small)
    have hcos_gt : 9 / 10 < Real.cos (cp .terminal).θ := by
      have hsq : (cp .terminal).θ ^ 2 < 1 / 10 ^ 20 := by
        rw [← sq_abs (cp .terminal).θ]; exact lt_trans (pow_lt_pow_left₀ hθ_small (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [Forcing.one_sub_cos_le_half_sq (cp .terminal).θ, hsq]
    have hx' := abs_le.mp hx
    have hy_pos : 0 < ((m .terminal).toPlaneRigid.apply (c2p ⟨x, y⟩)) 1 := by
      rw [hm_xy.2]; nlinarith only [hY_gt, hx'.1, hx'.2, hsin_b.1, hsin_b.2, hcos_gt, hy0]
    have hch := mem_chamber_of_above_slit W hq_in hy_pos
    change -3210 ≤ ((m .terminal).toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 ∧
      ((m .terminal).toPlaneRigid.apply (c2p ⟨x, y⟩)) 0 ≤ 3210 ∧ _ at hch
    rw [hm_xy.1] at hch
    exact ⟨hch.1, hch.2.1⟩
  have hrx_b := termRightProbeX_bounds W
  have hrx_lo : (320899 / 100 : ℝ) ≤ (termRightProbeX W : ℝ) := by
    have hq : ((320899 / 100 : ℚ) : ℝ) ≤ (termRightProbeX W : ℝ) := by exact_mod_cast hrx_b.1
    push_cast at hq; exact hq
  have hrx_hi : (termRightProbeX W : ℝ) ≤ 3210 := by exact_mod_cast hrx_b.2.2
  have hrx_abs : |(termRightProbeX W : ℝ)| ≤ 3212 := by
    rw [abs_le]; constructor <;> linarith
  have hBR := hterm_tip_box (termRightProbeX W : ℝ) 3000
    (by convert cardPoly_rightProbe_tip_mem hterm_S (j := 0) (by simp [cardSpecOfPieceEta, cardSpecOfPiece]) using 1
        apply congrArg c2p; apply Complex.ext <;> simp [cardSpecOfPieceEta, cardSpecOfPiece, GaussianRat.toComplex])
    hrx_abs (by norm_num) (by norm_num)
  have hTR := hterm_tip_box (termRightProbeX W : ℝ) 4000
    (by convert cardPoly_rightProbe_tip_mem hterm_S (j := 1) (by simp [cardSpecOfPieceEta, cardSpecOfPiece]) using 1
        apply congrArg c2p; apply Complex.ext <;> simp [cardSpecOfPieceEta, cardSpecOfPiece, GaussianRat.toComplex])
    hrx_abs (by norm_num) (by norm_num)
  have hTL := hterm_tip_box (-3211) 4000
    (by convert cardPoly_leftProbe_tip_mem hterm_S (j := 0) (by simp [cardSpecOfPieceEta, cardSpecOfPiece]) using 1
        congr 1; apply Complex.ext <;> simp [cardSpecOfPieceEta, cardSpecOfPiece, GaussianRat.toComplex])
    (by norm_num) (by norm_num) (by norm_num)
  have hBL := hterm_tip_box (-3211) 3000
    (by convert cardPoly_leftProbe_tip_mem hterm_S (j := 1) (by simp [cardSpecOfPieceEta, cardSpecOfPiece]) using 1
        congr 1; apply Complex.ext <;> simp [cardSpecOfPieceEta, cardSpecOfPiece, GaussianRat.toComplex])
    (by norm_num) (by norm_num) (by norm_num)
  have hterm_exp : Complex.exp (↑(cp .terminal).θ * Complex.I) = (W.terminalState W.height b).2 := by
    rw [← hterm_r_eq, hcp_r .terminal, if_pos (hall_up .terminal)]
  obtain ⟨_, hterm_r⟩ := lemma_terminal_upright_eta W b (cp .terminal).θ (cp .terminal).X
    (hcp_θ .terminal) hterm_exp hBR.1 hBR.2 hTR.1 hTR.2 hBL.1 hBL.2 hTL.1 hTL.2
  let step : ℕ → ℂ := fun j =>
    if hj : j < W.n then
      (W.fwdState W.height b j (Nat.le_of_lt hj)).2 * (Complex.I * W.height + (W.fwd ⟨j, hj⟩ (b ⟨j, hj⟩)).d.toComplex)
    else 0
  let e : ℕ → ℂ := fun ℓ =>
    if hℓ : ℓ ≤ W.n then
      let k : Fin (2 * W.n + 2) := ⟨ℓ, by omega⟩
      let u := chain ⟨ℓ, by omega⟩
      ((m u).r * VPort.unitFrame (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k)))) * δ k
    else 0
  let z : ℕ → ℂ := fun j =>
    if hj : j ≤ W.n then
      (m (chain ⟨j + 1, by omega⟩)).t + ((m (chain ⟨j + 1, by omega⟩)).r - 1) * (-2000 : ℂ)
    else
      (m (chain ⟨W.n + 1, by omega⟩)).t + ((m (chain ⟨W.n + 1, by omega⟩)).r - 1) * (-2000 : ℂ)
  let z_ideal : ℕ → ℂ := fun j =>
    if hj : j ≤ W.n then (W.fwdState W.height b j hj).1 else (W.fwdState W.height b W.n le_rfl).1
  have hz0 : z 0 = e 0 := by
    dsimp only [z, e]; rw [dif_pos (Nat.zero_le _), dif_pos (Nat.zero_le _)]
    have h0 := (hjoint_spec ⟨0, by omega⟩).2.2.2.2.2
    have hr1 : (m (chain ⟨1, by omega⟩)).r = 1 := by
      rw [hfwd_r 0 (Nat.zero_le _)]; simp [PairedReturnWord.fwdState, execMotions]
    have hch1 : chain ⟨1, by omega⟩ = .card ⟨0, by have := W.hn; omega⟩ (b ⟨0, by have := W.hn; omega⟩) :=
      hb_fwd ⟨0, by have := W.hn; omega⟩
    have hlbl0 : lbl ⟨0, by omega⟩ = .A ⟨0, by omega⟩ := hlbl_A ⟨0, by omega⟩
    rw [hch_start, hm_frame, hch1, hlbl0] at h0
    simp only [outPortApexQ, rootApexQ, inPortApexQ] at h0
    rw [hr1, sub_self, zero_mul, add_zero, hch_start, hm_frame, hch1, hlbl0]
    rw [hch1] at hr1
    rw [hr1] at h0
    linear_combination h0
  have hi0 : z_ideal 0 = 0 := by
    dsimp only [z_ideal]; rw [dif_pos (Nat.zero_le _)]; simp [PairedReturnWord.fwdState, execMotions]
  have hz_step : ∀ j, z (j + 1) = z j + step j + e (j + 1) := by
    intro j
    by_cases hj : j < W.n
    · dsimp only [z, step, e]
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos hj, dif_pos (by omega)]
      have hsp := (hjoint_spec ⟨j + 1, by omega⟩).2.2.2.2.2
      have hch_j : chain ⟨j + 1, by omega⟩ = .card ⟨j, hj⟩ (b ⟨j, hj⟩) := hb_fwd ⟨j, hj⟩
      have hlbl_j : lbl ⟨j + 1, by omega⟩ = .A ⟨j + 1, by omega⟩ := hlbl_A ⟨j + 1, by omega⟩
      have hin_ap : (inPortApexQ W (chain ⟨j + 1 + 1, by omega⟩) (lbl ⟨j + 1, by omega⟩)).toComplex = (-2000 : ℂ) := by
        rw [hlbl_j]
        by_cases hj1 : j + 1 < W.n
        · have hch_j1 : chain ⟨j + 1 + 1, by omega⟩ = .card ⟨j + 1, hj1⟩ (b ⟨j + 1, hj1⟩) := hb_fwd ⟨j + 1, hj1⟩
          rw [hch_j1]; apply Complex.ext <;> simp [inPortApexQ, GaussianRat.toComplex]
        · have hidx : (⟨j + 1 + 1, by omega⟩ : Fin (2 * W.n + 3)) = ⟨W.n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hturn_pos]; apply Complex.ext <;> simp [inPortApexQ, GaussianRat.toComplex]
      have hout_ap : (outPortApexQ W (chain ⟨j + 1, by omega⟩) (lbl ⟨j + 1, by omega⟩)).toComplex =
          (-2000 : ℂ) + (Complex.I * W.height + (W.fwd ⟨j, hj⟩ (b ⟨j, hj⟩)).d.toComplex) := by
        rw [hch_j, hlbl_j, outPortApexQ, GaussianRat.toComplex_add]
        apply Complex.ext <;> simp [GaussianRat.toComplex, hH_eq]
      rw [hin_ap, hout_ap] at hsp
      have hr_j := hfwd_r j (Nat.le_of_lt hj)
      linear_combination hsp + (Complex.I * W.height + (W.fwd ⟨j, hj⟩ (b ⟨j, hj⟩)).d.toComplex) * hr_j
    · dsimp only [z, step, e]
      by_cases hjeq : j = W.n
      · subst hjeq; rw [dif_neg (by omega), dif_pos le_rfl, dif_neg (by omega), dif_neg (by omega), add_zero, add_zero]
      · rw [dif_neg (by omega), dif_neg (by omega), dif_neg hj, dif_neg (by omega), add_zero, add_zero]
  have hi_step : ∀ j, z_ideal (j + 1) = z_ideal j + step j := by
    intro j
    by_cases hj : j < W.n
    · dsimp only [z_ideal, step]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos hj]
      unfold PairedReturnWord.fwdState execMotions
      have htake : (List.finRange W.n).take (j + 1) = (List.finRange W.n).take j ++ [⟨j, hj⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.map_append, List.foldl_append]; simp [RatMotion.act]
    · dsimp only [z_ideal, step]; rw [dif_neg (by omega), dif_neg hj, add_zero]
      by_cases hjeq : j = W.n
      · subst hjeq; rw [dif_pos le_rfl]
      · rw [dif_neg (by omega)]
  have hideal_fwd : ∀ k (hk : k ≤ W.n), z_ideal k = (W.fwdState W.height b k hk).1 := fun k hk => by
    dsimp only [z_ideal]; rw [dif_pos hk]
  have he_cone : ∀ ℓ, ∃ (φ : ℝ) (d : ℂ), |φ| < 1 / 16 ∧ |d.im| ≤ d.re ∧
      e ℓ = Complex.exp (↑φ * Complex.I) * d := by
    intro ℓ
    by_cases hℓ : ℓ ≤ W.n
    · dsimp only [e]; rw [dif_pos hℓ]
      let k : Fin (2 * W.n + 2) := ⟨ℓ, by omega⟩
      let u := chain ⟨ℓ, by omega⟩
      have htag_ne := tagRotQ_unit_ne_zero W (portTagIdx W (lbl k))
      have hrot := outPortRotQ_props W hW u (lbl k)
      have hle : portTagIdx W (lbl k) ≤ 2 * W.pieceCount := by have := (portTagIdx_bounds W (lbl k)).2; omega
      have ha_ne : outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k)) ≠ 0 := by
        intro h0; have hc := congrArg GaussianRat.toComplex h0
        rw [GaussianRat.toComplex_mul, GaussianRat.toComplex_zero] at hc
        exact (mul_eq_zero.mp hc).elim (VPort.toComplex_ne_zero_of_ne_zero hrot.1) (VPort.toComplex_ne_zero_of_ne_zero htag_ne)
      have heps4 : 4 * W.eps ^ 4 ≤ 1 / 4 := by
        have h0 := Forcing.eps_pos W; have h1 : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
        have h2 : W.eps ^ 2 < 1 / 100 := by nlinarith
        nlinarith
      have harg_a : Complex.arg (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k))).toComplex =
          Complex.arg (outPortRotQ W u (lbl k)).toComplex + Forcing.tagAngle W (portTagIdx W (lbl k)) := by
        rw [GaussianRat.toComplex_mul, arg_mul_nonzero_small
          (VPort.toComplex_ne_zero_of_ne_zero hrot.1) (VPort.toComplex_ne_zero_of_ne_zero htag_ne)
          (le_trans hrot.2 heps4)
          (by rw [arg_tagRotQ W hle]; have hb := (Forcing.eq12_tag_gaps W).1 _ hle; rw [abs_of_nonneg hb.1]; linarith),
          arg_tagRotQ W hle]
      let φ : ℝ := (cp u).θ + Complex.arg (outPortRotQ W u (lbl k)).toComplex + Forcing.tagAngle W (portTagIdx W (lbl k))
      refine ⟨φ, δ k, ?_, (hjoint_spec k).2.2.2.1, ?_⟩
      · have h1 := hcp_θ u
        have h1' : 422 / W.height < 1 / 100 := by rw [div_lt_iff₀ hH_pos]; linarith only [hH_big]
        have h2 : 4 * W.eps ^ 4 < 1 / 100 := by
          have h0 := Forcing.eps_pos W; have hl : W.eps < 1 / 10 := lt_trans (Forcing.eps_lt_inv_1e7 W) (by norm_num)
          have hsq : W.eps ^ 2 < 1 / 100 := by nlinarith
          nlinarith
        have h3 := (Forcing.eq12_tag_gaps W).1 _ hle
        have htri := abs_add_le ((cp u).θ + Complex.arg (outPortRotQ W u (lbl k)).toComplex) (Forcing.tagAngle W (portTagIdx W (lbl k)))
        have htri2 := abs_add_le (cp u).θ (Complex.arg (outPortRotQ W u (lbl k)).toComplex)
        rw [abs_of_nonneg h3.1] at htri
        linarith [hrot.2]
      · have hru : (m u).r = Complex.exp (↑(cp u).θ * Complex.I) := by rw [hcp_r u, if_pos (hall_up u)]
        have hu_exp : VPort.unitFrame (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k))) =
            Complex.exp (↑(Complex.arg (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k))).toComplex) * Complex.I) := by
          unfold VPort.unitFrame
          have h := Complex.norm_mul_exp_arg_mul_I (outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k))).toComplex
          have hn0 : (‖(outPortRotQ W u (lbl k) * tagRotQ W (portTagIdx W (lbl k))).toComplex‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (VPort.toComplex_ne_zero_of_ne_zero ha_ne))
          rw [div_eq_iff hn0, mul_comm]; exact h.symm
        rw [hru, hu_exp, ← Complex.exp_add, harg_a]
        congr 2; dsimp [φ]; push_cast; ring
    · refine ⟨0, 0, by norm_num, by simp, ?_⟩
      dsimp only [e]; rw [dif_neg hℓ]; simp
  have ⟨hmark_up, hturn_up⟩ := hW.marked_upright b hterm_r
  have hright_probe_le : ∀ (p : Forcing.PieceId W) (hp : p ≠ .frame),
      (m p).r = 1 →
      (cs p).rightProbeX = 3210 →
      (3500 : ℚ) ∈ (cs p).rightProbes →
      (m p).t.re + 3210 ≤ 3210 := by
    intro p hp hr1 hx3210 h3500
    have hS := hcs.valid p hp
    have hpoly : piecePoly W hW cs hcs p = cardPolySimple (cs p) hS := by
      unfold piecePoly; rw [dif_neg hp]
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp h3500
    have htip_mem : c2p ⟨3210, 3500⟩ ∈ (cardPolySimple (cs p) hS).polyRegion := by
      have h1 := cardPoly_rightProbe_tip_mem hS hj
      rw [hx3210, hget] at h1
      convert h1 using 2
      apply Complex.ext <;> simp [GaussianRat.toComplex]
    have hq_in : (m p).toPlaneRigid.apply (c2p ⟨3210, 3500⟩) ∈ frameClosedChamber W ∪ frameClosedSlit := by
      apply hinside p hp
      rw [hpoly, PlaneRigidMotion.polyRegion_mapSimplePolygon]
      exact ⟨c2p ⟨3210, 3500⟩, htip_mem, rfl⟩
    have hq0 : ((m p).toPlaneRigid.apply (c2p ⟨3210, 3500⟩)) 0 = (m p).t.re + 3210 := by
      simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, hr1, c2p]; ring
    have hq1 : ((m p).toPlaneRigid.apply (c2p ⟨3210, 3500⟩)) 1 = (m p).t.im + 3500 := by
      simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, hr1, c2p]; ring
    have hY_eq : (m p).t.im = (cp p).Y := by
      have h := (hcp_map p hp 0 0).2
      simp only [Forcing.CoreNormalizedPlacement.mapLocal, hall_up p, Forcing.CoreNormalizedPlacement.mapCore,
        zero_mul, add_zero] at h
      have h0 : ((m p).toPlaneRigid.apply (c2p ⟨0, 0⟩)) 1 = (m p).t.im := by
        simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply, c2p]
      linarith
    have hY_gt := hcp_Y_up p hp (hall_up p)
    have hch := mem_chamber_of_above_slit W hq_in (by rw [hq1, hY_eq]; linarith)
    change -3210 ≤ ((m p).toPlaneRigid.apply (c2p ⟨3210, 3500⟩)) 0 ∧
      ((m p).toPlaneRigid.apply (c2p ⟨3210, 3500⟩)) 0 ≤ 3210 ∧ _ at hch
    rw [hq0] at hch
    exact hch.2.1
  have hprobe_marked : ∀ i ∈ W.marked, (z i.1).re + 3210 ≤ 3210 := by
    intro i hi
    obtain ⟨hbi, hri⟩ := hmark_up i hi
    have hch_i : chain ⟨i.1 + 1, by omega⟩ = .card i false := by rw [hb_fwd i, hbi]
    have hr_i : (m (.card i false)).r = 1 := by
      rw [← hch_i, hfwd_r i.1 (Nat.le_of_lt i.2)]; exact hri
    have hzi : z i.1 = (m (.card i false)).t := by
      dsimp only [z]; rw [dif_pos (Nat.le_of_lt i.2), hch_i, hr_i, sub_self, zero_mul, add_zero]
    rw [hzi]
    exact hright_probe_le (.card i false) (by intro h; cases h) hr_i
      (by simp [cs, cardSpecOfPieceEta, cardSpecOfPiece])
      (by simp [cs, cardSpecOfPieceEta, cardSpecOfPiece, hi])
  have hprobe_turn : (z W.n).re + 3210 ≤ 3210 := by
    have hr_t : (m .turn).r = 1 := by
      rw [← hturn_pos, hfwd_r W.n le_rfl]; exact hturn_up
    have hzn : z W.n = (m .turn).t := by
      dsimp only [z]; rw [dif_pos le_rfl, hturn_pos, hr_t, sub_self, zero_mul, add_zero]
    rw [hzn]
    exact hright_probe_le .turn (by intro h; cases h) hr_t
      (by simp [cs, cardSpecOfPieceEta, cardSpecOfPiece])
      (by simp [cs, cardSpecOfPieceEta, cardSpecOfPiece])
  exact ⟨b, Forcing.lemma_6_4_soundness W hW b hterm_r step e z z_ideal hz0 hi0 hz_step hi_step
    hideal_fwd he_cone hprobe_marked hprobe_turn⟩

/-- **Theorem 3 (Proper-rotation soundness for `pairedWordToConnEta`)**:
If `pairedWordToConnEta W hW` is accepted by `CONN`, then `W` accepts at height `W.height`. -/
theorem pairedWordToConnEta_sound (W : PairedReturnWord) (hW : PairedDataSetting W)
    (hacc : CONN.Accepted (pairedWordToConnEta W hW)) :
    W.Accepted W.height :=
  pairedWordToConnEta_refl_sound W hW (CONN.to_refl hacc)

end ConnLean
