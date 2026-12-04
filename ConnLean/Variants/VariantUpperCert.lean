import ConnLean.Variants.ElemSegments
import ConnLean.Triangulate
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Algebraic & Combinatorial Upper-Bound Certificate for CONN Variants (`ConnLean.Variants.VariantUpperCert`)

This file establishes the complete finite/algebraic certificate characterization of
`(if allowRefl then (if reqSimple then CONNSimpleRefl.Accepted else CONNRefl.Accepted)
  else (if reqSimple then CONNSimple.Accepted else CONN.Accepted)) inst`
on `N := normalizeConn inst`, ready for direct encoding into a `PLLETRInstance` formula:

1. Reflections across the x-axis on `IntEdge`, `IntTriangle`, `NormalizedPolygon`, and
   `NormalizedConnInstance` (`withRefl`), proving `normalizeConn_refl_accepted_iff`.
2. Global edge indexing (`ownerPiece`, `localEdgeIdx`, `edgePieceIdx`, `edgeAt`, `globalEdgeIdxC`)
   and vertex/edge coverage of placed pieces.
3. Refined cell polytope (`Sign3`, `SignTable`, `refinedRows`, `refinedNumRows`, `refinedRowA`,
   `refinedRowBNum`, `RefinedPolytope`) and decidable combinatorial exposed-cycle verification
   (`samePt`, `onEdgeSigma`, `betweenSigma`, `onPieceElemSigma`, `exposedElemSigma`,
   `validExposedCycle`).
4. LP boundedness, basic feasible vertex extraction, adjugate + Hadamard/Leibniz bounds,
   and the master equivalence `variantAccepted_iff_cert`.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Section 1: Reflections on `NormalizedPolygon` and `NormalizedConnInstance` -/

section Reflections

/-- Reflect an `IntEdge` across the x-axis and reverse orientation so CCW interiors stay on the left. -/
def IntEdge.reflectY (e : IntEdge) : IntEdge where
  a := e.b.conj
  b := e.a.conj
  ne h := e.ne.symm (by
    have hre : e.b.conj.re = e.a.conj.re := congr_arg GaussianInt.re h
    have him : e.b.conj.im = e.a.conj.im := congr_arg GaussianInt.im h
    simp only [GaussianInt.conj_re, GaussianInt.conj_im] at hre him
    exact GaussianInt.ext hre (by omega))

lemma IntEdge.reflectY_vec (e : IntEdge) : e.reflectY.vec = -e.vec.conj := by
  apply GaussianInt.ext
  · simp [IntEdge.reflectY, IntEdge.vec]
  · simp [IntEdge.reflectY, IntEdge.vec]; ring

lemma IntEdge.reflectY_normSq (e : IntEdge) :
    e.reflectY.toIntVec2.normSq = e.toIntVec2.normSq := by
  simp only [IntEdge.toIntVec2, GaussianInt.toIntVec2, IntVec2.normSq]
  rw [e.reflectY_vec]
  simp [GaussianInt.conj, Int.natAbs_neg]

lemma IntEdge.reflectY_len (e : IntEdge) :
    e.reflectY.toIntVec2.len = e.toIntVec2.len := by
  rw [IntVec2.len_eq_sqrt_normSq, IntVec2.len_eq_sqrt_normSq, e.reflectY_normSq]

/-- Reflect an `IntTriangle` across the x-axis, swapping vertices 1 and 2 to preserve `ccross > 0`. -/
def IntTriangle.reflectY (Δ : IntTriangle) : IntTriangle where
  v k := match k with
    | ⟨0, _⟩ => (Δ.v 0).conj
    | ⟨1, _⟩ => (Δ.v 2).conj
    | ⟨2, _⟩ => (Δ.v 1).conj
  posArea := by
    have ha := Δ.posArea
    simp only [ccross, GaussianInt.toComplex_re, GaussianInt.toComplex_im,
      GaussianInt.sub_re, GaussianInt.sub_im, GaussianInt.conj_re, GaussianInt.conj_im] at ha ⊢
    push_cast at ha ⊢
    linarith

lemma gaussianIntToPlane_conj (g : GaussianInt) :
    gaussianIntToPlane g.conj = planeReflectY (gaussianIntToPlane g) := by
  ext i
  fin_cases i <;> simp [gaussianIntToPlane, planeReflectY]

lemma planeToComplex_planeReflectY (x : Plane) :
    planeToComplex (planeReflectY x) = starRingEnd ℂ (planeToComplex x) := by
  apply Complex.ext <;> simp [planeToComplex, planeReflectY]

lemma IntTriangle.reflectY_planeOpenInterior (Δ : IntTriangle) :
    Δ.reflectY.planeOpenInterior = planeReflectY '' Δ.planeOpenInterior := by
  ext y
  rw [← planeReflectY_involutive y]
  set x := planeReflectY y
  simp only [Set.mem_image, planeReflectY_injective.eq_iff, exists_eq_right]
  simp only [IntTriangle.planeOpenInterior, IntTriangle.reflectY, Set.mem_setOf_eq,
    gaussianIntToPlane_conj]
  have h0 : planeReflectY x - planeReflectY (gaussianIntToPlane (Δ.v 0)) =
      planeReflectY (x - gaussianIntToPlane (Δ.v 0)) := (planeReflectY_sub _ _).symm
  have h1 : planeReflectY x - planeReflectY (gaussianIntToPlane (Δ.v 1)) =
      planeReflectY (x - gaussianIntToPlane (Δ.v 1)) := (planeReflectY_sub _ _).symm
  have h2 : planeReflectY x - planeReflectY (gaussianIntToPlane (Δ.v 2)) =
      planeReflectY (x - gaussianIntToPlane (Δ.v 2)) := (planeReflectY_sub _ _).symm
  rw [h0, h1, h2, ← planeReflectY_sub, ← planeReflectY_sub, ← planeReflectY_sub,
    det_planeReflectY, det_planeReflectY, det_planeReflectY]
  have hid1 : -Plane.det (gaussianIntToPlane (Δ.v 2) - gaussianIntToPlane (Δ.v 0))
      (x - gaussianIntToPlane (Δ.v 0)) =
      Plane.det (gaussianIntToPlane (Δ.v 0) - gaussianIntToPlane (Δ.v 2))
        (x - gaussianIntToPlane (Δ.v 2)) := by
    simp only [Plane.det, Plane.sub_apply]; ring
  have hid2 : -Plane.det (gaussianIntToPlane (Δ.v 1) - gaussianIntToPlane (Δ.v 2))
      (x - gaussianIntToPlane (Δ.v 2)) =
      Plane.det (gaussianIntToPlane (Δ.v 2) - gaussianIntToPlane (Δ.v 1))
        (x - gaussianIntToPlane (Δ.v 1)) := by
    simp only [Plane.det, Plane.sub_apply]; ring
  have hid3 : -Plane.det (gaussianIntToPlane (Δ.v 0) - gaussianIntToPlane (Δ.v 1))
      (x - gaussianIntToPlane (Δ.v 1)) =
      Plane.det (gaussianIntToPlane (Δ.v 1) - gaussianIntToPlane (Δ.v 0))
        (x - gaussianIntToPlane (Δ.v 0)) := by
    simp only [Plane.det, Plane.sub_apply]; ring
  rw [hid1, hid2, hid3]
  tauto

lemma IntTriangle.reflectY_openInterior (Δ : IntTriangle) (M : PlaneIsometry) (hM : M.refl = true) :
    Δ.reflectY.openInterior (planeToComplex M.motion.trans) (planeToComplex M.motion.rot) =
      planeToComplex '' (M.apply '' Δ.planeOpenInterior) := by
  have hfn : M.apply = fun x => M.motion.apply (planeReflectY x) := by
    funext x; simp [PlaneIsometry.apply, hM]
  rw [IntTriangle.openInterior_eq_image_planeOpenInterior, Δ.reflectY_planeOpenInterior, hfn]
  simp only [Set.image_image]

/-- Reflect a `NormalizedPolygon` across the x-axis. -/
def NormalizedPolygon.reflectY (P : NormalizedPolygon) : NormalizedPolygon where
  edges := P.edges.map IntEdge.reflectY
  edges_nonempty := by rw [List.length_map]; exact P.edges_nonempty
  triangles := P.triangles.map IntTriangle.reflectY
  triangles_nonempty := by rw [List.length_map]; exact P.triangles_nonempty

@[simp] lemma NormalizedPolygon.reflectY_edges_length (P : NormalizedPolygon) :
    P.reflectY.edges.length = P.edges.length := by
  simp [NormalizedPolygon.reflectY]

@[simp] lemma NormalizedPolygon.reflectY_triangles_length (P : NormalizedPolygon) :
    P.reflectY.triangles.length = P.triangles.length := by
  simp [NormalizedPolygon.reflectY]

/-- Apply a Boolean reflection mask `τ : Fin N.n → Bool` to a `NormalizedConnInstance`. -/
def NormalizedConnInstance.withRefl (N : NormalizedConnInstance) (τ : Fin N.n → Bool) :
    NormalizedConnInstance where
  n := N.n
  hn := N.hn
  pieces i := if τ i then (N.pieces i).reflectY else N.pieces i

@[simp] lemma NormalizedConnInstance.withRefl_n (N : NormalizedConnInstance) (τ : Fin N.n → Bool) :
    (N.withRefl τ).n = N.n := rfl

lemma NormalizedConnInstance.withRefl_pieces_edges_length (N : NormalizedConnInstance)
    (τ : Fin N.n → Bool) (i : Fin N.n) :
    ((N.withRefl τ).pieces i).edges.length = (N.pieces i).edges.length := by
  dsimp only [withRefl]
  split_ifs <;> simp

lemma NormalizedConnInstance.withRefl_pieces_triangles_length (N : NormalizedConnInstance)
    (τ : Fin N.n → Bool) (i : Fin N.n) :
    ((N.withRefl τ).pieces i).triangles.length = (N.pieces i).triangles.length := by
  dsimp only [withRefl]
  split_ifs <;> simp

lemma NormalizedConnInstance.withRefl_numEdges (N : NormalizedConnInstance) (τ : Fin N.n → Bool) :
    (N.withRefl τ).numEdges = N.numEdges := by
  unfold numEdges allEdges
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  simp only [withRefl_n]
  apply List.map_congr_left
  intro i _
  exact N.withRefl_pieces_edges_length τ i

private lemma triPairs_length_formula (n : ℕ) (hn : 1 ≤ n) (pieces : Fin n → NormalizedPolygon) :
    ({ n := n, hn := hn, pieces := pieces } : NormalizedConnInstance).triPairs.length =
      ((List.finRange n).map fun i =>
        ((List.finRange n).map fun j =>
          if i < j then (pieces i).triangles.length * (pieces j).triangles.length else 0).sum).sum := by
  unfold NormalizedConnInstance.triPairs
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · rw [List.length_flatMap]
    simp [List.map_const']
  · simp

lemma NormalizedConnInstance.withRefl_triPairs_length (N : NormalizedConnInstance)
    (τ : Fin N.n → Bool) :
    (N.withRefl τ).triPairs.length = N.triPairs.length := by
  have h1 := triPairs_length_formula N.n N.hn (fun i => if τ i then (N.pieces i).reflectY else N.pieces i)
  have h2 := triPairs_length_formula N.n N.hn N.pieces
  change ({ n := N.n, hn := N.hn, pieces := fun i => if τ i then (N.pieces i).reflectY else N.pieces i } :
      NormalizedConnInstance).triPairs.length =
    ({ n := N.n, hn := N.hn, pieces := N.pieces } : NormalizedConnInstance).triPairs.length
  rw [h1, h2]
  congr 1; apply List.map_congr_left; intro i _
  congr 1; apply List.map_congr_left; intro j _
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have hti : (if τ i = true then (N.pieces i).reflectY else N.pieces i).triangles.length =
        (N.pieces i).triangles.length := by cases τ i <;> simp
    have htj : (if τ j = true then (N.pieces j).reflectY else N.pieces j).triangles.length =
        (N.pieces j).triangles.length := by cases τ j <;> simp
    rw [hti, htj]
  · simp [hij]

private lemma inside_reflectClosedPolygon {m : ℕ} (P : ClosedPolygon m) :
    Schoenflies.inside (PlaneIsometry.reflectClosedPolygon P).carrier =
      planeReflectY '' Schoenflies.inside P.carrier := by
  let reflIso : PlaneIsometry := ⟨true, ⟨Plane.mk 1 0, by simp, 0⟩⟩
  have hrefl_apply : ∀ x, reflIso.apply x = planeReflectY x := fun x => by
    ext i; fin_cases i <;> simp [reflIso, PlaneIsometry.apply, PlaneRigidMotion.apply,
      PlaneRigidMotion.rotApply, planeReflectY]
  have hpoly : reflIso.mapSimplePolygon ⟨m, P⟩ = ⟨m, PlaneIsometry.reflectClosedPolygon P⟩ := by
    have h1 : reflIso.motion = PlaneRigidMotion.id := rfl
    dsimp only [PlaneIsometry.mapSimplePolygon]
    rw [if_pos rfl, h1]
    simp [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
      PlaneRigidMotion.id, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]
    rfl
  have h := reflIso.polyInt_mapSimplePolygon ⟨m, P⟩
  rw [hpoly] at h
  change Schoenflies.inside (PlaneIsometry.reflectClosedPolygon P).carrier =
    reflIso.apply '' Schoenflies.inside P.carrier at h
  rw [h]
  ext y
  simp [hrefl_apply]

private lemma not_isCCW_reflectClosedPolygon {m : ℕ} (P : ClosedPolygon m) (hccw : IsCCW P) :
    ¬ IsCCW (PlaneIsometry.reflectClosedPolygon P) := by
  intro hccw'
  set P' := PlaneIsometry.reflectClosedPolygon P
  have hlen_eq : P'.len 0 = P.len 0 := by
    simp only [ClosedPolygon.len, P', PlaneIsometry.reflectClosedPolygon, ← planeReflectY_sub,
      norm_planeReflectY]
  set c := P.len 0 / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith [ClosedPolygon.len_pos (P := P) (i := (0 : ZMod (m + 3)))]
  have hc1 : c < P.len 0 := by dsimp only [c]; linarith [ClosedPolygon.len_pos (P := P) (i := (0 : ZMod (m + 3)))]
  have hc1' : c < P'.len 0 := hlen_eq ▸ hc1
  obtain ⟨r₁, hr₁, _, _, _, hneg_out⟩ := hccw.local_half_balls_left 0 hc0 hc1
  obtain ⟨r₂, hr₂, _, _, hpos_in', _⟩ := hccw'.local_half_balls_left 0 hc0 hc1'
  have htang_eq : P'.tang 0 = planeReflectY (P.tang 0) := by
    have hlen_pos : 0 < P.len 0 := ClosedPolygon.len_pos
    have h1 : P'.len 0 • P'.tang 0 = P'.len 0 • planeReflectY (P.tang 0) := by
      rw [ClosedPolygon.len_smul_tang]
      change planeReflectY (P.vertex (0 + 1)) - planeReflectY (P.vertex 0) = _
      rw [← planeReflectY_sub, ← ClosedPolygon.len_smul_tang, planeReflectY_smul, hlen_eq]
    exact smul_right_injective Plane (ne_of_gt (hlen_eq ▸ hlen_pos)) h1
  have hpt_eq : P'.pt 0 c = planeReflectY (P.pt 0 c) := by
    rw [ClosedPolygon.pt, ClosedPolygon.pt, ClosedPolygon.off, ClosedPolygon.off,
      zero_smul, add_zero, zero_smul, add_zero, htang_eq, planeReflectY_add, planeReflectY_smul]
    rfl
  set s := min r₁ r₂ / 2
  have hs : 0 < s := by dsimp only [s]; linarith [lt_min hr₁ hr₂]
  set z := P.off 0 c (-s)
  have hz_b1 : z ∈ ball (P.pt 0 c) r₁ := by
    rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos hs]
    dsimp only [s]; linarith [min_le_left r₁ r₂, lt_min hr₁ hr₂]
  have hz_neg : coordAcross (P.vertex 0) (P.tang 0) z < 0 := by
    simp [z, ClosedPolygon.coordAcross_off]; exact hs
  have hz_out : z ∈ Schoenflies.outside P.carrier := hneg_out ⟨hz_b1, hz_neg⟩
  have hzr_b2 : planeReflectY z ∈ ball (P'.pt 0 c) r₂ := by
    rw [mem_ball, hpt_eq, isometry_planeReflectY.dist_eq, ClosedPolygon.dist_off_pt,
      abs_neg, abs_of_pos hs]
    dsimp only [s]; linarith [min_le_right r₁ r₂, lt_min hr₁ hr₂]
  have hzr_pos : 0 < coordAcross (P'.vertex 0) (P'.tang 0) (planeReflectY z) := by
    have hv0 : P'.vertex 0 = planeReflectY (P.vertex 0) := rfl
    rw [coordAcross, hv0, htang_eq, ← planeReflectY_sub, det_planeReflectY]
    change 0 < -coordAcross (P.vertex 0) (P.tang 0) z
    linarith
  have hzr_in : planeReflectY z ∈ Schoenflies.inside P'.carrier := hpos_in' ⟨hzr_b2, hzr_pos⟩
  rw [inside_reflectClosedPolygon] at hzr_in
  obtain ⟨w, hw_in, hw_eq⟩ := hzr_in
  have hzw : w = z := planeReflectY_injective hw_eq
  rw [hzw] at hw_in
  exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hw_in hz_out

private lemma isCCW_reverse_reflectClosedPolygon {m : ℕ} (P : ClosedPolygon m) (hccw : IsCCW P) :
    IsCCW (reversePolygon (PlaneIsometry.reflectClosedPolygon P)) :=
  isCCW_reversePolygon_of_not_isCCW _ (not_isCCW_reflectClosedPolygon P hccw)

private lemma planeCondReflect_triangulation {m : ℕ} (P : ClosedPolygon m)
    (T : List IntTriangle)
    (h_in : ∀ Δ ∈ T, Δ.planeOpenInterior ⊆ Schoenflies.inside P.carrier)
    (h_cl : Schoenflies.inside P.carrier ⊆ closure (⋃ Δ ∈ T, Δ.planeOpenInterior)) :
    (∀ Δ ∈ T.map IntTriangle.reflectY,
      Δ.planeOpenInterior ⊆ Schoenflies.inside (reversePolygon (PlaneIsometry.reflectClosedPolygon P)).carrier) ∧
    (Schoenflies.inside (reversePolygon (PlaneIsometry.reflectClosedPolygon P)).carrier ⊆
      closure (⋃ Δ ∈ T.map IntTriangle.reflectY, Δ.planeOpenInterior)) := by
  have hcar : (reversePolygon (PlaneIsometry.reflectClosedPolygon P)).carrier =
      (PlaneIsometry.reflectClosedPolygon P).carrier := carrier_reversePolygon _
  rw [hcar, inside_reflectClosedPolygon]
  let f : Plane ≃ₜ Plane :=
    { toFun := planeReflectY
      invFun := planeReflectY
      left_inv := planeReflectY_involutive
      right_inv := planeReflectY_involutive
      continuous_toFun := isometry_planeReflectY.continuous
      continuous_invFun := isometry_planeReflectY.continuous }
  constructor
  · intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨Δ₀, hΔ₀, rfl⟩
    rw [IntTriangle.reflectY_planeOpenInterior]
    exact Set.image_mono (h_in Δ₀ hΔ₀)
  · have hunion : (⋃ Δ ∈ T.map IntTriangle.reflectY, Δ.planeOpenInterior) =
        f '' (⋃ Δ ∈ T, Δ.planeOpenInterior) := by
      ext y
      simp only [Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨Δ', ⟨Δ, hΔ, rfl⟩, hy⟩
        rw [IntTriangle.reflectY_planeOpenInterior] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, ⟨Δ, hΔ, hx⟩, rfl⟩
      · rintro ⟨x, ⟨Δ, hΔ, hx⟩, rfl⟩
        refine ⟨Δ.reflectY, ⟨Δ, hΔ, rfl⟩, ?_⟩
        rw [IntTriangle.reflectY_planeOpenInterior]
        exact ⟨x, hx, rfl⟩
    rw [hunion, ← f.image_closure]
    exact Set.image_mono h_cl

/-- Oriented closed polygon for piece `i` of `inst.scale (commonDenom inst)` under reflection flag `b`. -/
noncomputable def orientedReflClosedPoly (inst : ConnInstance) (i : Fin inst.n) (b : Bool) :
    ClosedPolygon (inst.pieces i).m :=
  let Q := orientedScaledClosedPoly (commonDenom_pos inst) (inst.pieces i)
  if b then reversePolygon (PlaneIsometry.reflectClosedPolygon Q) else Q

lemma orientedReflClosedPoly_spec (inst : ConnInstance) (i : Fin inst.n) (b : Bool) :
    let D := commonDenom inst
    let hD := commonDenom_pos inst
    let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    let Q := orientedReflClosedPoly inst i b
    let v0 := orientedScaledVerts D (inst.pieces i)
    let v : ZMod ((inst.pieces i).m + 3) → GaussianInt :=
      if b then fun k => (v0 (-k)).conj else v0
    (∀ k, Q.vertex k = gaussianIntToPlane (v k)) ∧
    Q.carrier = planeCondReflect b '' ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier ∧
    Schoenflies.inside Q.carrier = planeCondReflect b '' ((inst.scale (D : ℚ) hDQ).pieces i).interior ∧
    IsCCW Q ∧
    (∀ Δ ∈ ((normalizeConn inst).withRefl (fun _ => b)).pieces i |>.triangles,
      Δ.planeOpenInterior ⊆ Schoenflies.inside Q.carrier) ∧
    (Schoenflies.inside Q.carrier ⊆
      closure (⋃ Δ ∈ ((normalizeConn inst).withRefl (fun _ => b)).pieces i |>.triangles,
        Δ.planeOpenInterior)) := by
  intro D hD hDQ Q v0 v
  have hQ0 := orientedScaledClosedPoly_spec hD (inst.pieces i) (vert_den_dvd_commonDenom inst i)
  have hT0 := triangulateVerts_spec (inst.pieces i).m
    (orientedScaledClosedPoly hD (inst.pieces i)) v0 hQ0.1
  have hsc_car : (RatSimplePolygon.scale (D : ℚ) (by exact_mod_cast hD) (inst.pieces i)).poly.carrier =
      ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier := rfl
  have hsc_int : (RatSimplePolygon.scale (D : ℚ) (by exact_mod_cast hD) (inst.pieces i)).interior =
      ((inst.scale (D : ℚ) hDQ).pieces i).interior := rfl
  cases b
  · dsimp only [v0, D] at hT0
    have hQ_eq : Q = orientedScaledClosedPoly hD (inst.pieces i) := rfl
    refine ⟨hQ0.1, ?_, ?_, hQ0.2.2.2, ?_, ?_⟩
    · simp only [Q, orientedReflClosedPoly, Bool.false_eq_true, ↓reduceIte, planeCondReflect_false,
        Set.image_id']
      exact hQ0.2.1.trans hsc_car
    · simp only [Q, orientedReflClosedPoly, Bool.false_eq_true, ↓reduceIte, planeCondReflect_false,
        Set.image_id']
      exact hQ0.2.2.1.trans hsc_int
    · rw [hQ_eq]
      simpa [NormalizedConnInstance.withRefl, normalizeConn, normalizePiece] using hT0.2.2.2.1
    · rw [hQ_eq]
      simpa [NormalizedConnInstance.withRefl, normalizeConn, normalizePiece] using hT0.2.2.2.2
  · have hQ_eq : Q = reversePolygon (PlaneIsometry.reflectClosedPolygon
        (orientedScaledClosedPoly hD (inst.pieces i))) := rfl
    have hcar : Q.carrier = planeReflectY '' ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier := by
      rw [hQ_eq, carrier_reversePolygon, PlaneIsometry.carrier_reflectClosedPolygon, hQ0.2.1, hsc_car]
    have hins : Schoenflies.inside Q.carrier =
        planeReflectY '' ((inst.scale (D : ℚ) hDQ).pieces i).interior := by
      rw [hQ_eq, carrier_reversePolygon, inside_reflectClosedPolygon, hQ0.2.2.1, hsc_int]
    have htri := planeCondReflect_triangulation (orientedScaledClosedPoly hD (inst.pieces i))
      (triangulateVerts (inst.pieces i).m v0) hT0.2.2.2.1 hT0.2.2.2.2
    refine ⟨?_, hcar, hins, isCCW_reverse_reflectClosedPolygon _ hQ0.2.2.2, ?_, ?_⟩
    · intro k
      simp only [Q, orientedReflClosedPoly, ↓reduceIte, reversePolygon,
        PlaneIsometry.reflectClosedPolygon, hQ0.1, gaussianIntToPlane_conj, v, v0]
      rfl
    · dsimp only [v0, D] at htri
      simpa [NormalizedConnInstance.withRefl, normalizeConn, normalizePiece,
        NormalizedPolygon.reflectY, hQ_eq] using htri.1
    · dsimp only [v0, D] at htri
      simpa [NormalizedConnInstance.withRefl, normalizeConn, normalizePiece,
        NormalizedPolygon.reflectY, hQ_eq] using htri.2

private lemma mapSimplePolygon_refl_eq (M : PlaneIsometry) (P : SimplePolygon) :
    (M.mapSimplePolygon P).carrier =
      M.motion.apply '' (planeCondReflect M.refl '' P.carrier) ∧
    (M.mapSimplePolygon P).polyInt =
      M.motion.apply '' (planeCondReflect M.refl '' P.polyInt) := by
  rw [PlaneIsometry.carrier_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
  constructor <;> · ext y; simp [PlaneIsometry.apply]

lemma isConnectedAssembly_withRefl_iff (inst : ConnInstance) (τ : Fin inst.n → Bool)
    (M : Fin inst.n → PlaneIsometry) (hM : ∀ i, (M i).refl = τ i) :
    let D := commonDenom inst
    let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
    let Nτ := (normalizeConn inst).withRefl τ
    let pl : Placement inst.n := rigidMotionsToPlacement (fun i => (M i).motion)
    IsConnectedAssembly Nτ pl ↔
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ∧
      contactConnected (fun i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon) := by
  intro D hDQ Nτ pl
  have hD : 0 < D := commonDenom_pos inst
  let Q : (i : Fin inst.n) → ClosedPolygon (inst.pieces i).m := fun i =>
    orientedReflClosedPoly inst i (τ i)
  have hQ_spec : ∀ i : Fin inst.n,
      let v0 := orientedScaledVerts D (inst.pieces i)
      let v : ZMod ((inst.pieces i).m + 3) → GaussianInt :=
        if τ i then fun k => (v0 (-k)).conj else v0
      (∀ k, (Q i).vertex k = gaussianIntToPlane (v k)) ∧
      (Q i).carrier = planeCondReflect (τ i) '' ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier ∧
      Schoenflies.inside (Q i).carrier = planeCondReflect (τ i) '' ((inst.scale (D : ℚ) hDQ).pieces i).interior ∧
      IsCCW (Q i) ∧
      (∀ Δ ∈ (Nτ.pieces i).triangles, Δ.planeOpenInterior ⊆ Schoenflies.inside (Q i).carrier) ∧
      (Schoenflies.inside (Q i).carrier ⊆
        closure (⋃ Δ ∈ (Nτ.pieces i).triangles, Δ.planeOpenInterior)) := by
    intro i
    have hs := orientedReflClosedPoly_spec inst i (τ i)
    simpa [Q, Nτ, NormalizedConnInstance.withRefl] using hs
  have hpoly_eq : ∀ i : Fin inst.n,
      ((M i).motion.mapSimplePolygon ⟨(inst.pieces i).m, Q i⟩).polyInt =
        ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt ∧
      ((M i).motion.mapSimplePolygon ⟨(inst.pieces i).m, Q i⟩).carrier =
        ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
    intro i
    have hm := mapSimplePolygon_refl_eq (M i) ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
    rw [hM i] at hm
    constructor
    · rw [hm.2, PlaneRigidMotion.polyInt_mapSimplePolygon]
      change (M i).motion.apply '' Schoenflies.inside (Q i).carrier = _
      rw [(hQ_spec i).2.2.1]; rfl
    · rw [hm.1, SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
        PlaneRigidMotion.carrier_mapClosedPolygon]
      change (M i).motion.apply '' (Q i).carrier = _
      rw [(hQ_spec i).2.1]; rfl
  have hdisj_iff : InteriorDisjoint Nτ pl ↔
      ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt := by
    constructor <;> intro h i j hij
    · rw [← (hpoly_eq i).1, ← (hpoly_eq j).1,
        PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _
        (hQ_spec i).2.2.2.2.1 (hQ_spec i).2.2.2.2.2
        (hQ_spec j).2.2.2.2.1 (hQ_spec j).2.2.2.2.2 (M i).motion (M j).motion).mp (h i j hij)
    · have hd := h i j hij
      rw [← (hpoly_eq i).1, ← (hpoly_eq j).1,
        PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon] at hd
      exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _
        (hQ_spec i).2.2.2.2.1 (hQ_spec i).2.2.2.2.2
        (hQ_spec j).2.2.2.2.1 (hQ_spec j).2.2.2.2.2 (M i).motion (M j).motion).mpr hd
  have hedges_equiv : ∀ i : Fin inst.n,
      ∃ (v : ZMod ((inst.pieces i).m + 3) → GaussianInt)
        (hne : ∀ k, v k ≠ v (k + 1)),
        (∀ k, (Q i).vertex k = gaussianIntToPlane (v k)) ∧
        (∀ e, e ∈ (Nτ.pieces i).edges ↔ e ∈ mkPolyEdges (inst.pieces i).m v hne) := by
    intro i
    let v0 := orientedScaledVerts D (inst.pieces i)
    let v : ZMod ((inst.pieces i).m + 3) → GaussianInt :=
      if τ i then fun k => (v0 (-k)).conj else v0
    have hne : ∀ k, v k ≠ v (k + 1) := by
      intro k hk
      have h1 : (Q i).vertex k = (Q i).vertex (k + 1) := by
        rw [(hQ_spec i).1 k, (hQ_spec i).1 (k + 1)]
        change gaussianIntToPlane (v k) = gaussianIntToPlane (v (k + 1))
        rw [hk]
      have h2 := (Q i).vertex_inj h1
      have h3 : (1 : ZMod ((inst.pieces i).m + 3)) = 0 := by linear_combination -h2
      haveI : NeZero ((inst.pieces i).m + 3) := ⟨Nat.succ_ne_zero _⟩
      haveI : Fact (1 < (inst.pieces i).m + 3) := ⟨by omega⟩
      have hval := ZMod.val_one ((inst.pieces i).m + 3)
      rw [h3, ZMod.val_zero] at hval
      omega
    refine ⟨v, hne, (hQ_spec i).1, fun e => ?_⟩
    cases hb : τ i
    · simp only [Nτ, NormalizedConnInstance.withRefl, hb, Bool.false_eq_true, ↓reduceIte,
        normalizeConn, normalizePiece, mkPolyEdges, v]
      rfl
    · simp only [Nτ, NormalizedConnInstance.withRefl, hb, ↓reduceIte,
        NormalizedPolygon.reflectY, normalizeConn, normalizePiece, mkPolyEdges,
        List.mem_map, List.mem_finRange, true_and, v]
      haveI : NeZero ((inst.pieces i).m + 3) := ⟨Nat.succ_ne_zero _⟩
      constructor
      · rintro ⟨e0, ⟨idx, rfl⟩, rfl⟩
        let k : ZMod ((inst.pieces i).m + 3) := -((idx.1 : ZMod ((inst.pieces i).m + 3)) + 1)
        refine ⟨⟨k.val, k.val_lt⟩, ?_⟩
        have hkv : (k.val : ZMod ((inst.pieces i).m + 3)) = k := ZMod.natCast_zmod_val k
        have h1 : -((k.val : ZMod ((inst.pieces i).m + 3))) = (idx.1 : ZMod ((inst.pieces i).m + 3)) + 1 := by
          rw [hkv]; simp [k]
        have h2 : -((k.val : ZMod ((inst.pieces i).m + 3)) + 1) = (idx.1 : ZMod ((inst.pieces i).m + 3)) := by
          rw [hkv]; simp [k]
        have hEdge_eq : ∀ (a₁ a₂ b₁ b₂ : GaussianInt) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
            a₁ = a₂ → b₁ = b₂ → (⟨a₁, b₁, h₁⟩ : IntEdge) = ⟨a₂, b₂, h₂⟩ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        exact hEdge_eq _ _ _ _ _ _ (by rw [h1]) (by rw [h2])
      · rintro ⟨idx, rfl⟩
        let k : ZMod ((inst.pieces i).m + 3) := -(idx.1 : ZMod ((inst.pieces i).m + 3)) - 1
        have hEdge_eq : ∀ (a₁ a₂ b₁ b₂ : GaussianInt) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
            a₁ = a₂ → b₁ = b₂ → (⟨a₁, b₁, h₁⟩ : IntEdge) = ⟨a₂, b₂, h₂⟩ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        refine ⟨⟨v0 k, v0 (k + 1), orientedScaledVerts_ne_succ hD (inst.pieces i)
            (vert_den_dvd_commonDenom inst i) k⟩,
          ⟨⟨k.val, k.val_lt⟩, ?_⟩, ?_⟩
        · have hkv : (k.val : ZMod ((inst.pieces i).m + 3)) = k := ZMod.natCast_zmod_val k
          exact hEdge_eq _ _ _ _ _ _ (by rw [hkv]) (by rw [hkv])
        · have hk1 : k + 1 = -(idx.1 : ZMod ((inst.pieces i).m + 3)) := by simp [k]
          have hk0 : k = -((idx.1 : ZMod ((inst.pieces i).m + 3)) + 1) := by simp [k]; ring
          simp only [IntEdge.reflectY]
          exact hEdge_eq _ _ _ _ _ _ (by rw [hk1]) (by rw [hk0])
  have hadj_iff : (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) →
      ∀ i j : Fin inst.n,
        PiecesInContact Nτ pl i j ↔
        contactAdj (fun k =>
          (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon) i j := by
    intro hdisj i j
    obtain ⟨vi, hnei, hvi, hei⟩ := hedges_equiv i
    obtain ⟨vj, hnej, hvj, hej⟩ := hedges_equiv j
    constructor
    · rintro ⟨hij, e₁, he₁, e₂, he₂, hcont⟩
      refine ⟨hij, ?_⟩
      obtain ⟨p, q, hpq, hseg⟩ := edgesInContact_imp_shareSegment hcont
      refine ⟨p, q, hpq, hseg.trans ?_⟩
      have hsub1 : segment ℝ ((M i).motion.apply (gaussianIntToPlane e₁.a))
          ((M i).motion.apply (gaussianIntToPlane e₁.b)) ⊆
          ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
        rw [← (hpoly_eq i).2]
        have he1' := (hei e₁).mp he₁
        simp only [mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he1'
        obtain ⟨idx, rfl⟩ := he1'
        rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
          PlaneRigidMotion.carrier_mapClosedPolygon, ← (M i).motion.image_segment]
        apply Set.image_mono
        rw [← hvi _, ← hvi _]
        exact ClosedPolygon.edge_subset_carrier
      have hsub2 : segment ℝ ((M j).motion.apply (gaussianIntToPlane e₂.a))
          ((M j).motion.apply (gaussianIntToPlane e₂.b)) ⊆
          ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).carrier := by
        rw [← (hpoly_eq j).2]
        have he2' := (hej e₂).mp he₂
        simp only [mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he2'
        obtain ⟨idx, rfl⟩ := he2'
        rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
          PlaneRigidMotion.carrier_mapClosedPolygon, ← (M j).motion.image_segment]
        apply Set.image_mono
        rw [← hvj _, ← hvj _]
        exact ClosedPolygon.edge_subset_carrier
      exact Set.inter_subset_inter hsub1 hsub2
    · rintro ⟨hij, p, q, hpq, hseg⟩
      refine ⟨hij, ?_⟩
      have hdisjQ : Disjoint ((M i).motion.mapSimplePolygon ⟨_, Q i⟩).polyInt
                             ((M j).motion.mapSimplePolygon ⟨_, Q j⟩).polyInt := by
        rw [(hpoly_eq i).1, (hpoly_eq j).1]
        exact hdisj i j hij
      have hshareQ : ShareSegment ((M i).motion.mapSimplePolygon ⟨_, Q i⟩)
                                  ((M j).motion.mapSimplePolygon ⟨_, Q j⟩) := by
        refine ⟨p, q, hpq, ?_⟩
        rw [(hpoly_eq i).2, (hpoly_eq j).2]
        exact hseg
      obtain ⟨e₁, he₁, e₂, he₂, hcont⟩ := shareSegment_imp_edgesInContact (Q i) (Q j)
        vi vj hvi hvj hnei hnej (hQ_spec i).2.2.2.1 (hQ_spec j).2.2.2.1
        (M i).motion (M j).motion hdisjQ hshareQ
      exact ⟨e₁, (hei e₁).mpr he₁, e₂, (hej e₂).mpr he₂, hcont⟩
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
  unfold IsConnectedAssembly contactConnected
  constructor
  · rintro ⟨hd, hconn⟩
    have hd' := hdisj_iff.mp hd
    refine ⟨hd', ?_⟩
    let R := contactAdj (fun k =>
      (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
    have heq : PiecesInContact Nτ pl = R := by
      funext i j; exact propext (hadj_iff hd' i j)
    have hconn' : ∀ i : Fin inst.n, Relation.ReflTransGen R ⟨0, inst.hn⟩ i := by
      rw [← heq]; exact hconn
    exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mp hconn'
  · rintro ⟨hd', hconn⟩
    refine ⟨hdisj_iff.mpr hd', ?_⟩
    let R := contactAdj (fun k =>
      (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
    have heq : PiecesInContact Nτ pl = R := by
      funext i j; exact propext (hadj_iff hd' i j)
    change ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact Nτ pl) ⟨0, inst.hn⟩ i
    rw [heq]
    exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mpr hconn

/-- **Reflection Acceptance Bridge**: `CONNRefl.Accepted inst ↔ ∃ τ, ConnAccepted ((normalizeConn inst).withRefl τ)`. -/
theorem normalizeConn_refl_accepted_iff (inst : ConnInstance) :
    CONNRefl.Accepted inst ↔
      ∃ τ : Fin inst.n → Bool, ConnAccepted ((normalizeConn inst).withRefl τ) := by
  set D := commonDenom inst
  have hD : 0 < D := commonDenom_pos inst
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  rw [← CONNRefl.Accepted_scale inst (D : ℚ) hDQ, CONNRefl.Accepted_iff_contactConnected]
  constructor
  · rintro ⟨M, hdisj, hconn⟩
    refine ⟨fun i => (M i).refl, rigidMotionsToPlacement (fun i => (M i).motion), ?_⟩
    exact (isConnectedAssembly_withRefl_iff inst (fun i => (M i).refl) M (fun _ => rfl)).mpr
      ⟨hdisj, hconn⟩
  · rintro ⟨τ, pl, hpl⟩
    let M : Fin inst.n → PlaneIsometry := fun i => ⟨τ i, (placementToRigidMotions pl) i⟩
    have hM : ∀ i, (M i).refl = τ i := fun _ => rfl
    have hpl_eq : rigidMotionsToPlacement (fun i => (M i).motion) = pl :=
      rigidMotionsToPlacement_placementToRigidMotions pl
    refine ⟨M, ?_⟩
    apply (isConnectedAssembly_withRefl_iff inst τ M hM).mp
    exact hpl_eq.symm ▸ hpl

end Reflections

/-! ## Section 2: Global Edge Indexing & Placed Boundary Coverage -/

section GlobalEdges

/-- Offset of piece `i`'s edges inside `N.allEdges`. -/
def vfEdgeOffset (N : NormalizedConnInstance) (i : Fin N.n) : ℕ :=
  ∑ k : Fin N.n, if k.1 < i.1 then (N.pieces k).edges.length else 0

lemma vfEdgeOffset_add_len_le (N : NormalizedConnInstance) (i : Fin N.n) :
    vfEdgeOffset N i + (N.pieces i).edges.length ≤ N.numEdges := by
  unfold vfEdgeOffset NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hle : (∑ k : Fin N.n, if k.1 < i.1 then (N.pieces k).edges.length else 0) +
      (N.pieces i).edges.length =
      ∑ k : Fin N.n, if k.1 ≤ i.1 then (N.pieces k).edges.length else 0 := by
    have hsplit : ∀ k : Fin N.n,
        (if k.1 ≤ i.1 then (N.pieces k).edges.length else 0) =
        (if k.1 < i.1 then (N.pieces k).edges.length else 0) +
        (if k = i then (N.pieces k).edges.length else 0) := by
      intro k
      by_cases hlt : k.1 < i.1
      · have hne : k ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        simp [hlt.le, hlt, hne]
      · by_cases heq : k = i
        · subst heq; simp
        · have hnle : ¬ k.1 ≤ i.1 := by
            intro hle; apply heq; ext; omega
          simp [hlt, heq, hnle]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hle]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> omega

/-- Computable global edge index for local edge `(i, k)`. -/
def globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) : Fin N.numEdges :=
  ⟨vfEdgeOffset N i + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (vfEdgeOffset_add_len_le N i)⟩

/-- Flattened list of `(i, k)` pairs parallel to `N.allEdges`. -/
def edgeListIdx (N : NormalizedConnInstance) :
    List (Σ i : Fin N.n, Fin (N.pieces i).edges.length) :=
  (List.finRange N.n).flatMap fun i =>
    (List.finRange (N.pieces i).edges.length).map fun k => ⟨i, k⟩

lemma edgeListIdx_length (N : NormalizedConnInstance) :
    (edgeListIdx N).length = N.numEdges := by
  unfold edgeListIdx NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  simp

/-- Piece owning global edge `α`. -/
def ownerPiece (N : NormalizedConnInstance) (α : Fin N.numEdges) : Fin N.n :=
  ((edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩).1

/-- Local edge index within `N.pieces (ownerPiece N α)` for global edge `α`. -/
def localEdgeIdx (N : NormalizedConnInstance) (α : Fin N.numEdges) :
    Fin (N.pieces (ownerPiece N α)).edges.length :=
  ((edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩).2

/-- Global-to-local edge index pair `(ownerPiece N α, (localEdgeIdx N α).1)`. -/
def edgePieceIdx (N : NormalizedConnInstance) (α : Fin N.numEdges) : Fin N.n × ℕ :=
  (ownerPiece N α, (localEdgeIdx N α).1)

/-- The `IntEdge` in `(N.withRefl τ).pieces (ownerPiece N α)` at global index `α`. -/
def edgeAt (N : NormalizedConnInstance) (τ : Fin N.n → Bool) (α : Fin N.numEdges) : IntEdge :=
  ((N.withRefl τ).pieces (ownerPiece N α)).edges.get
    ⟨(localEdgeIdx N α).1, by rw [N.withRefl_pieces_edges_length]; exact (localEdgeIdx N α).2⟩

private lemma flatMap_finRange_get {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → List α) (i : Fin n) (j : ℕ) (hj : j < (f i).length),
      ((List.finRange n).flatMap f)[(∑ k : Fin n, if k.1 < i.1 then (f k).length else 0) + j]? =
        some ((f i)[j]'hj) := by
  intro n
  induction n with
  | zero => intro f i; exact Fin.elim0 i
  | succ n ih =>
    intro f i j hj
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rcases i with ⟨_ | i', hi'⟩
    · have hoff0 : (∑ k : Fin (n + 1), if k.1 < (⟨0, hi'⟩ : Fin (n + 1)).1 then (f k).length else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _; simp
      have hj0 : j < (f 0).length := hj
      rw [hoff0, zero_add, List.getElem?_append_left hj0, List.getElem?_eq_getElem hj0]
      rfl
    · have hoff_eq : (∑ k : Fin (n + 1), if k.1 < (⟨i' + 1, hi'⟩ : Fin (n + 1)).1 then (f k).length else 0) =
          (f 0).length + ∑ k : Fin n, if k.1 < i' then (f k.succ).length else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
      rw [hoff_eq, add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih (fun k => f k.succ) ⟨i', by omega⟩ j hj

lemma edgeListIdx_get_globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    (edgeListIdx N).get ⟨(globalEdgeIdxC N i k).1, by rw [edgeListIdx_length]; exact (globalEdgeIdxC N i k).2⟩ =
      ⟨i, k⟩ := by
  have h := flatMap_finRange_get N.n
    (fun m => (List.finRange (N.pieces m).edges.length).map fun r =>
      (⟨m, r⟩ : Σ m : Fin N.n, Fin (N.pieces m).edges.length))
    i k.1 (by simp)
  have hidx : (∑ m : Fin N.n, if m.1 < i.1 then ((List.finRange (N.pieces m).edges.length).map
      fun r => (⟨m, r⟩ : Σ m : Fin N.n, Fin (N.pieces m).edges.length)).length else 0) + k.1 =
      (globalEdgeIdxC N i k).1 := by
    simp [globalEdgeIdxC, vfEdgeOffset]
  rw [hidx] at h
  have hget : some ((edgeListIdx N)[(globalEdgeIdxC N i k).1]'(by
      rw [edgeListIdx_length]; exact (globalEdgeIdxC N i k).2)) = some ⟨i, k⟩ := by
    rw [← List.getElem?_eq_getElem]
    simpa [edgeListIdx] using h
  exact Option.some.inj hget

lemma ownerPiece_globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    ownerPiece N (globalEdgeIdxC N i k) = i := by
  unfold ownerPiece
  rw [edgeListIdx_get_globalEdgeIdxC]

lemma localEdgeIdx_globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    (localEdgeIdx N (globalEdgeIdxC N i k)).1 = k.1 := by
  have h := edgeListIdx_get_globalEdgeIdxC N i k
  change ((edgeListIdx N).get ⟨(globalEdgeIdxC N i k).1, _⟩).2.1 = k.1
  rw [h]

lemma edgeAt_globalEdgeIdxC (N : NormalizedConnInstance) (τ : Fin N.n → Bool) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    edgeAt N τ (globalEdgeIdxC N i k) =
      ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩ := by
  unfold edgeAt
  have ho : ownerPiece N (globalEdgeIdxC N i k) = i := ownerPiece_globalEdgeIdxC N i k
  have hl : (localEdgeIdx N (globalEdgeIdxC N i k)).1 = k.1 := localEdgeIdx_globalEdgeIdxC N i k
  have h1 : ∀ (i₁ i₂ : Fin N.n) (hi : i₁ = i₂)
      (j₁ : Fin ((N.withRefl τ).pieces i₁).edges.length)
      (j₂ : Fin ((N.withRefl τ).pieces i₂).edges.length) (hj : j₁.1 = j₂.1),
      ((N.withRefl τ).pieces i₁).edges.get j₁ = ((N.withRefl τ).pieces i₂).edges.get j₂ := by
    intro i₁ i₂ hi j₁ j₂ hj
    subst hi
    congr 1
    exact Fin.ext hj
  exact h1 _ _ ho _ _ hl

lemma edgeAt_eq_withRefl_allEdges (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (α : Fin N.numEdges) :
    edgeAt N τ α = (N.withRefl τ).allEdges.get ⟨α.1, by
        change α.1 < (N.withRefl τ).numEdges
        rw [N.withRefl_numEdges]; exact α.2⟩ := by
  have hex : ∃ (i : Fin N.n) (k : Fin (N.pieces i).edges.length),
      globalEdgeIdxC N i k = α := by
    have hmem : (edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩ ∈ edgeListIdx N :=
      List.get_mem _ _
    unfold edgeListIdx at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [List.mem_map] at hi
    obtain ⟨k, _, hk⟩ := hi
    have hnd : (edgeListIdx N).Nodup := by
      unfold edgeListIdx
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_finRange _).map (fun a b h => by
          simpa using (Sigma.ext_iff.mp h).2), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      unfold Function.onFun
      rw [List.disjoint_left]
      intro p hpa hpb
      rw [List.mem_map] at hpa hpb
      obtain ⟨ka, _, rfl⟩ := hpa
      obtain ⟨kb, _, heq⟩ := hpb
      have h1 : ((List.finRange N.n)[a]'ha) = ((List.finRange N.n)[b]'hb) :=
        (Sigma.ext_iff.mp heq).1.symm
      have h2 := List.nodup_iff_injective_getElem.1 (List.nodup_finRange N.n) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h1
      exact hab.ne (congrArg Fin.val h2)
    refine ⟨i, k, Fin.ext ?_⟩
    have hget1 := edgeListIdx_get_globalEdgeIdxC N i k
    have hget2 : (edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩ = ⟨i, k⟩ := hk.symm
    have heq_get : (edgeListIdx N)[(globalEdgeIdxC N i k).1]'(by
        rw [edgeListIdx_length]; exact (globalEdgeIdxC N i k).2) =
        (edgeListIdx N)[α.1]'(by rw [edgeListIdx_length]; exact α.2) :=
      hget1.trans hget2.symm
    have hidx_eq := List.nodup_iff_injective_getElem.1 hnd
      (a₁ := ⟨(globalEdgeIdxC N i k).1, by rw [edgeListIdx_length]; exact (globalEdgeIdxC N i k).2⟩)
      (a₂ := ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩) heq_get
    exact congrArg (Fin.val : Fin (edgeListIdx N).length → ℕ) hidx_eq
  obtain ⟨i, k, rfl⟩ := hex
  rw [edgeAt_globalEdgeIdxC]
  have hflat := flatMap_finRange_get N.n (fun m => ((N.withRefl τ).pieces m).edges) i k.1
    (by rw [N.withRefl_pieces_edges_length]; exact k.2)
  have hoff : (∑ m : Fin N.n, if m.1 < i.1 then ((N.withRefl τ).pieces m).edges.length else 0) + k.1 =
      (globalEdgeIdxC N i k).1 := by
    simp only [globalEdgeIdxC, vfEdgeOffset]
    congr 1
    apply Finset.sum_congr rfl; intro m _
    split_ifs
    · exact N.withRefl_pieces_edges_length τ m
    · rfl
  rw [hoff] at hflat
  have hget : some ((N.withRefl τ).allEdges[(globalEdgeIdxC N i k).1]'(by
      show (globalEdgeIdxC N i k).1 < (N.withRefl τ).numEdges
      rw [N.withRefl_numEdges]; exact (globalEdgeIdxC N i k).2)) =
      some (((N.withRefl τ).pieces i).edges[k.1]'(by rw [N.withRefl_pieces_edges_length]; exact k.2)) := by
    rw [← List.getElem?_eq_getElem]
    simpa [NormalizedConnInstance.allEdges] using hflat
  exact (Option.some.inj hget).symm

lemma edgeAt_eq_cond_reflect (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (α : Fin N.numEdges) :
    edgeAt N τ α =
      if τ (ownerPiece N α) then (edgeAt N (fun _ => false) α).reflectY
      else edgeAt N (fun _ => false) α := by
  unfold edgeAt NormalizedConnInstance.withRefl
  dsimp only
  split_ifs with h
  · simp [h, NormalizedPolygon.reflectY]
  · simp [h]

lemma edgeAt_len_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool) (α : Fin N.numEdges) :
    (edgeAt N τ α).toIntVec2.len = (N.edgeVec α).len := by
  have h0 : edgeAt N (fun _ => false) α = N.allEdges.get α := by
    simpa [NormalizedConnInstance.withRefl] using edgeAt_eq_withRefl_allEdges N (fun _ => false) α
  rw [edgeAt_eq_cond_reflect N τ α, NormalizedConnInstance.edgeVec, ← h0]
  split_ifs
  · exact IntEdge.reflectY_len _
  · rfl

lemma edgeAt_normSq_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool) (α : Fin N.numEdges) :
    (edgeAt N τ α).toIntVec2.normSq = (N.edgeVec α).normSq := by
  have h0 : edgeAt N (fun _ => false) α = N.allEdges.get α := by
    simpa [NormalizedConnInstance.withRefl] using edgeAt_eq_withRefl_allEdges N (fun _ => false) α
  rw [edgeAt_eq_cond_reflect N τ α, NormalizedConnInstance.edgeVec, ← h0]
  split_ifs
  · exact IntEdge.reflectY_normSq _
  · rfl

lemma edgeAt_vec_normSq_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool) (α : Fin N.numEdges) :
    (edgeAt N τ α).vec.normSq = (N.edgeVec α).normSq := by
  rw [← edgeAt_normSq_eq N τ α]
  rfl

/-- Computable `edgeCount` using `globalEdgeIdxC`. -/
def edgeCountC {N : NormalizedConnInstance} (T : ContactTree N)
    (j : Fin N.n) (e : Fin N.numEdges) : ℕ :=
  if h : j = ⟨0, N.hn⟩ then 0
  else
    edgeCountC T (T.parent j) e +
    (if globalEdgeIdxC N (T.parent j) (T.parentEdge j) = e then 1 else 0) +
    (if globalEdgeIdxC N j (T.childEdge j) = e then 1 else 0)
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j h

lemma edgeCountC_root {N : NormalizedConnInstance} (T : ContactTree N) (e : Fin N.numEdges) :
    edgeCountC T ⟨0, N.hn⟩ e = 0 := by
  rw [edgeCountC]; simp

lemma edgeCountC_child {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n)
    (hj : j ≠ ⟨0, N.hn⟩) (e : Fin N.numEdges) :
    edgeCountC T j e =
      edgeCountC T (T.parent j) e +
      (if globalEdgeIdxC N (T.parent j) (T.parentEdge j) = e then 1 else 0) +
      (if globalEdgeIdxC N j (T.childEdge j) = e then 1 else 0) := by
  rw [edgeCountC, dif_neg hj]

/-- Computable `kappa` using `edgeCountC`. -/
def kappaC {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n) : ℕ :=
  ∏ e : Fin N.numEdges, (N.edgeVec e).normSq ^ (edgeCountC T j e / 2)

/-- Computable `alpha` using `edgeCountC`. -/
def alphaC {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n)
    (e : Fin N.numEdges) : Bool :=
  (edgeCountC T j e % 2 == 1)

lemma kappaC_pos {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n) :
    0 < kappaC T j := by
  unfold kappaC
  exact Finset.prod_pos fun e _ => pow_pos (IntVec2.normSq_pos _) _

lemma allEdges_get_globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    N.allEdges.get ⟨(globalEdgeIdxC N i k).1, (globalEdgeIdxC N i k).2⟩ = (N.pieces i).edges.get k := by
  have hflat := flatMap_finRange_get N.n (fun m => (N.pieces m).edges) i k.1 k.2
  have hoff : (∑ m : Fin N.n, if m.1 < i.1 then (N.pieces m).edges.length else 0) + k.1 =
      (globalEdgeIdxC N i k).1 := rfl
  rw [hoff] at hflat
  have hget : some (N.allEdges[(globalEdgeIdxC N i k).1]'(globalEdgeIdxC N i k).2) =
      some ((N.pieces i).edges[k.1]'k.2) := by
    rw [← List.getElem?_eq_getElem]
    simpa [NormalizedConnInstance.allEdges] using hflat
  exact Option.some.inj hget

lemma edgeVec_len_globalEdgeIdxC (N : NormalizedConnInstance) (i : Fin N.n)
    (k : Fin (N.pieces i).edges.length) :
    (N.edgeVec (globalEdgeIdxC N i k)).len = ‖((N.pieces i).edges.get k).vec.toComplex‖ := by
  unfold NormalizedConnInstance.edgeVec
  rw [show N.allEdges.get (globalEdgeIdxC N i k) = (N.pieces i).edges.get k from
      allEdges_get_globalEdgeIdxC N i k, IntEdge.toIntVec2, GaussianInt.toIntVec2_len]

lemma norm_stdZ_eq_prod_powC {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n) :
    ‖(T.stdZ j).toComplex‖ = ∏ e : Fin N.numEdges, (N.edgeVec e).len ^ (edgeCountC T j e) := by
  by_cases hj : j = ⟨0, N.hn⟩
  · subst hj
    simp [ContactTree.stdZ_root, edgeCountC_root, GaussianInt.toComplex_one]
  · have hlt := T.depth_parent_lt j hj
    have ih := norm_stdZ_eq_prod_powC T (T.parent j)
    rw [ContactTree.stdZ_child T j hj]
    simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_mul, GaussianInt.toComplex_conj,
      norm_neg, norm_mul, Complex.norm_conj]
    rw [ih]
    have hpsi : ‖(T.psiEdge j).vec.toComplex‖ =
        (N.edgeVec (globalEdgeIdxC N (T.parent j) (T.parentEdge j))).len :=
      (edgeVec_len_globalEdgeIdxC N (T.parent j) (T.parentEdge j)).symm
    have hchi : ‖(T.chiEdge j).vec.toComplex‖ =
        (N.edgeVec (globalEdgeIdxC N j (T.childEdge j))).len :=
      (edgeVec_len_globalEdgeIdxC N j (T.childEdge j)).symm
    rw [hpsi, hchi]
    have h1 : ∀ (ep : Fin N.numEdges),
        (N.edgeVec ep).len = ∏ e : Fin N.numEdges, (N.edgeVec e).len ^ (if ep = e then 1 else 0) := by
      intro ep
      rw [Finset.prod_eq_single ep]
      · simp
      · intro e _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs =>
      rw [h1 (globalEdgeIdxC N (T.parent j) (T.parentEdge j)),
          h1 (globalEdgeIdxC N j (T.childEdge j))]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [edgeCountC_child T j hj e, pow_add, pow_add]
termination_by T.depth j

lemma lemma_2_9_lengthsC {N : NormalizedConnInstance} (T : ContactTree N) (j : Fin N.n) :
    ‖(T.stdZ j).toComplex‖ =
      (kappaC T j : ℝ) * ∏ e : Fin N.numEdges,
        if alphaC T j e then (N.edgeVec e).len else 1 := by
  rw [norm_stdZ_eq_prod_powC T j]
  unfold kappaC alphaC
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have hdiv : edgeCountC T j e = 2 * (edgeCountC T j e / 2) + edgeCountC T j e % 2 :=
    (Nat.div_add_mod _ 2).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul]
  have hsq : (N.edgeVec e).len ^ 2 = ((N.edgeVec e).normSq : ℝ) := by
    rw [IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsq, Nat.cast_pow]
  congr 1
  have hmod : edgeCountC T j e % 2 = 0 ∨ edgeCountC T j e % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

lemma edgeVec_withRefl_len (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (e : Fin (N.withRefl τ).numEdges) :
    ((N.withRefl τ).edgeVec e).len = (N.edgeVec ⟨e.1, by rw [← N.withRefl_numEdges τ]; exact e.2⟩).len := by
  let α : Fin N.numEdges := ⟨e.1, by rw [← N.withRefl_numEdges τ]; exact e.2⟩
  rw [← edgeAt_len_eq N τ α]
  unfold NormalizedConnInstance.edgeVec
  congr 1
  have h1 : (N.withRefl τ).allEdges.get e =
      (N.withRefl τ).allEdges.get ⟨α.1, by change α.1 < (N.withRefl τ).numEdges; rw [N.withRefl_numEdges]; exact α.2⟩ := rfl
  rw [h1, ← edgeAt_eq_withRefl_allEdges N τ α]

private lemma simplePolygon_vertices_map (M : PlaneIsometry) (P : SimplePolygon) :
    (M.mapSimplePolygon P).vertices = M.apply '' P.vertices := by
  ext y
  rw [← M.right_inv y]
  set x := M.inv.apply y
  simp only [SimplePolygon.vertices, Set.mem_range, Set.mem_image, M.isometry.injective.eq_iff,
    exists_eq_right]
  dsimp only [PlaneIsometry.mapSimplePolygon]
  cases h : M.refl
  · rw [if_neg (by decide)]
    simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
      PlaneIsometry.apply, h, planeCondReflect_false]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by simpa [M.motion.isometry.injective.eq_iff] using hi⟩
  · rw [if_pos rfl]
    simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
      PlaneIsometry.reflectClosedPolygon, PlaneIsometry.apply, h, planeCondReflect_true]
    constructor <;> rintro ⟨i, hi⟩ <;>
      exact ⟨i, by simpa [M.motion.isometry.injective.eq_iff, planeReflectY_injective.eq_iff] using hi⟩

private lemma planeIsometry_image_segment (M : PlaneIsometry) (a b : Plane) :
    M.apply '' segment ℝ a b = segment ℝ (M.apply a) (M.apply b) := by
  cases h : M.refl
  · simp [PlaneIsometry.apply, h, M.motion.image_segment]
  · have hfn : M.apply = fun x => M.motion.apply (planeReflectY x) := by
      funext x; simp [PlaneIsometry.apply, h]
    rw [hfn]
    simp only [← Set.image_image, image_planeReflectY_segment, M.motion.image_segment]

private lemma simplePolygon_edges_map (M : PlaneIsometry) (P : SimplePolygon) :
    Set.range (M.mapSimplePolygon P).poly.edge =
      (fun r => M.apply '' P.poly.edge r) '' Set.univ := by
  ext s
  simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
  cases h : M.refl
  · have hmp : M.mapSimplePolygon P = M.motion.mapSimplePolygon P := by
      simp [PlaneIsometry.mapSimplePolygon, h]
    rw [hmp]
    have hm : (M.motion.mapSimplePolygon P).m = P.m := rfl
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon, ClosedPolygon.edge,
        PlaneIsometry.apply, h, planeCondReflect_false, M.motion.image_segment]
      rfl
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon, ClosedPolygon.edge,
        PlaneIsometry.apply, h, planeCondReflect_false, M.motion.image_segment]
      rfl
  · have hmp : M.mapSimplePolygon P =
        M.motion.mapSimplePolygon ⟨P.m, PlaneIsometry.reflectClosedPolygon P.poly⟩ := by
      simp [PlaneIsometry.mapSimplePolygon, h]
    rw [hmp]
    have hfn : M.apply = fun x => M.motion.apply (planeReflectY x) := by
      funext x; simp [PlaneIsometry.apply, h]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
        PlaneIsometry.reflectClosedPolygon, ClosedPolygon.edge]
      rw [hfn, ← Set.image_image, image_planeReflectY_segment, M.motion.image_segment]
      rfl
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon,
        PlaneIsometry.reflectClosedPolygon, ClosedPolygon.edge]
      rw [hfn, ← Set.image_image, image_planeReflectY_segment, M.motion.image_segment]
      rfl

private lemma normalizeConn_pieces (inst : ConnInstance) (i : Fin inst.n) :
    (normalizeConn inst).pieces i = normalizePiece inst i := rfl

private lemma normalizePiece_edges (inst : ConnInstance) (i : Fin inst.n) :
    (normalizePiece inst i).edges =
      mkPolyEdges (inst.pieces i).m (orientedScaledVerts (commonDenom inst) (inst.pieces i))
        (orientedScaledVerts_ne_succ (commonDenom_pos inst) (inst.pieces i)
          (vert_den_dvd_commonDenom inst i)) := rfl

private lemma normalizePiece_edges_length (inst : ConnInstance) (i : Fin inst.n) :
    (normalizePiece inst i).edges.length = (inst.pieces i).m + 3 := by
  rw [normalizePiece_edges, mkPolyEdges, List.length_map, List.length_finRange]

private lemma mkPolyEdges_get (m : ℕ) (v : ZMod (m + 3) → GaussianInt)
    (hne : ∀ k : ZMod (m + 3), v k ≠ v (k + 1)) (j : ℕ) (hj : j < m + 3) :
    (mkPolyEdges m v hne)[j]'(by simp [mkPolyEdges, hj]) =
      ⟨v (j : ZMod (m + 3)), v ((j : ZMod (m + 3)) + 1), hne (j : ZMod (m + 3))⟩ := by
  simp [mkPolyEdges]

/-- Vertex and edge coverage of placed pieces under `normalizeConn inst`. -/
lemma placed_verts_and_edges_cover (inst : ConnInstance) (τ : Fin inst.n → Bool)
    (M : Fin inst.n → PlaneIsometry) (hM : ∀ i, (M i).refl = τ i) :
    let N := normalizeConn inst
    let D := commonDenom inst
    let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
    let P : Fin inst.n → SimplePolygon := fun i =>
      (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
    let t : Fin inst.n → ℂ := fun i => planeToComplex (M i).motion.trans
    let R : Fin inst.n → ℂ := fun i => planeToComplex (M i).motion.rot
    (Set.range (fun α : Fin N.numEdges =>
        complexToPlane (placePt (t (ownerPiece N α)) (R (ownerPiece N α)) (edgeAt N τ α).a)) = Vset P) ∧
    (∀ i : Fin inst.n,
      (∀ β : Fin N.numEdges, ownerPiece N β = i → ∃ r : ZMod ((P i).m + 3),
        segment ℝ (complexToPlane (placePt (t i) (R i) (edgeAt N τ β).a))
                  (complexToPlane (placePt (t i) (R i) (edgeAt N τ β).b)) = (P i).poly.edge r) ∧
      (∀ r : ZMod ((P i).m + 3), ∃ β : Fin N.numEdges, ownerPiece N β = i ∧
        segment ℝ (complexToPlane (placePt (t i) (R i) (edgeAt N τ β).a))
                  (complexToPlane (placePt (t i) (R i) (edgeAt N τ β).b)) = (P i).poly.edge r)) := by
  intro N D hDQ P t R
  have hD : 0 < D := commonDenom_pos inst
  have hplace : ∀ (i : Fin inst.n) (p : GaussianInt),
      complexToPlane (placePt (t i) (R i) p) = (M i).motion.apply (gaussianIntToPlane p) := by
    intro i p
    rw [placePt_eq_planeToComplex_apply (M i).motion p, complexToPlane_planeToComplex]
  have hpiece : ∀ (i : Fin inst.n),
      (Set.range (fun k : Fin (N.pieces i).edges.length =>
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        (M i).motion.apply (gaussianIntToPlane e.a)) = (P i).vertices) ∧
      (∀ k : Fin (N.pieces i).edges.length, ∃ r : ZMod ((P i).m + 3),
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        segment ℝ ((M i).motion.apply (gaussianIntToPlane e.a))
                  ((M i).motion.apply (gaussianIntToPlane e.b)) = (P i).poly.edge r) ∧
      (∀ r : ZMod ((P i).m + 3), ∃ k : Fin (N.pieces i).edges.length,
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        segment ℝ ((M i).motion.apply (gaussianIntToPlane e.a))
                  ((M i).motion.apply (gaussianIntToPlane e.b)) = (P i).poly.edge r) := by
    intro i
    let PS := (inst.scale (D : ℚ) hDQ).pieces i
    have hPS_m : PS.m = (inst.pieces i).m := rfl
    have hPS_vert : ∀ k : ZMod ((inst.pieces i).m + 3),
        PS.poly.vertex k = gaussianIntToPlane (scaledVerts D (inst.pieces i) k) :=
      scaledVerts_toPlane hD (inst.pieces i) (vert_den_dvd_commonDenom inst i)
    have hlen_m : (N.pieces i).edges.length = (inst.pieces i).m + 3 :=
      (congr_arg (fun p => p.edges.length) (normalizeConn_pieces inst i)).trans
        (normalizePiece_edges_length inst i)
    haveI : NeZero ((inst.pieces i).m + 3) := ⟨Nat.succ_ne_zero _⟩
    have hP_vert_img : (P i).vertices =
        (M i).apply '' Set.range (fun s : ZMod ((inst.pieces i).m + 3) =>
          gaussianIntToPlane (scaledVerts D (inst.pieces i) s)) := by
      rw [simplePolygon_vertices_map (M i) PS.toSimplePolygon]
      congr 1
      simp only [SimplePolygon.vertices, RatSimplePolygon.toSimplePolygon]
      ext x
      change (∃ y : ZMod ((inst.pieces i).m + 3), PS.poly.vertex y = x) ↔ _
      simp [hPS_vert]
    have hP_edge_img : Set.range (P i).poly.edge =
        Set.range (fun s : ZMod ((inst.pieces i).m + 3) =>
          segment ℝ ((M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) s)))
                    ((M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) (s + 1))))) := by
      have hr := simplePolygon_edges_map (M i) PS.toSimplePolygon
      ext seg
      rw [hr]
      have hPS_vert' : ∀ k : ZMod (PS.m + 3),
          PS.poly.vertex k = gaussianIntToPlane (scaledVerts D (inst.pieces i) k) := hPS_vert
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range,
        RatSimplePolygon.toSimplePolygon, ClosedPolygon.edge]
      simp_rw [hPS_vert', planeIsometry_image_segment]
      rfl
    have hlist_get_eq : ∀ (l₁ l₂ : List IntEdge) (h : l₁ = l₂) (j : ℕ)
        (hj₁ : j < l₁.length) (hj₂ : j < l₂.length), l₁.get ⟨j, hj₁⟩ = l₂.get ⟨j, hj₂⟩ := by
      rintro _ _ rfl _ _ _; rfl
    have hN_edge_get : ∀ (k : Fin (N.pieces i).edges.length),
        (N.pieces i).edges.get k =
          ⟨orientedScaledVerts D (inst.pieces i) (k.1 : ZMod ((inst.pieces i).m + 3)),
           orientedScaledVerts D (inst.pieces i) ((k.1 : ZMod ((inst.pieces i).m + 3)) + 1),
           orientedScaledVerts_ne_succ hD (inst.pieces i) (vert_den_dvd_commonDenom inst i) _⟩ := by
      intro k
      have hk : k.1 < (inst.pieces i).m + 3 := hlen_m ▸ k.2
      have heq : (N.pieces i).edges =
          mkPolyEdges (inst.pieces i).m (orientedScaledVerts D (inst.pieces i))
            (orientedScaledVerts_ne_succ hD (inst.pieces i) (vert_den_dvd_commonDenom inst i)) := rfl
      have hget := hlist_get_eq _ _ heq k.1 k.2 (by simp [mkPolyEdges, hk])
      change (N.pieces i).edges.get k = _
      rw [hget, List.get_eq_getElem, mkPolyEdges_get _ _ _ _ hk]
    have hNτ_edge_get : ∀ (k : Fin (N.pieces i).edges.length),
        ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩ =
          if τ i then ((N.pieces i).edges.get k).reflectY else (N.pieces i).edges.get k := by
      intro k
      by_cases hτ : τ i = true
      · have heq : ((N.withRefl τ).pieces i).edges = (N.pieces i).reflectY.edges := by
          simp [NormalizedConnInstance.withRefl, hτ]
        have hget := hlist_get_eq _ _ heq k.1 (by rw [N.withRefl_pieces_edges_length]; exact k.2)
          (by simp [k.2])
        rw [hget, if_pos hτ]
        simp [NormalizedPolygon.reflectY]
      · have heq : ((N.withRefl τ).pieces i).edges = (N.pieces i).edges := by
          simp [NormalizedConnInstance.withRefl, hτ]
        have hget := hlist_get_eq _ _ heq k.1 (by rw [N.withRefl_pieces_edges_length]; exact k.2) k.2
        rw [hget, if_neg hτ]
    have hlocal_edge : ∀ (k : Fin (N.pieces i).edges.length),
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        ∃ s : ZMod ((inst.pieces i).m + 3),
          ((M i).motion.apply (gaussianIntToPlane e.a) =
              (M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) s)) ∧
           (M i).motion.apply (gaussianIntToPlane e.b) =
              (M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) (s + 1)))) ∨
          ((M i).motion.apply (gaussianIntToPlane e.a) =
              (M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) (s + 1))) ∧
           (M i).motion.apply (gaussianIntToPlane e.b) =
              (M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) s))) := by
      intro k
      let kv : ZMod ((inst.pieces i).m + 3) := (k.1 : ZMod ((inst.pieces i).m + 3))
      rw [hNτ_edge_get k, hN_edge_get k]
      by_cases hτ : τ i = true
      · have hMi : (M i).refl = true := (hM i).trans hτ
        rw [if_pos hτ]
        dsimp only [IntEdge.reflectY, orientedScaledVerts]
        split_ifs
        · refine ⟨kv, Or.inr ⟨?_, ?_⟩⟩ <;>
            simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj, kv]
        · refine ⟨-(kv + 1), Or.inl ⟨?_, ?_⟩⟩
          · simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj, kv]
          · simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj, kv]
      · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
        have hMi : (M i).refl = false := (hM i).trans hτf
        rw [if_neg hτ]
        dsimp only [orientedScaledVerts]
        split_ifs
        · refine ⟨kv, Or.inl ⟨?_, ?_⟩⟩ <;> simp [PlaneIsometry.apply, hMi, kv]
        · refine ⟨-(kv + 1), Or.inr ⟨?_, ?_⟩⟩
          · simp [PlaneIsometry.apply, hMi, kv]
          · simp [PlaneIsometry.apply, hMi, kv]
    have hlocal_edge_surj : ∀ (s : ZMod ((inst.pieces i).m + 3)), ∃ k : Fin (N.pieces i).edges.length,
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        segment ℝ ((M i).motion.apply (gaussianIntToPlane e.a)) ((M i).motion.apply (gaussianIntToPlane e.b)) =
          segment ℝ ((M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) s)))
                    ((M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) (s + 1)))) := by
      intro s
      by_cases hcc : isCCWInt (inst.pieces i).m (scaledVerts D (inst.pieces i)) = true
      · let k : Fin (N.pieces i).edges.length := ⟨s.val, by rw [hlen_m]; exact s.val_lt⟩
        have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s := ZMod.natCast_zmod_val s
        refine ⟨k, ?_⟩
        dsimp only
        rw [hNτ_edge_get k, hN_edge_get k]
        by_cases hτ : τ i = true
        · have hMi : (M i).refl = true := (hM i).trans hτ
          rw [if_pos hτ]
          simp only [IntEdge.reflectY, orientedScaledVerts, if_pos hcc, hkv]
          simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj, segment_symm]
        · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
          have hMi : (M i).refl = false := (hM i).trans hτf
          rw [if_neg hτ]
          simp only [orientedScaledVerts, if_pos hcc, hkv]
          simp [PlaneIsometry.apply, hMi]
      · let s' : ZMod ((inst.pieces i).m + 3) := -(s + 1)
        let k : Fin (N.pieces i).edges.length := ⟨s'.val, by rw [hlen_m]; exact s'.val_lt⟩
        have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s' := ZMod.natCast_zmod_val s'
        have hs1 : -s' = s + 1 := by simp [s']
        have hs0 : -(s' + 1) = s := by simp [s']
        refine ⟨k, ?_⟩
        dsimp only
        rw [hNτ_edge_get k, hN_edge_get k]
        by_cases hτ : τ i = true
        · have hMi : (M i).refl = true := (hM i).trans hτ
          rw [if_pos hτ]
          simp only [IntEdge.reflectY, orientedScaledVerts, if_neg hcc, hkv, hs1, hs0]
          simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj]
        · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
          have hMi : (M i).refl = false := (hM i).trans hτf
          rw [if_neg hτ]
          simp only [orientedScaledVerts, if_neg hcc, hkv, hs1, hs0]
          simp [PlaneIsometry.apply, hMi, segment_symm]
    have hlocal_vert_surj : ∀ (s : ZMod ((inst.pieces i).m + 3)), ∃ k : Fin (N.pieces i).edges.length,
        let e := ((N.withRefl τ).pieces i).edges.get ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩
        (M i).motion.apply (gaussianIntToPlane e.a) =
          (M i).apply (gaussianIntToPlane (scaledVerts D (inst.pieces i) s)) := by
      intro s
      by_cases hcc : isCCWInt (inst.pieces i).m (scaledVerts D (inst.pieces i)) = true
      · by_cases hτ : τ i = true
        · have hMi : (M i).refl = true := (hM i).trans hτ
          let s' : ZMod ((inst.pieces i).m + 3) := s - 1
          let k : Fin (N.pieces i).edges.length := ⟨s'.val, by rw [hlen_m]; exact s'.val_lt⟩
          have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s' := ZMod.natCast_zmod_val s'
          refine ⟨k, ?_⟩
          dsimp only
          rw [hNτ_edge_get k, hN_edge_get k, if_pos hτ]
          simp only [IntEdge.reflectY, orientedScaledVerts, if_pos hcc, hkv, s', sub_add_cancel]
          simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj]
        · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
          have hMi : (M i).refl = false := (hM i).trans hτf
          let k : Fin (N.pieces i).edges.length := ⟨s.val, by rw [hlen_m]; exact s.val_lt⟩
          have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s := ZMod.natCast_zmod_val s
          refine ⟨k, ?_⟩
          dsimp only
          rw [hNτ_edge_get k, hN_edge_get k, if_neg hτ]
          simp only [orientedScaledVerts, if_pos hcc, hkv]
          simp [PlaneIsometry.apply, hMi]
      · by_cases hτ : τ i = true
        · have hMi : (M i).refl = true := (hM i).trans hτ
          let s' : ZMod ((inst.pieces i).m + 3) := -(s + 1)
          let k : Fin (N.pieces i).edges.length := ⟨s'.val, by rw [hlen_m]; exact s'.val_lt⟩
          have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s' := ZMod.natCast_zmod_val s'
          refine ⟨k, ?_⟩
          dsimp only
          rw [hNτ_edge_get k, hN_edge_get k, if_pos hτ]
          simp only [IntEdge.reflectY, orientedScaledVerts, if_neg hcc, hkv, s']
          have hneg : -(-(s + 1) + 1) = s := by ring
          rw [hneg]
          simp [PlaneIsometry.apply, hMi, gaussianIntToPlane_conj]
        · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
          have hMi : (M i).refl = false := (hM i).trans hτf
          let s' : ZMod ((inst.pieces i).m + 3) := -s
          let k : Fin (N.pieces i).edges.length := ⟨s'.val, by rw [hlen_m]; exact s'.val_lt⟩
          have hkv : ((k.1 : ℕ) : ZMod ((inst.pieces i).m + 3)) = s' := ZMod.natCast_zmod_val s'
          refine ⟨k, ?_⟩
          dsimp only
          rw [hNτ_edge_get k, hN_edge_get k, if_neg hτ]
          simp only [orientedScaledVerts, if_neg hcc, hkv, s', neg_neg]
          simp [PlaneIsometry.apply, hMi]
    refine ⟨?_, ?_, ?_⟩
    · rw [hP_vert_img]
      ext x
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨k, rfl⟩
        rcases hlocal_edge k with ⟨s, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact ⟨_, ⟨s, rfl⟩, h1.symm⟩
        · exact ⟨_, ⟨s + 1, rfl⟩, h1.symm⟩
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        obtain ⟨k, hk⟩ := hlocal_vert_surj s
        exact ⟨k, hk⟩
    · intro k
      obtain ⟨s, hs⟩ := hlocal_edge k
      have hseg : segment ℝ ((M i).motion.apply (gaussianIntToPlane (((N.withRefl τ).pieces i).edges.get
            ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩).a))
          ((M i).motion.apply (gaussianIntToPlane (((N.withRefl τ).pieces i).edges.get
            ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩).b)) ∈
          Set.range (P i).poly.edge := by
        rw [hP_edge_img]
        refine ⟨s, ?_⟩
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, segment_symm]
      rcases Set.mem_range.mp hseg with ⟨r, hr⟩
      exact ⟨r, hr.symm⟩
    · intro r
      have hmem : (P i).poly.edge r ∈ Set.range (P i).poly.edge := ⟨r, rfl⟩
      rw [hP_edge_img] at hmem
      rcases Set.mem_range.mp hmem with ⟨s, hs⟩
      obtain ⟨k, hk⟩ := hlocal_edge_surj s
      exact ⟨k, hk.trans hs⟩
  constructor
  · ext x
    simp only [Set.mem_range, Vset, Set.mem_iUnion]
    constructor
    · rintro ⟨α, rfl⟩
      let i := ownerPiece N α
      let k := localEdgeIdx N α
      refine ⟨i, ?_⟩
      rw [hplace i, ← (hpiece i).1]
      exact ⟨k, rfl⟩
    · rintro ⟨i, hx⟩
      rw [← (hpiece i).1, Set.mem_range] at hx
      obtain ⟨k, rfl⟩ := hx
      refine ⟨globalEdgeIdxC N i k, ?_⟩
      rw [ownerPiece_globalEdgeIdxC, hplace i, edgeAt_globalEdgeIdxC]
  · intro i
    constructor
    · intro β hβ
      subst hβ
      let k := localEdgeIdx N β
      obtain ⟨r, hr⟩ := (hpiece (ownerPiece N β)).2.1 k
      refine ⟨r, ?_⟩
      rw [hplace (ownerPiece N β), hplace (ownerPiece N β)]
      exact hr
    · intro r
      obtain ⟨k, hk⟩ := (hpiece i).2.2 r
      refine ⟨globalEdgeIdxC N i k, ownerPiece_globalEdgeIdxC N i k, ?_⟩
      rw [hplace i, hplace i, edgeAt_globalEdgeIdxC]
      exact hk

end GlobalEdges

/-! ## Section 3: Refined Cell Polytope & Combinatorial Exposed-Cycle Verification -/

section RefinedCell

/-- Three-valued sign for pairwise geometric tests in the refined arrangement. -/
inductive Sign3
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Complete sign table for all `M × M` global vertex/edge tests. -/
structure SignTable (M : ℕ) where
  sx : Fin M → Fin M → Sign3
  sy : Fin M → Fin M → Sign3
  sPerp : Fin M → Fin M → Sign3
  sParA : Fin M → Fin M → Sign3
  sParB : Fin M → Fin M → Sign3

/-- Append 2 `diffDotRow`s enforcing a `Sign3` sign constraint on `(g, i₁, p₁, i₂, p₂)`. -/
def signPairRows (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) : List (PolytopeRow N_τ.n) :=
  match s with
  | .zero => [diffDotRow N_τ z g i₁ p₁ i₂ p₂ 0, diffDotRow N_τ z g i₂ p₂ i₁ p₁ 0]
  | .pos  => [diffDotRow N_τ z g i₁ p₁ i₂ p₂ (-1), diffDotRow N_τ z g i₁ p₁ i₂ p₂ (-1)]
  | .neg  => [diffDotRow N_τ z g i₂ p₂ i₁ p₁ (-1), diffDotRow N_τ z g i₂ p₂ i₁ p₁ (-1)]

lemma signPairRows_length (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) :
    (signPairRows N_τ z g i₁ p₁ i₂ p₂ s).length = 2 := by
  cases s <;> rfl

/-- Ten sign-table rows for a single `(α, β)` edge pair. -/
def signCellRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges)
    (α β : Fin N.numEdges) : List (PolytopeRow (N.withRefl τ).n) :=
  let N_τ := N.withRefl τ
  let iα : Fin N_τ.n := ownerPiece N α
  let iβ : Fin N_τ.n := ownerPiece N β
  let eα := edgeAt N τ α
  let eβ := edgeAt N τ β
  let hβ := z iβ * eβ.vec
  signPairRows N_τ z 1 iα eα.a iβ eβ.a (st.sx α β) ++
  signPairRows N_τ z GaussianInt.I iα eα.a iβ eβ.a (st.sy α β) ++
  signPairRows N_τ z (-GaussianInt.I * hβ) iα eα.a iβ eβ.a (st.sPerp α β) ++
  signPairRows N_τ z hβ iα eα.a iβ eβ.a (st.sParA α β) ++
  signPairRows N_τ z hβ iα eα.a iβ eβ.b (st.sParB α β)

lemma signCellRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) (α β : Fin N.numEdges) :
    (signCellRows N τ z st α β).length = 10 := by
  unfold signCellRows
  simp only [List.length_append, signPairRows_length]

/-- All sign-table rows (10 rows per `(α, β)` pair). -/
def signTableRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) : List (PolytopeRow (N.withRefl τ).n) :=
  (List.finRange N.numEdges).flatMap fun α =>
    (List.finRange N.numEdges).flatMap fun β =>
      signCellRows N τ z st α β

lemma signTableRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) :
    (signTableRows N τ z st).length = 10 * N.numEdges ^ 2 := by
  unfold signTableRows
  have hinner : ∀ α : Fin N.numEdges,
      ((List.finRange N.numEdges).flatMap fun β => signCellRows N τ z st α β).length =
        10 * N.numEdges := by
    intro α
    rw [List.length_flatMap]
    have hmap : ((List.finRange N.numEdges).map fun β => (signCellRows N τ z st α β).length) =
        (List.finRange N.numEdges).map (fun _ => 10) :=
      List.map_congr_left fun β _ => signCellRows_length N τ z st α β
    rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  rw [List.length_flatMap]
  have hmap : ((List.finRange N.numEdges).map fun α =>
        ((List.finRange N.numEdges).flatMap fun β => signCellRows N τ z st α β).length) =
      (List.finRange N.numEdges).map (fun _ => 10 * N.numEdges) :=
    List.map_congr_left fun α _ => hinner α
  rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- All rows of the refined cell polytope: `polytopeRows` followed by `signTableRows`. -/
def refinedRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) : List (PolytopeRow (N.withRefl τ).n) :=
  polytopeRows (N.withRefl τ) T z sides ++ signTableRows N τ z st

/-- Total row count of `refinedRows` (depends only on `N`). -/
def refinedNumRows (N : NormalizedConnInstance) : ℕ :=
  polytopeNumRows N + 10 * N.numEdges ^ 2

lemma refinedNumRows_pos (N : NormalizedConnInstance) : 1 ≤ refinedNumRows N := by
  unfold refinedNumRows
  have := polytopeNumRows_pos N
  omega

lemma polytopeNumRows_withRefl (N : NormalizedConnInstance) (τ : Fin N.n → Bool) :
    polytopeNumRows (N.withRefl τ) = polytopeNumRows N := by
  simp [polytopeNumRows, NormalizedConnInstance.withRefl_triPairs_length]

lemma refinedRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    (refinedRows N τ T z sides st).length = refinedNumRows N := by
  rw [refinedRows, List.length_append, polytopeRows_length, polytopeNumRows_withRefl,
    signTableRows_length, refinedNumRows]

/-- Integer-numerator representation of a polytope row, avoiding `ℚ` in downstream encoding. -/
structure IntPolytopeRow (n : ℕ) where
  a : Fin (2 * n - 1) → ℤ
  bNum : Fin n → ℤ

def intDiffDotRow (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (cζ : ℤ) : IntPolytopeRow N_τ.n where
  a := (diffDotRow N_τ z g i₁ p₁ i₂ p₂ cζ).a
  bNum := fun m =>
    (if m = i₂ then (g.conj * z i₂ * p₂).re else 0) -
    (if m = i₁ then (g.conj * z i₁ * p₁).re else 0)

def intMarginLowRow (N_τ : NormalizedConnInstance) : IntPolytopeRow N_τ.n where
  a := (marginLowRow N_τ).a
  bNum := fun _ => 0

def intMarginHighRow (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt) :
    IntPolytopeRow N_τ.n where
  a := (marginHighRow N_τ).a
  bNum := fun m => if m = ⟨0, N_τ.hn⟩ then -((z ⟨0, N_τ.hn⟩).normSq : ℤ) else 0

def intPolytopeRows (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) : List (IntPolytopeRow N_τ.n) :=
  let contactRows : List (IntPolytopeRow N_τ.n) :=
    (List.finRange (N_τ.n - 1)).flatMap fun idx =>
      let j : Fin N_τ.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin N_τ.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ intDiffDotRow N_τ z gPerp i eP.a j eC.a 0,
        intDiffDotRow N_τ z gPerp j eC.a i eP.a 0,
        intDiffDotRow N_τ z gPar j eC.a i eP.a (-1),
        intDiffDotRow N_τ z gPar i eP.b j eC.b (-1) ]
  let sepRows : List (IntPolytopeRow N_τ.n) :=
    (List.finRange N_τ.triPairs.length).flatMap fun pIdx =>
      let tp := N_τ.triPairs.get pIdx
      let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
      let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0
  contactRows ++ sepRows ++ [intMarginLowRow N_τ, intMarginHighRow N_τ z]

def intSignPairRows (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) : List (IntPolytopeRow N_τ.n) :=
  match s with
  | .zero => [intDiffDotRow N_τ z g i₁ p₁ i₂ p₂ 0, intDiffDotRow N_τ z g i₂ p₂ i₁ p₁ 0]
  | .pos  => [intDiffDotRow N_τ z g i₁ p₁ i₂ p₂ (-1), intDiffDotRow N_τ z g i₁ p₁ i₂ p₂ (-1)]
  | .neg  => [intDiffDotRow N_τ z g i₂ p₂ i₁ p₁ (-1), intDiffDotRow N_τ z g i₂ p₂ i₁ p₁ (-1)]

def intSignCellRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges)
    (α β : Fin N.numEdges) : List (IntPolytopeRow (N.withRefl τ).n) :=
  let N_τ := N.withRefl τ
  let iα : Fin N_τ.n := ownerPiece N α
  let iβ : Fin N_τ.n := ownerPiece N β
  let eα := edgeAt N τ α
  let eβ := edgeAt N τ β
  let hβ := z iβ * eβ.vec
  intSignPairRows N_τ z 1 iα eα.a iβ eβ.a (st.sx α β) ++
  intSignPairRows N_τ z GaussianInt.I iα eα.a iβ eβ.a (st.sy α β) ++
  intSignPairRows N_τ z (-GaussianInt.I * hβ) iα eα.a iβ eβ.a (st.sPerp α β) ++
  intSignPairRows N_τ z hβ iα eα.a iβ eβ.a (st.sParA α β) ++
  intSignPairRows N_τ z hβ iα eα.a iβ eβ.b (st.sParB α β)

def intSignTableRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) : List (IntPolytopeRow (N.withRefl τ).n) :=
  (List.finRange N.numEdges).flatMap fun α =>
    (List.finRange N.numEdges).flatMap fun β =>
      intSignCellRows N τ z st α β

def refinedIntRows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) : List (IntPolytopeRow (N.withRefl τ).n) :=
  intPolytopeRows (N.withRefl τ) T z sides ++ intSignTableRows N τ z st

private def toRatRow {n : ℕ} (z : Fin n → GaussianInt) (r : IntPolytopeRow n) : PolytopeRow n where
  a := r.a
  b := fun m => (r.bNum m : ℚ) / ((z m).normSq : ℚ)

private lemma toRatRow_intDiffDotRow (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (cζ : ℤ) :
    toRatRow z (intDiffDotRow N_τ z g i₁ p₁ i₂ p₂ cζ) = diffDotRow N_τ z g i₁ p₁ i₂ p₂ cζ := by
  simp only [toRatRow, intDiffDotRow, diffDotRow]
  congr 1
  funext m
  by_cases hm2 : m = i₂ <;> by_cases hm1 : m = i₁
  · subst hm2; subst hm1; simp; ring
  · subst hm2; simp [hm1]
  · subst hm1; simp [hm2]; ring
  · simp [hm2, hm1]

private lemma toRatRow_intMarginLowRow (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt) :
    toRatRow z (intMarginLowRow N_τ) = marginLowRow N_τ := by
  simp [toRatRow, intMarginLowRow, marginLowRow]

private lemma toRatRow_intMarginHighRow (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (hz0 : z ⟨0, N_τ.hn⟩ ≠ 0) :
    toRatRow z (intMarginHighRow N_τ z) = marginHighRow N_τ := by
  have hns0 : (z ⟨0, N_τ.hn⟩).normSq ≠ 0 := by
    intro h0
    apply hz0
    have hsq := (z ⟨0, N_τ.hn⟩).normSq_cast_int
    rw [h0, Nat.cast_zero] at hsq
    have hre : (z ⟨0, N_τ.hn⟩).re = 0 := by nlinarith [sq_nonneg (z ⟨0, N_τ.hn⟩).im]
    have him : (z ⟨0, N_τ.hn⟩).im = 0 := by nlinarith [sq_nonneg (z ⟨0, N_τ.hn⟩).re]
    exact GaussianInt.ext hre him
  have hns : ((z ⟨0, N_τ.hn⟩).normSq : ℚ) ≠ 0 := by exact_mod_cast hns0
  simp only [toRatRow, intMarginHighRow, marginHighRow]
  congr 1
  funext m
  split_ifs with hm
  · subst hm; push_cast; rw [neg_div, div_self hns]
  · simp

private lemma list_flatMap_congr {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma list_length_flatMap_congr {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ a ∈ l, (f a).length = (g a).length) : (l.flatMap f).length = (l.flatMap g).length := by
  rw [List.length_flatMap, List.length_flatMap, List.map_congr_left h]

private lemma refinedIntRows_map_toRatRow (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz0 : z ⟨0, (N.withRefl τ).hn⟩ ≠ 0)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    (refinedIntRows N τ T z sides st).map (toRatRow z) = refinedRows N τ T z sides st := by
  let N_τ := N.withRefl τ
  have hpoly : (intPolytopeRows N_τ T z sides).map (toRatRow z) = polytopeRows N_τ T z sides := by
    unfold intPolytopeRows polytopeRows
    dsimp only
    rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil,
      toRatRow_intMarginLowRow, toRatRow_intMarginHighRow N_τ z hz0]
    congr 1
    congr 1
    · rw [List.map_flatMap]
      apply list_flatMap_congr; intro idx _
      simp only [List.map_cons, List.map_nil]
      rw [toRatRow_intDiffDotRow, toRatRow_intDiffDotRow, toRatRow_intDiffDotRow,
        toRatRow_intDiffDotRow]
    · rw [List.map_flatMap]
      apply list_flatMap_congr; intro pIdx _
      split_ifs <;>
      · simp only [List.map_map, Function.comp_def]
        congr 1
        funext q
        exact toRatRow_intDiffDotRow _ _ _ _ _ _ _ _
  have hsign : (intSignTableRows N τ z st).map (toRatRow z) = signTableRows N τ z st := by
    unfold intSignTableRows signTableRows
    rw [List.map_flatMap]
    apply list_flatMap_congr
    intro α _
    rw [List.map_flatMap]
    apply list_flatMap_congr
    intro β _
    have hpair : ∀ (g : GaussianInt) (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
        (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt) (s : Sign3),
        (intSignPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ s).map (toRatRow z) =
          signPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ s := by
      intro g i₁ p₁ i₂ p₂ s
      cases s <;>
      · simp only [intSignPairRows, signPairRows, List.map_cons, List.map_nil]
        rw [toRatRow_intDiffDotRow]
        try rw [toRatRow_intDiffDotRow]
    unfold intSignCellRows signCellRows
    dsimp only
    rw [List.map_append, List.map_append, List.map_append, List.map_append,
      hpair, hpair, hpair, hpair, hpair]
  rw [refinedIntRows, refinedRows, List.map_append, hpoly, hsign]

private lemma intPolytopeRows_length (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) :
    (intPolytopeRows N_τ T z sides).length = polytopeNumRows N_τ := by
  unfold intPolytopeRows polytopeNumRows
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hc : ((List.finRange (N_τ.n - 1)).flatMap fun idx =>
      let j : Fin N_τ.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin N_τ.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ intDiffDotRow N_τ z gPerp i eP.a j eC.a 0,
        intDiffDotRow N_τ z gPerp j eC.a i eP.a 0,
        intDiffDotRow N_τ z gPar j eC.a i eP.a (-1),
        intDiffDotRow N_τ z gPar i eP.b j eC.b (-1) ]).length = 4 * (N_τ.n - 1) := by
    rw [List.length_flatMap]
    simp [List.map_const', mul_comm]
  have hs : ((List.finRange N_τ.triPairs.length).flatMap fun pIdx =>
      let tp := N_τ.triPairs.get pIdx
      let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
      let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length =
      3 * N_τ.triPairs.length := by
    rw [List.length_flatMap]
    have hmap : ∀ pIdx : Fin N_τ.triPairs.length,
        (let tp := N_τ.triPairs.get pIdx
         let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
         let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
         let (owner, sideIdx) := sides pIdx
         if !owner then
           let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
           (List.finRange 3).map fun q =>
             intDiffDotRow N_τ z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
         else
           let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
           (List.finRange 3).map fun q =>
             intDiffDotRow N_τ z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length = 3 := by
      intro pIdx; dsimp only; split_ifs <;> simp
    simp only [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  rw [hc, hs]

private lemma intSignPairRows_length (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) :
    (intSignPairRows N_τ z g i₁ p₁ i₂ p₂ s).length = 2 := by
  cases s <;> rfl

private lemma intSignCellRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) (α β : Fin N.numEdges) :
    (intSignCellRows N τ z st α β).length = 10 := by
  unfold intSignCellRows
  simp only [List.length_append, intSignPairRows_length]

private lemma intSignTableRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) :
    (intSignTableRows N τ z st).length = 10 * N.numEdges ^ 2 := by
  unfold intSignTableRows
  have hinner : ∀ α : Fin N.numEdges,
      ((List.finRange N.numEdges).flatMap fun β => intSignCellRows N τ z st α β).length =
        10 * N.numEdges := by
    intro α
    rw [List.length_flatMap]
    have hmap : ((List.finRange N.numEdges).map fun β => (intSignCellRows N τ z st α β).length) =
        (List.finRange N.numEdges).map (fun _ => 10) :=
      List.map_congr_left fun β _ => intSignCellRows_length N τ z st α β
    rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  rw [List.length_flatMap]
  have hmap : ((List.finRange N.numEdges).map fun α =>
        ((List.finRange N.numEdges).flatMap fun β => intSignCellRows N τ z st α β).length) =
      (List.finRange N.numEdges).map (fun _ => 10 * N.numEdges) :=
    List.map_congr_left fun α _ => hinner α
  rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

lemma refinedIntRows_length (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    (refinedIntRows N τ T z sides st).length = refinedNumRows N := by
  rw [refinedIntRows, List.length_append, intPolytopeRows_length, polytopeNumRows_withRefl,
    intSignTableRows_length, refinedNumRows]

/-- Explicit integer row-matrix entry `A_{r, k}` for `refinedRows`. -/
def refinedRowA (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1)) : ℤ :=
  ((refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a k

/-- Explicit integer right-hand numerator `B_{r, m} * |z_m|^2` for `refinedRows`. -/
def refinedRowBNum (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (r : Fin (refinedNumRows N)) (m : Fin N.n) : ℤ :=
  ((refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum m

/-- Integer matrix `A` of the refined cell polytope. -/
def refinedPolytopeA (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    Matrix (Fin (refinedNumRows N)) (Fin (2 * N.n - 1)) ℤ :=
  fun r k => ((refinedRows N τ T z sides st).get ⟨r.1, by rw [refinedRows_length]; exact r.2⟩).a k

/-- Rational matrix `B` of the refined cell polytope. -/
def refinedPolytopeB (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    Matrix (Fin (refinedNumRows N)) (Fin N.n) ℚ :=
  fun r m => ((refinedRows N τ T z sides st).get ⟨r.1, by rw [refinedRows_length]; exact r.2⟩).b m

lemma refinedRows_a_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz0 : z ⟨0, (N.withRefl τ).hn⟩ ≠ 0)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1)) :
    refinedPolytopeA N τ T z sides st r k = refinedRowA N τ T z sides st r k := by
  unfold refinedPolytopeA refinedRowA
  have hmap := refinedIntRows_map_toRatRow N τ T z hz0 sides st
  have hlen : (refinedIntRows N τ T z sides st).length = refinedNumRows N :=
    refinedIntRows_length N τ T z sides st
  have hget : ((refinedIntRows N τ T z sides st).map (toRatRow z))[r.1]'(by
        rw [List.length_map, hlen]; exact r.2) =
      toRatRow z ((refinedIntRows N τ T z sides st)[r.1]'(by rw [hlen]; exact r.2)) :=
    List.getElem_map _
  have hget2 : ((refinedIntRows N τ T z sides st).map (toRatRow z))[r.1]'(by
        rw [List.length_map, hlen]; exact r.2) =
      (refinedRows N τ T z sides st)[r.1]'(by rw [refinedRows_length]; exact r.2) := by
    congr 1
  simp only [List.get_eq_getElem] at hget ⊢
  rw [← hget2, hget]
  rfl

lemma refinedRows_b_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz0 : z ⟨0, (N.withRefl τ).hn⟩ ≠ 0)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (r : Fin (refinedNumRows N)) (m : Fin N.n) :
    refinedPolytopeB N τ T z sides st r m =
      (refinedRowBNum N τ T z sides st r m : ℚ) / ((z m).normSq : ℚ) := by
  unfold refinedPolytopeB refinedRowBNum
  have hmap := refinedIntRows_map_toRatRow N τ T z hz0 sides st
  have hlen : (refinedIntRows N τ T z sides st).length = refinedNumRows N :=
    refinedIntRows_length N τ T z sides st
  have hget : ((refinedIntRows N τ T z sides st).map (toRatRow z))[r.1]'(by
        rw [List.length_map, hlen]; exact r.2) =
      toRatRow z ((refinedIntRows N τ T z sides st)[r.1]'(by rw [hlen]; exact r.2)) :=
    List.getElem_map _
  have hget2 : ((refinedIntRows N τ T z sides st).map (toRatRow z))[r.1]'(by
        rw [List.length_map, hlen]; exact r.2) =
      (refinedRows N τ T z sides st)[r.1]'(by rw [refinedRows_length]; exact r.2) := by
    congr 1
  simp only [List.get_eq_getElem] at hget ⊢
  rw [← hget2, hget]
  rfl

/-- Refined cell polytope `Q_st = {x ∈ ℝ^{2n-1} : A_st x ≥ B_st μ}`. -/
def RefinedPolytope (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    Set (Fin (2 * N.n - 1) → ℝ) :=
  {x | ∀ r : Fin (refinedNumRows N),
    ((refinedPolytopeB N τ T z sides st).map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z) r ≤
    ((refinedPolytopeA N τ T z sides st).map (Int.cast (R := ℝ))).mulVec x r}

lemma mem_refinedPolytope_iff_rows (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (x : Fin (2 * N.n - 1) → ℝ) :
    x ∈ RefinedPolytope N τ T z sides st ↔
      ∀ row ∈ refinedRows N τ T z sides st,
        0 ≤ (∑ k : Fin (2 * N.n - 1), (row.a k : ℝ) * x k) -
            (∑ m : Fin N.n, (row.b m : ℝ) * ‖(z m).toComplex‖) := by
  constructor
  · intro hx row hrow
    rcases List.mem_iff_get.mp hrow with ⟨idx, rfl⟩
    have hr := hx ⟨idx.1, by rw [← refinedRows_length N τ T z sides st]; exact idx.2⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hr
    have heqA : (∑ k : Fin (2 * N.n - 1),
          (refinedPolytopeA N τ T z sides st ⟨idx.1, by rw [← refinedRows_length N τ T z sides st]; exact idx.2⟩ k : ℝ) * x k) =
        ∑ k : Fin (2 * N.n - 1), ((refinedRows N τ T z sides st).get idx).a k * x k := rfl
    have heqB : (∑ m : Fin N.n,
          ((refinedPolytopeB N τ T z sides st ⟨idx.1, by rw [← refinedRows_length N τ T z sides st]; exact idx.2⟩ m : ℚ) : ℝ) *
            ContactTree.muVec z m) =
        ∑ m : Fin N.n, (((refinedRows N τ T z sides st).get idx).b m : ℝ) * ‖(z m).toComplex‖ := rfl
    linarith
  · intro h r
    have hrow := h _ (List.get_mem _ ⟨r.1, by rw [refinedRows_length]; exact r.2⟩)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have heqA : (∑ k : Fin (2 * N.n - 1), (refinedPolytopeA N τ T z sides st r k : ℝ) * x k) =
        ∑ k : Fin (2 * N.n - 1), ((refinedRows N τ T z sides st).get ⟨r.1, by rw [refinedRows_length]; exact r.2⟩).a k * x k := rfl
    have heqB : (∑ m : Fin N.n, ((refinedPolytopeB N τ T z sides st r m : ℚ) : ℝ) * ContactTree.muVec z m) =
        ∑ m : Fin N.n, (((refinedRows N τ T z sides st).get ⟨r.1, by rw [refinedRows_length]; exact r.2⟩).b m : ℝ) * ‖(z m).toComplex‖ := rfl
    linarith

lemma refinedPolytope_subset_translationPolytope (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    RefinedPolytope N τ T z sides st ⊆ TranslationPolytope (N.withRefl τ) T z sides := by
  intro x hx
  rw [mem_refinedPolytope_iff_rows] at hx
  exact (mem_translationPolytope_iff_rows (N.withRefl τ) T z sides x).mpr
    fun row hrow => hx row (by unfold refinedRows; exact List.mem_append.mpr (Or.inl hrow))

/-- Match between a `Sign3` tag and a real value. -/
def SignMatches (s : Sign3) (v : ℝ) : Prop :=
  match s with
  | .neg  => v < 0
  | .zero => v = 0
  | .pos  => 0 < v

private lemma signPairRows_eval_iff (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (hz : ∀ m, z m ≠ 0) (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) (x : Fin (2 * N_τ.n - 1) → ℝ)
    (hζ : 0 < vecToZeta N_τ x) :
    (∀ row ∈ signPairRows N_τ z g i₁ p₁ i₂ p₂ s,
      0 ≤ (∑ k : Fin (2 * N_τ.n - 1), (row.a k : ℝ) * x k) -
          (∑ m : Fin N_τ.n, (row.b m : ℝ) * ‖(z m).toComplex‖)) →
      SignMatches s (cdot g.toComplex (placePt (vecToTrans N_τ x i₁) (z i₁).unitRot p₁) -
                     cdot g.toComplex (placePt (vecToTrans N_τ x i₂) (z i₂).unitRot p₂)) := by
  intro hrows
  cases s with
  | zero =>
    have h1 := hrows (diffDotRow N_τ z g i₁ p₁ i₂ p₂ 0) (by simp [signPairRows])
    have h2 := hrows (diffDotRow N_τ z g i₂ p₂ i₁ p₁ 0) (by simp [signPairRows])
    rw [diffDotRow_eval N_τ z hz g i₁ p₁ i₂ p₂ 0 x] at h1
    rw [diffDotRow_eval N_τ z hz g i₂ p₂ i₁ p₁ 0 x] at h2
    push_cast at h1 h2
    simp only [SignMatches]
    linarith
  | pos =>
    have h1 := hrows (diffDotRow N_τ z g i₁ p₁ i₂ p₂ (-1)) (by simp [signPairRows])
    rw [diffDotRow_eval N_τ z hz g i₁ p₁ i₂ p₂ (-1) x] at h1
    push_cast at h1
    simp only [SignMatches]
    linarith
  | neg =>
    have h1 := hrows (diffDotRow N_τ z g i₂ p₂ i₁ p₁ (-1)) (by simp [signPairRows])
    rw [diffDotRow_eval N_τ z hz g i₂ p₂ i₁ p₁ (-1) x] at h1
    push_cast at h1
    simp only [SignMatches]
    linarith

/-- Placed starting point `p_α` of global edge `α` under `(t, z)`. -/
noncomputable def placedVert {N : NormalizedConnInstance} (τ : Fin N.n → Bool)
    (t : Fin N.n → ℂ) (z : Fin N.n → GaussianInt) (α : Fin N.numEdges) : ℂ :=
  placePt (t (ownerPiece N α)) ((z (ownerPiece N α)).unitRot) (edgeAt N τ α).a

/-- Placed ending point `b_β` of global edge `β` under `(t, z)`. -/
noncomputable def placedEdgeEnd {N : NormalizedConnInstance} (τ : Fin N.n → Bool)
    (t : Fin N.n → ℂ) (z : Fin N.n → GaussianInt) (β : Fin N.numEdges) : ℂ :=
  placePt (t (ownerPiece N β)) ((z (ownerPiece N β)).unitRot) (edgeAt N τ β).b

/-- Placement `(t, z)` realizes sign table `st` for all `α, β : Fin N.numEdges`. -/
def RealizesSignTable (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (t : Fin N.n → ℂ) (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges) : Prop :=
  ∀ α β : Fin N.numEdges,
    let pα := placedVert τ t z α
    let aβ := placedVert τ t z β
    let bβ := placedEdgeEnd τ t z β
    let hβ := z (ownerPiece N β) * (edgeAt N τ β).vec
    SignMatches (st.sx α β) (cdot (1 : GaussianInt).toComplex pα - cdot (1 : GaussianInt).toComplex aβ) ∧
    SignMatches (st.sy α β) (cdot GaussianInt.I.toComplex pα - cdot GaussianInt.I.toComplex aβ) ∧
    SignMatches (st.sPerp α β) (cdot (-GaussianInt.I * hβ).toComplex pα - cdot (-GaussianInt.I * hβ).toComplex aβ) ∧
    SignMatches (st.sParA α β) (cdot hβ.toComplex pα - cdot hβ.toComplex aβ) ∧
    SignMatches (st.sParB α β) (cdot hβ.toComplex pα - cdot hβ.toComplex bβ)

lemma realizesSignTable_of_mem_refinedPolytope (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin N.n → GaussianInt) (hz : ∀ m, z m ≠ 0)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    {x : Fin (2 * N.n - 1) → ℝ} (hx : x ∈ RefinedPolytope N τ T z sides st)
    (hζ : 0 < vecToZeta (N.withRefl τ) x) :
    RealizesSignTable N τ (vecToTrans (N.withRefl τ) x) z st := by
  rw [mem_refinedPolytope_iff_rows] at hx
  intro α β
  have hsign : ∀ row ∈ signTableRows N τ z st,
      0 ≤ (∑ k : Fin (2 * N.n - 1), (row.a k : ℝ) * x k) -
          (∑ m : Fin N.n, (row.b m : ℝ) * ‖(z m).toComplex‖) :=
    fun row hrow => hx row (by unfold refinedRows; exact List.mem_append.mpr (Or.inr hrow))
  have hcell : ∀ row ∈ signCellRows N τ z st α β,
      0 ≤ (∑ k : Fin (2 * N.n - 1), (row.a k : ℝ) * x k) -
          (∑ m : Fin N.n, (row.b m : ℝ) * ‖(z m).toComplex‖) := fun row hrow =>
    hsign row (by
      unfold signTableRows
      exact List.mem_flatMap.mpr ⟨α, List.mem_finRange α,
        List.mem_flatMap.mpr ⟨β, List.mem_finRange β, hrow⟩⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine signPairRows_eval_iff (N.withRefl τ) z hz _ _ _ _ _ (st.sx α β) x hζ fun row hr =>
      hcell row (by
        unfold signCellRows
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hr))))))))
  · refine signPairRows_eval_iff (N.withRefl τ) z hz _ _ _ _ _ (st.sy α β) x hζ fun row hr =>
      hcell row (by
        unfold signCellRows
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr))))))))
  · refine signPairRows_eval_iff (N.withRefl τ) z hz _ _ _ _ _ (st.sPerp α β) x hζ fun row hr =>
      hcell row (by
        unfold signCellRows
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr hr))))))
  · refine signPairRows_eval_iff (N.withRefl τ) z hz _ _ _ _ _ (st.sParA α β) x hζ fun row hr =>
      hcell row (by
        unfold signCellRows
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr))))
  · refine signPairRows_eval_iff (N.withRefl τ) z hz _ _ _ _ _ (st.sParB α β) x hζ fun row hr =>
      hcell row (by
        unfold signCellRows
        exact List.mem_append.mpr (Or.inr hr))

/-- Canonical `Sign3` tag of a real number. -/
noncomputable def sign3OfReal (v : ℝ) : Sign3 :=
  if 0 < v then .pos else if v < 0 then .neg else .zero

lemma signMatches_sign3OfReal (v : ℝ) : SignMatches (sign3OfReal v) v := by
  unfold sign3OfReal SignMatches
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · linarith

/-- Given any feasible point `x ∈ TranslationPolytope` with `ζ > 0`, there exists a sign table `st`
and a point `x' ∈ RefinedPolytope` with the **same translations** `t` and positive margin `ζ' > 0`. -/
lemma exists_signTable_refinedPolytope (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz0 : z ⟨0, (N.withRefl τ).hn⟩ = 1) (hz : ∀ m, z m ≠ 0)
    (sides : ChoiceOfSides (N.withRefl τ))
    {x : Fin (2 * N.n - 1) → ℝ} (hx : x ∈ TranslationPolytope (N.withRefl τ) T z sides)
    (hζ : 0 < vecToZeta (N.withRefl τ) x) :
    ∃ (st : SignTable N.numEdges) (x' : Fin (2 * N.n - 1) → ℝ),
      x' ∈ RefinedPolytope N τ T z sides st ∧
      0 < vecToZeta (N.withRefl τ) x' ∧
      vecToTrans (N.withRefl τ) x' = vecToTrans (N.withRefl τ) x := by
  classical
  let t := vecToTrans (N.withRefl τ) x
  let dX (α β : Fin N.numEdges) : ℝ :=
    cdot (1 : GaussianInt).toComplex (placedVert τ t z α) -
    cdot (1 : GaussianInt).toComplex (placedVert τ t z β)
  let dY (α β : Fin N.numEdges) : ℝ :=
    cdot GaussianInt.I.toComplex (placedVert τ t z α) -
    cdot GaussianInt.I.toComplex (placedVert τ t z β)
  let dPerp (α β : Fin N.numEdges) : ℝ :=
    let hβ := z (ownerPiece N β) * (edgeAt N τ β).vec
    cdot (-GaussianInt.I * hβ).toComplex (placedVert τ t z α) -
    cdot (-GaussianInt.I * hβ).toComplex (placedVert τ t z β)
  let dParA (α β : Fin N.numEdges) : ℝ :=
    let hβ := z (ownerPiece N β) * (edgeAt N τ β).vec
    cdot hβ.toComplex (placedVert τ t z α) -
    cdot hβ.toComplex (placedVert τ t z β)
  let dParB (α β : Fin N.numEdges) : ℝ :=
    let hβ := z (ownerPiece N β) * (edgeAt N τ β).vec
    cdot hβ.toComplex (placedVert τ t z α) -
    cdot hβ.toComplex (placedEdgeEnd τ t z β)
  let st : SignTable N.numEdges :=
    { sx := fun α β => sign3OfReal (dX α β)
      sy := fun α β => sign3OfReal (dY α β)
      sPerp := fun α β => sign3OfReal (dPerp α β)
      sParA := fun α β => sign3OfReal (dParA α β)
      sParB := fun α β => sign3OfReal (dParB α β) }
  let allVals : Finset ℝ :=
    (Finset.univ : Finset (Fin N.numEdges × Fin N.numEdges)).biUnion fun p =>
      {dX p.1 p.2, dY p.1 p.2, dPerp p.1 p.2, dParA p.1 p.2, dParB p.1 p.2}
  let posMags : Finset ℝ := (allVals.filter (fun v => v ≠ 0)).image abs
  let ζ' : ℝ := if hne : posMags.Nonempty then min (vecToZeta (N.withRefl τ) x) (posMags.inf' hne id)
                else vecToZeta (N.withRefl τ) x
  have hζ'_pos : 0 < ζ' := by
    dsimp only [ζ']
    split_ifs with hne
    · refine lt_min hζ ((Finset.lt_inf'_iff _).mpr ?_)
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
      exact abs_pos.mpr (Finset.mem_filter.mp hv).2
    · exact hζ
  have hζ'_le : ζ' ≤ vecToZeta (N.withRefl τ) x := by
    dsimp only [ζ']
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hζ'_le_mag : ∀ v ∈ allVals, v ≠ 0 → ζ' ≤ |v| := by
    intro v hv hne0
    have hmem : |v| ∈ posMags := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hne0⟩, rfl⟩
    have hne : posMags.Nonempty := ⟨|v|, hmem⟩
    dsimp only [ζ']
    rw [dif_pos hne]
    exact le_trans (min_le_right _ _) (Finset.inf'_le id hmem)
  have ht0 : t ⟨0, (N.withRefl τ).hn⟩ = 0 := by
    simp [t, vecToTrans]
  let x' := transZetaToVec (N.withRefl τ) t ζ'
  have hx'_trans : vecToTrans (N.withRefl τ) x' = t :=
    funext (vecToTrans_transZetaToVec (N.withRefl τ) t ht0 ζ')
  have hx'_zeta : vecToZeta (N.withRefl τ) x' = ζ' := vecToZeta_transZetaToVec (N.withRefl τ) t ζ'
  refine ⟨st, x', ?_, by rw [hx'_zeta]; exact hζ'_pos, hx'_trans⟩
  rw [mem_refinedPolytope_iff_rows]
  -- Evaluate `polytopeRows` at `x'` by shrinking `ζ` from `x` to `ζ'`.
  have hx_poly : ∀ row ∈ polytopeRows (N.withRefl τ) T z sides,
      0 ≤ (∑ k : Fin (2 * (N.withRefl τ).n - 1), (row.a k : ℝ) * x k) -
          (∑ m : Fin (N.withRefl τ).n, (row.b m : ℝ) * ‖(z m).toComplex‖) :=
    (mem_translationPolytope_iff_rows (N.withRefl τ) T z sides x).mp hx
  have hx'_zeta_eval : ∀ (g : GaussianInt) (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
      (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt) (cζ : ℤ),
      (∑ k : Fin (2 * (N.withRefl τ).n - 1), ((diffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).a k : ℝ) * x' k) -
      (∑ m : Fin (N.withRefl τ).n, ((diffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).b m : ℝ) * ‖(z m).toComplex‖) =
      (∑ k : Fin (2 * (N.withRefl τ).n - 1), ((diffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).a k : ℝ) * x k) -
      (∑ m : Fin (N.withRefl τ).n, ((diffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).b m : ℝ) * ‖(z m).toComplex‖) +
      (cζ : ℝ) * (ζ' - vecToZeta (N.withRefl τ) x) := by
    intro g i₁ p₁ i₂ p₂ cζ
    rw [diffDotRow_eval (N.withRefl τ) z hz g i₁ p₁ i₂ p₂ cζ x',
        diffDotRow_eval (N.withRefl τ) z hz g i₁ p₁ i₂ p₂ cζ x, hx'_trans, hx'_zeta]
    ring
  intro row hrow
  change 0 ≤ (∑ k : Fin (2 * (N.withRefl τ).n - 1), (row.a k : ℝ) * x' k) -
      (∑ m : Fin (N.withRefl τ).n, (row.b m : ℝ) * ‖(z m).toComplex‖)
  unfold refinedRows at hrow
  rcases List.mem_append.mp hrow with hpoly | hsign
  · -- Row from `polytopeRows`
    unfold polytopeRows at hpoly
    rcases List.mem_append.mp hpoly with hcs | hmarg
    · rcases List.mem_append.mp hcs with hcont | hsep
      · rcases List.mem_flatMap.mp hcont with ⟨idx, _, hrow_c⟩
        have h := hx_poly row (by
          unfold polytopeRows
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, hrow_c⟩)))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow_c
        rcases hrow_c with rfl | rfl | rfl | rfl
        · rw [hx'_zeta_eval]; push_cast; linarith
        · rw [hx'_zeta_eval]; push_cast; linarith
        · rw [hx'_zeta_eval]; push_cast; linarith
        · rw [hx'_zeta_eval]; push_cast; linarith
      · rcases List.mem_flatMap.mp hsep with ⟨pIdx, _, hrow_s⟩
        have h := hx_poly row (by
          unfold polytopeRows
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_flatMap.mpr ⟨pIdx, List.mem_finRange pIdx, hrow_s⟩)))))
        dsimp only at hrow_s
        split_ifs at hrow_s
        · rcases List.mem_map.mp hrow_s with ⟨q, _, rfl⟩
          rw [hx'_zeta_eval]; push_cast at *; linarith
        · rcases List.mem_map.mp hrow_s with ⟨q, _, rfl⟩
          rw [hx'_zeta_eval]; push_cast at *; linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmarg
      rcases hmarg with rfl | rfl
      · rw [marginLowRow_eval (N.withRefl τ) z x', hx'_zeta]
        exact le_of_lt hζ'_pos
      · rw [marginHighRow_eval (N.withRefl τ) z hz0 x', hx'_zeta]
        have h := hx_poly (marginHighRow (N.withRefl τ)) (by
          unfold polytopeRows
          exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
        rw [marginHighRow_eval (N.withRefl τ) z hz0 x] at h
        linarith
  · -- Row from `signTableRows`
    unfold signTableRows at hsign
    rcases List.mem_flatMap.mp hsign with ⟨α, _, hsignβ⟩
    rcases List.mem_flatMap.mp hsignβ with ⟨β, _, hrow_pair⟩
    unfold signCellRows at hrow_pair
    have hp_all : ∀ (v : ℝ) (g : GaussianInt) (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
        (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt),
        v = cdot g.toComplex (placePt (t i₁) (z i₁).unitRot p₁) -
            cdot g.toComplex (placePt (t i₂) (z i₂).unitRot p₂) →
        v ∈ allVals →
        ∀ row ∈ signPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ (sign3OfReal v),
          0 ≤ (∑ k : Fin (2 * (N.withRefl τ).n - 1), (row.a k : ℝ) * x' k) -
              (∑ m : Fin (N.withRefl τ).n, (row.b m : ℝ) * ‖(z m).toComplex‖) := by
      intro v g i₁ p₁ i₂ p₂ hv hv_mem row hr
      dsimp only [sign3OfReal] at hr
      split_ifs at hr with hpos hneg
      · simp only [signPairRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
        · rw [diffDotRow_eval (N.withRefl τ) z hz g i₁ p₁ i₂ p₂ (-1) x', hx'_trans, hx'_zeta, ← hv]
          have hmag := hζ'_le_mag v hv_mem (ne_of_gt hpos)
          rw [abs_of_pos hpos] at hmag
          push_cast; linarith
      · simp only [signPairRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
        · rw [diffDotRow_eval (N.withRefl τ) z hz g i₂ p₂ i₁ p₁ (-1) x', hx'_trans, hx'_zeta]
          have hv_neg : cdot g.toComplex (placePt (t i₂) (z i₂).unitRot p₂) -
              cdot g.toComplex (placePt (t i₁) (z i₁).unitRot p₁) = -v := by linarith
          rw [hv_neg]
          have hmag := hζ'_le_mag v hv_mem (ne_of_lt hneg)
          rw [abs_of_neg hneg] at hmag
          push_cast; linarith
      · have hv0 : v = 0 := by linarith
        simp only [signPairRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [diffDotRow_eval (N.withRefl τ) z hz g i₁ p₁ i₂ p₂ 0 x', hx'_trans, hx'_zeta, ← hv, hv0]
          simp
        · rw [diffDotRow_eval (N.withRefl τ) z hz g i₂ p₂ i₁ p₁ 0 x', hx'_trans, hx'_zeta]
          have hv_neg : cdot g.toComplex (placePt (t i₂) (z i₂).unitRot p₂) -
              cdot g.toComplex (placePt (t i₁) (z i₁).unitRot p₁) = -v := by linarith
          rw [hv_neg, hv0]; simp
    have hm_in : ∀ {v : ℝ}, v ∈ ({dX α β, dY α β, dPerp α β, dParA α β, dParB α β} : Finset ℝ) →
        v ∈ allVals := fun hv =>
      Finset.mem_biUnion.mpr ⟨(α, β), Finset.mem_univ _, hv⟩
    simp only [List.mem_append] at hrow_pair
    rcases hrow_pair with (((h1 | h2) | h3) | h4) | h5
    · exact hp_all (dX α β) _ _ _ _ _ rfl (hm_in (by simp)) row h1
    · exact hp_all (dY α β) _ _ _ _ _ rfl (hm_in (by simp)) row h2
    · exact hp_all (dPerp α β) _ _ _ _ _ rfl (hm_in (by simp)) row h3
    · exact hp_all (dParA α β) _ _ _ _ _ rfl (hm_in (by simp)) row h4
    · exact hp_all (dParB α β) _ _ _ _ _ rfl (hm_in (by simp)) row h5

/-! ### Combinatorial Exposed-Cycle Verification from `SignTable` -/

/-- Decidable check that global edges `α` and `γ` map to the same placed point. -/
def samePt {M : ℕ} (st : SignTable M) (α γ : Fin M) : Bool :=
  (st.sx α γ == .zero) && (st.sy α γ == .zero)

/-- Decidable check that `p_α` lies on closed segment `a_β b_β`. -/
def onEdgeSigma {M : ℕ} (st : SignTable M) (α β : Fin M) : Bool :=
  (st.sPerp α β == .zero) && (st.sParA α β != .neg) && (st.sParB α β != .pos)

/-- Decidable check that collinear point `p_γ` lies strictly between `p_α` and `p_δ`. -/
def betweenSigma {M : ℕ} (st : SignTable M) (α γ δ : Fin M) : Bool :=
  ((st.sx α γ == .neg) && (st.sx γ δ == .neg)) ||
  ((st.sx α γ == .pos) && (st.sx γ δ == .pos)) ||
  ((st.sx α γ == .zero) && (st.sx γ δ == .zero) &&
    (((st.sy α γ == .neg) && (st.sy γ δ == .neg)) ||
     ((st.sy α γ == .pos) && (st.sy γ δ == .pos))))

/-- Decidable check that `(p_α, p_δ)` is an elementary sub-segment of global edge `β`. -/
def onEdgeElemSigma (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (α δ β : Fin N.numEdges) : Bool :=
  !samePt st α δ &&
  onEdgeSigma st α β &&
  onEdgeSigma st δ β &&
  (List.finRange N.numEdges).all fun γ => !(onEdgeSigma st γ β && betweenSigma st α γ δ)

/-- Decidable check that `(p_α, p_δ)` is an elementary sub-segment on some edge of piece `i`. -/
def onPieceElemSigma (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (α δ : Fin N.numEdges) (i : Fin N.n) : Bool :=
  (List.finRange N.numEdges).any fun β => (ownerPiece N β == i) && onEdgeElemSigma N st α δ β

/-- Decidable check that `(p_α, p_δ)` is an exposed elementary segment (`ElemCount = 1`). -/
def exposedElemSigma (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (α δ : Fin N.numEdges) : Bool :=
  ((List.finRange N.n).countP fun i => onPieceElemSigma N st α δ i) == 1

/-- Decidable check that the first `L` vertices `p_{cyc 0}, ..., p_{cyc (L-1)}` form a simple
cycle covering every exposed elementary segment. -/
def validExposedCycle (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges) : Bool :=
  decide (3 ≤ L) &&
  decide (L ≤ N.numEdges) &&
  (List.finRange N.numEdges).all (fun k₁ =>
    (List.finRange N.numEdges).all (fun k₂ =>
      if k₁.1 < L ∧ k₂.1 < L ∧ k₁.1 ≠ k₂.1 then !samePt st (cyc k₁) (cyc k₂) else true)) &&
  (List.finRange N.numEdges).all (fun k =>
    if k.1 < L then
      if hL0 : 0 < L then
        if hLN : L ≤ N.numEdges then
          let kNext : Fin N.numEdges :=
            ⟨(k.1 + 1) % L, lt_of_lt_of_le (Nat.mod_lt _ hL0) hLN⟩
          exposedElemSigma N st (cyc k) (cyc kNext)
        else false
      else false
    else true) &&
  (List.finRange N.numEdges).all (fun α =>
    (List.finRange N.numEdges).all (fun δ =>
      if exposedElemSigma N st α δ then
        (List.finRange N.numEdges).any (fun k =>
          if k.1 < L then
            if hL0 : 0 < L then
              if hLN : L ≤ N.numEdges then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % L, lt_of_lt_of_le (Nat.mod_lt _ hL0) hLN⟩
                (samePt st α (cyc k) && samePt st δ (cyc kNext)) ||
                (samePt st δ (cyc k) && samePt st α (cyc kNext))
              else false
            else false
          else false)
      else true))

private lemma complexToPlane_add (a b : ℂ) :
    complexToPlane (a + b) = complexToPlane a + complexToPlane b := by
  ext i; fin_cases i <;> simp [complexToPlane]

private lemma complexToPlane_sub (a b : ℂ) :
    complexToPlane (a - b) = complexToPlane a - complexToPlane b := by
  ext i; fin_cases i <;> simp [complexToPlane]

private lemma complexToPlane_smul (r : ℝ) (a : ℂ) :
    complexToPlane ((r : ℂ) * a) = r • complexToPlane a := by
  ext i; fin_cases i <;> simp [complexToPlane]

private lemma mem_segment_complexToPlane_iff (x a b : ℂ) :
    complexToPlane x ∈ segment ℝ (complexToPlane a) (complexToPlane b) ↔
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ x = a + (u : ℂ) * (b - a) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, hu⟩
    refine ⟨u, hu0, hu1, ?_⟩
    apply complexToPlane_injective
    rw [complexToPlane_add, complexToPlane_smul, complexToPlane_sub, ← hu]
    ext i; fin_cases i <;> simp <;> ring
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
    rw [complexToPlane_add, complexToPlane_smul, complexToPlane_sub]
    ext i; fin_cases i <;> simp <;> ring

private lemma mem_openSegment_complexToPlane_iff (x a b : ℂ) :
    complexToPlane x ∈ openSegment ℝ (complexToPlane a) (complexToPlane b) ↔
      ∃ u : ℝ, 0 < u ∧ u < 1 ∧ x = a + (u : ℂ) * (b - a) := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, hu⟩
    refine ⟨u, hu0, hu1, ?_⟩
    apply complexToPlane_injective
    rw [complexToPlane_add, complexToPlane_smul, complexToPlane_sub, ← hu]
    ext i; fin_cases i <;> simp <;> ring
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
    rw [complexToPlane_add, complexToPlane_smul, complexToPlane_sub]
    ext i; fin_cases i <;> simp <;> ring

private lemma signMatches_eq_zero_iff {s : Sign3} {v : ℝ} (hs : SignMatches s v) :
    s = .zero ↔ v = 0 := by
  cases s with
  | neg => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩
  | zero => exact ⟨fun _ => hs, fun _ => rfl⟩
  | pos => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩

private lemma signMatches_ne_neg_iff {s : Sign3} {v : ℝ} (hs : SignMatches s v) :
    s ≠ .neg ↔ 0 ≤ v := by
  cases s with
  | neg => exact ⟨fun h => False.elim (h rfl), fun h => by simp [SignMatches] at hs; linarith⟩
  | zero => exact ⟨fun _ => by simp [SignMatches] at hs; linarith, (by intro _ h; cases h)⟩
  | pos => exact ⟨fun _ => by simp [SignMatches] at hs; linarith, (by intro _ h; cases h)⟩

private lemma signMatches_ne_pos_iff {s : Sign3} {v : ℝ} (hs : SignMatches s v) :
    s ≠ .pos ↔ v ≤ 0 := by
  cases s with
  | neg => exact ⟨fun _ => by simp [SignMatches] at hs; linarith, (by intro _ h; cases h)⟩
  | zero => exact ⟨fun _ => by simp [SignMatches] at hs; linarith, (by intro _ h; cases h)⟩
  | pos => exact ⟨fun h => False.elim (h rfl), fun h => by simp [SignMatches] at hs; linarith⟩

private lemma signMatches_eq_pos_iff {s : Sign3} {v : ℝ} (hs : SignMatches s v) :
    s = .pos ↔ 0 < v := by
  cases s with
  | neg => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩
  | zero => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩
  | pos => exact ⟨fun _ => hs, fun _ => rfl⟩

private lemma signMatches_eq_neg_iff {s : Sign3} {v : ℝ} (hs : SignMatches s v) :
    s = .neg ↔ v < 0 := by
  cases s with
  | neg => exact ⟨fun _ => hs, fun _ => rfl⟩
  | zero => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩
  | pos => exact ⟨(by intro h; cases h), fun h => by simp [SignMatches] at hs; linarith⟩

lemma samePt_iff {N : NormalizedConnInstance} {τ : Fin N.n → Bool}
    {t : Fin N.n → ℂ} {z : Fin N.n → GaussianInt} {st : SignTable N.numEdges}
    (hst : RealizesSignTable N τ t z st) (α γ : Fin N.numEdges) :
    samePt st α γ = true ↔
      complexToPlane (placedVert τ t z α) = complexToPlane (placedVert τ t z γ) := by
  have hx := (signMatches_eq_zero_iff (hst α γ).1)
  have hy := (signMatches_eq_zero_iff (hst α γ).2.1)
  simp only [samePt, Bool.and_eq_true, beq_iff_eq, complexToPlane_injective.eq_iff]
  rw [hx, hy]
  simp only [cdot, GaussianInt.toComplex_one, GaussianInt.toComplex_I,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_mul, zero_mul, add_zero, zero_add]
  constructor
  · rintro ⟨hre, him⟩
    exact Complex.ext (by linarith) (by linarith)
  · intro h
    rw [h]
    exact ⟨sub_self _, sub_self _⟩

lemma onEdgeSigma_iff {N : NormalizedConnInstance} {τ : Fin N.n → Bool}
    {t : Fin N.n → ℂ} {z : Fin N.n → GaussianInt} (hz : ∀ m, z m ≠ 0)
    {st : SignTable N.numEdges} (hst : RealizesSignTable N τ t z st) (α β : Fin N.numEdges) :
    onEdgeSigma st α β = true ↔
      complexToPlane (placedVert τ t z α) ∈
        segment ℝ (complexToPlane (placedVert τ t z β)) (complexToPlane (placedEdgeEnd τ t z β)) := by
  let p := placedVert τ t z α
  let a := placedVert τ t z β
  let b := placedEdgeEnd τ t z β
  let iβ := ownerPiece N β
  let eβ := edgeAt N τ β
  let d : ℂ := b - a
  have hd_eq : d = (z iβ).unitRot * eβ.vec.toComplex := by
    simp only [d, b, a, placedEdgeEnd, placedVert, placePt, IntEdge.vec, GaussianInt.toComplex_sub]
    ring
  have hd_ne : d ≠ 0 := by
    rw [hd_eq]
    apply mul_ne_zero
    · intro h0
      have := GaussianInt.norm_unitRot (z iβ) (hz iβ)
      rw [h0, norm_zero] at this
      norm_num at this
    · exact fun h => by
        have hpos := GaussianInt.norm_toComplex_pos _ eβ.vec_ne_zero
        rw [h, norm_zero] at hpos
        exact lt_irrefl 0 hpos
  have hd_normSq_pos : 0 < d.re ^ 2 + d.im ^ 2 := by
    by_cases hre : d.re = 0
    · have him : d.im ≠ 0 := fun him => hd_ne (Complex.ext hre him)
      have : 0 < d.im ^ 2 := sq_pos_of_ne_zero him
      positivity
    · have : 0 < d.re ^ 2 := sq_pos_of_ne_zero hre
      positivity
  let c : ℝ := ‖(z iβ).toComplex‖
  have hc_pos : 0 < c := GaussianInt.norm_toComplex_pos (z iβ) (hz iβ)
  have hβ_eq : (z iβ * eβ.vec).toComplex = (c : ℂ) * d := by
    rw [hd_eq, GaussianInt.toComplex_mul, GaussianInt.unitRot]
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    dsimp only [c] at hc_ne ⊢
    rw [mul_comm ((z iβ).toComplex / (c : ℂ)) eβ.vec.toComplex, ← mul_assoc,
      mul_comm (c : ℂ) eβ.vec.toComplex, mul_assoc, mul_div_cancel₀ _ hc_ne]
    ring
  have hPerp_eq : cdot (-GaussianInt.I * (z iβ * eβ.vec)).toComplex p -
        cdot (-GaussianInt.I * (z iβ * eβ.vec)).toComplex a =
      c * (d.im * (p - a).re - d.re * (p - a).im) := by
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_neg, GaussianInt.toComplex_I, hβ_eq]
    simp only [cdot]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hParA_eq : cdot (z iβ * eβ.vec).toComplex p - cdot (z iβ * eβ.vec).toComplex a =
      c * (d.re * (p - a).re + d.im * (p - a).im) := by
    rw [hβ_eq]
    simp only [cdot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hParB_eq : cdot (z iβ * eβ.vec).toComplex p - cdot (z iβ * eβ.vec).toComplex b =
      c * (d.re * (p - b).re + d.im * (p - b).im) := by
    rw [hβ_eq]
    simp only [cdot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hS := hst α β
  have hp1 := signMatches_eq_zero_iff hS.2.2.1
  have hp2 := signMatches_ne_neg_iff hS.2.2.2.1
  have hp3 := signMatches_ne_pos_iff hS.2.2.2.2
  simp only [onEdgeSigma, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  rw [hp1, hp2, hp3, mem_segment_complexToPlane_iff]
  dsimp only [p, a, b, d] at hPerp_eq hParA_eq hParB_eq ⊢
  rw [hPerp_eq, hParA_eq, hParB_eq]
  constructor
  · rintro ⟨⟨hperp, hparA⟩, hparB⟩
    have hperp0 : d.im * (p - a).re - d.re * (p - a).im = 0 :=
      (mul_eq_zero.mp hperp).resolve_left (ne_of_gt hc_pos)
    have hparA0 : 0 ≤ d.re * (p - a).re + d.im * (p - a).im :=
      nonneg_of_mul_nonneg_right hparA hc_pos
    have hparB0 : d.re * (p - b).re + d.im * (p - b).im ≤ 0 := by
      by_contra hlt
      have hlt' : 0 < d.re * (p - b).re + d.im * (p - b).im := lt_of_not_ge hlt
      have : 0 < c * (d.re * (p - b).re + d.im * (p - b).im) := mul_pos hc_pos hlt'
      linarith
    simp only [Complex.sub_re, Complex.sub_im] at hperp0 hparA0 hparB0
    let u : ℝ := (d.re * (p.re - a.re) + d.im * (p.im - a.im)) / (d.re ^ 2 + d.im ^ 2)
    have hu_eq : p = a + (u : ℂ) * d := by
      have hden : d.re ^ 2 + d.im ^ 2 ≠ 0 := ne_of_gt hd_normSq_pos
      apply Complex.ext
      · simp only [u, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        field_simp [hden]
        linear_combination d.im * hperp0
      · simp only [u, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        field_simp [hden]
        linear_combination -d.re * hperp0
    have hu0 : 0 ≤ u := div_nonneg hparA0 (le_of_lt hd_normSq_pos)
    have hu1 : u ≤ 1 := by
      rw [div_le_one hd_normSq_pos]
      have hdre : d.re = b.re - a.re := rfl
      have hdim : d.im = b.im - a.im := rfl
      have h1 : d.re * (p.re - b.re) = d.re * (p.re - a.re) - d.re ^ 2 := by rw [hdre]; ring
      have h2 : d.im * (p.im - b.im) = d.im * (p.im - a.im) - d.im ^ 2 := by rw [hdim]; ring
      linarith
    exact ⟨u, hu0, hu1, hu_eq⟩
  · rintro ⟨u, hu0, hu1, hpu⟩
    have hpu' : p = a + (u : ℂ) * d := hpu
    have hpa : p - a = (u : ℂ) * d := by rw [hpu']; ring
    have hpb : p - b = ((u - 1 : ℝ) : ℂ) * d := by
      have hb : b = a + d := by simp [d]
      rw [hpu', hb]; push_cast; ring
    rw [hpa] at *
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    · apply mul_nonneg (le_of_lt hc_pos)
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      have : d.re * (u * d.re) + d.im * (u * d.im) = u * (d.re ^ 2 + d.im ^ 2) := by ring
      rw [this]
      exact mul_nonneg hu0 (le_of_lt hd_normSq_pos)
    · rw [hpb]
      have hnonpos : d.re * ((u - 1) * d.re) + d.im * ((u - 1) * d.im) ≤ 0 := by
        have : d.re * ((u - 1) * d.re) + d.im * ((u - 1) * d.im) =
            (u - 1) * (d.re ^ 2 + d.im ^ 2) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd_normSq_pos)
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] at hnonpos ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) hnonpos

private lemma betweenSigma_iff_of_collinear {N : NormalizedConnInstance} {τ : Fin N.n → Bool}
    {t : Fin N.n → ℂ} {z : Fin N.n → GaussianInt} (hz : ∀ m, z m ≠ 0)
    {st : SignTable N.numEdges} (hst : RealizesSignTable N τ t z st)
    {α γ δ β : Fin N.numEdges}
    (hαβ : onEdgeSigma st α β = true) (hδβ : onEdgeSigma st δ β = true)
    (hne : samePt st α δ = false) :
    (onEdgeSigma st γ β = true ∧ betweenSigma st α γ δ = true) ↔
      complexToPlane (placedVert τ t z γ) ∈
        openSegment ℝ (complexToPlane (placedVert τ t z α)) (complexToPlane (placedVert τ t z δ)) := by
  let pα := placedVert τ t z α
  let pγ := placedVert τ t z γ
  let pδ := placedVert τ t z δ
  let a := placedVert τ t z β
  let b := placedEdgeEnd τ t z β
  have hpne : pα ≠ pδ := by
    intro heq
    have hsm : samePt st α δ = true :=
      (samePt_iff hst α δ).mpr (congrArg complexToPlane heq)
    rw [hne] at hsm
    cases hsm
  have hseg_sub : segment ℝ (complexToPlane pα) (complexToPlane pδ) ⊆
      segment ℝ (complexToPlane a) (complexToPlane b) :=
    (convex_segment (𝕜 := ℝ) (complexToPlane a) (complexToPlane b)).segment_subset
      ((onEdgeSigma_iff hz hst α β).mp hαβ) ((onEdgeSigma_iff hz hst δ β).mp hδβ)
  have hsx_αγ := hst α γ
  have hsx_γδ := hst γ δ
  have hdx_αγ : cdot (1 : GaussianInt).toComplex pα - cdot (1 : GaussianInt).toComplex pγ = pα.re - pγ.re := by
    simp [cdot]
  have hdx_γδ : cdot (1 : GaussianInt).toComplex pγ - cdot (1 : GaussianInt).toComplex pδ = pγ.re - pδ.re := by
    simp [cdot]
  have hdy_αγ : cdot GaussianInt.I.toComplex pα - cdot GaussianInt.I.toComplex pγ = pα.im - pγ.im := by
    simp [cdot]
  have hdy_γδ : cdot GaussianInt.I.toComplex pγ - cdot GaussianInt.I.toComplex pδ = pγ.im - pδ.im := by
    simp [cdot]
  constructor
  · rintro ⟨hγβ, hbet⟩
    have hαm := (mem_segment_complexToPlane_iff pα a b).mp ((onEdgeSigma_iff hz hst α β).mp hαβ)
    have hγm := (mem_segment_complexToPlane_iff pγ a b).mp ((onEdgeSigma_iff hz hst γ β).mp hγβ)
    have hδm := (mem_segment_complexToPlane_iff pδ a b).mp ((onEdgeSigma_iff hz hst δ β).mp hδβ)
    rcases hαm with ⟨tα, _, _, hpα⟩
    rcases hγm with ⟨tγ, _, _, hpγ⟩
    rcases hδm with ⟨tδ, _, _, hpδ⟩
    have hlt_or : (tα < tγ ∧ tγ < tδ) ∨ (tδ < tγ ∧ tγ < tα) := by
      simp only [betweenSigma, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbet
      rcases hbet with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩)
      · have g1 : pα.re < pγ.re := by linarith [(signMatches_eq_neg_iff hsx_αγ.1).mp h1]
        have g2 : pγ.re < pδ.re := by linarith [(signMatches_eq_neg_iff hsx_γδ.1).mp h2]
        have he1 : (tγ - tα) * (b.re - a.re) = pγ.re - pα.re := by
          rw [hpα, hpγ]; simp; ring
        have he2 : (tδ - tγ) * (b.re - a.re) = pδ.re - pγ.re := by
          rw [hpγ, hpδ]; simp; ring
        rcases lt_trichotomy (b.re - a.re) 0 with hba | hba | hba
        · exact Or.inr ⟨by nlinarith, by nlinarith⟩
        · have : pγ.re - pα.re = 0 := by rw [← he1, hba, mul_zero]
          linarith
        · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      · have g1 : pγ.re < pα.re := by linarith [(signMatches_eq_pos_iff hsx_αγ.1).mp h1]
        have g2 : pδ.re < pγ.re := by linarith [(signMatches_eq_pos_iff hsx_γδ.1).mp h2]
        have he1 : (tα - tγ) * (b.re - a.re) = pα.re - pγ.re := by
          rw [hpα, hpγ]; simp; ring
        have he2 : (tγ - tδ) * (b.re - a.re) = pγ.re - pδ.re := by
          rw [hpγ, hpδ]; simp; ring
        rcases lt_trichotomy (b.re - a.re) 0 with hba | hba | hba
        · exact Or.inl ⟨by nlinarith, by nlinarith⟩
        · have : pα.re - pγ.re = 0 := by rw [← he1, hba, mul_zero]
          linarith
        · exact Or.inr ⟨by nlinarith, by nlinarith⟩
      · have g1 : pα.im < pγ.im := by linarith [(signMatches_eq_neg_iff hsx_αγ.2.1).mp h3]
        have g2 : pγ.im < pδ.im := by linarith [(signMatches_eq_neg_iff hsx_γδ.2.1).mp h4]
        have he1 : (tγ - tα) * (b.im - a.im) = pγ.im - pα.im := by
          rw [hpα, hpγ]; simp; ring
        have he2 : (tδ - tγ) * (b.im - a.im) = pδ.im - pγ.im := by
          rw [hpγ, hpδ]; simp; ring
        rcases lt_trichotomy (b.im - a.im) 0 with hba | hba | hba
        · exact Or.inr ⟨by nlinarith, by nlinarith⟩
        · have : pγ.im - pα.im = 0 := by rw [← he1, hba, mul_zero]
          linarith
        · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      · have g1 : pγ.im < pα.im := by linarith [(signMatches_eq_pos_iff hsx_αγ.2.1).mp h3]
        have g2 : pδ.im < pγ.im := by linarith [(signMatches_eq_pos_iff hsx_γδ.2.1).mp h4]
        have he1 : (tα - tγ) * (b.im - a.im) = pα.im - pγ.im := by
          rw [hpα, hpγ]; simp; ring
        have he2 : (tγ - tδ) * (b.im - a.im) = pγ.im - pδ.im := by
          rw [hpγ, hpδ]; simp; ring
        rcases lt_trichotomy (b.im - a.im) 0 with hba | hba | hba
        · exact Or.inl ⟨by nlinarith, by nlinarith⟩
        · have : pα.im - pγ.im = 0 := by rw [← he1, hba, mul_zero]
          linarith
        · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    rw [mem_openSegment_complexToPlane_iff]
    let u : ℝ := (tγ - tα) / (tδ - tα)
    have hdiff : tδ - tα ≠ 0 := by rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    refine ⟨u, ?_, ?_, ?_⟩
    · rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have : u = (tα - tγ) / (tα - tδ) := by
          simp only [u]; rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [this, div_lt_one (by linarith)]; linarith
    · change pγ = pα + (u : ℂ) * (pδ - pα)
      rw [hpγ, hpα, hpδ]
      have hba : (a + (tδ : ℂ) * (b - a)) - (a + (tα : ℂ) * (b - a)) = ((tδ - tα : ℝ) : ℂ) * (b - a) := by
        push_cast; ring
      rw [hba]
      have hmul : (u : ℂ) * (((tδ - tα : ℝ) : ℂ) * (b - a)) = ((tγ - tα : ℝ) : ℂ) * (b - a) := by
        have hmulR : u * (tδ - tα) = tγ - tα := div_mul_cancel₀ _ hdiff
        calc (u : ℂ) * (((tδ - tα : ℝ) : ℂ) * (b - a))
            = (((u * (tδ - tα) : ℝ) : ℂ)) * (b - a) := by push_cast; ring
          _ = ((tγ - tα : ℝ) : ℂ) * (b - a) := by rw [hmulR]
      rw [hmul]
      push_cast; ring
  · intro hopen
    refine ⟨(onEdgeSigma_iff hz hst γ β).mpr (hseg_sub (openSegment_subset_segment ℝ _ _ hopen)), ?_⟩
    rcases (mem_openSegment_complexToPlane_iff pγ pα pδ).mp hopen with ⟨u, hu0, hu1, hpγ⟩
    have hre1 : pα.re - pγ.re = u * (pα.re - pδ.re) := by
      rw [hpγ]; simp; ring
    have hre2 : pγ.re - pδ.re = (1 - u) * (pα.re - pδ.re) := by
      rw [hpγ]; simp; ring
    have him1 : pα.im - pγ.im = u * (pα.im - pδ.im) := by
      rw [hpγ]; simp; ring
    have him2 : pγ.im - pδ.im = (1 - u) * (pα.im - pδ.im) := by
      rw [hpγ]; simp; ring
    simp only [betweenSigma, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases lt_trichotomy pα.re pδ.re with hre_lt | hre_eq | hre_gt
    · left; left
      exact ⟨(signMatches_eq_neg_iff hsx_αγ.1).mpr (by rw [hdx_αγ, hre1]; nlinarith),
             (signMatches_eq_neg_iff hsx_γδ.1).mpr (by rw [hdx_γδ, hre2]; nlinarith)⟩
    · right
      have him_ne : pα.im ≠ pδ.im := by
        intro him_eq
        exact hpne (Complex.ext hre_eq him_eq)
      have hx01 : st.sx α γ = .zero :=
        (signMatches_eq_zero_iff hsx_αγ.1).mpr (by rw [hdx_αγ, hre1, hre_eq]; ring)
      have hx02 : st.sx γ δ = .zero :=
        (signMatches_eq_zero_iff hsx_γδ.1).mpr (by rw [hdx_γδ, hre2, hre_eq]; ring)
      refine ⟨⟨hx01, hx02⟩, ?_⟩
      rcases lt_or_gt_of_ne him_ne with him_lt | him_gt
      · left
        exact ⟨(signMatches_eq_neg_iff hsx_αγ.2.1).mpr (by rw [hdy_αγ, him1]; nlinarith),
               (signMatches_eq_neg_iff hsx_γδ.2.1).mpr (by rw [hdy_γδ, him2]; nlinarith)⟩
      · right
        exact ⟨(signMatches_eq_pos_iff hsx_αγ.2.1).mpr (by rw [hdy_αγ, him1]; nlinarith),
               (signMatches_eq_pos_iff hsx_γδ.2.1).mpr (by rw [hdy_γδ, him2]; nlinarith)⟩
    · left; right
      exact ⟨(signMatches_eq_pos_iff hsx_αγ.1).mpr (by rw [hdx_αγ, hre1]; nlinarith),
             (signMatches_eq_pos_iff hsx_γδ.1).mpr (by rw [hdx_γδ, hre2]; nlinarith)⟩

/-- Combinatorial cycle validity matches `∃ S : SimplePolygon, S.polyRegion = ⋃ i, (P i).polyRegion`
under interior-disjointness and sign-table realization. -/
theorem validExposedCycle_iff_exists_simplePolygon (inst : ConnInstance) (τ : Fin inst.n → Bool)
    (M : Fin inst.n → PlaneIsometry) (hM : ∀ i, (M i).refl = τ i)
    (t : Fin inst.n → ℂ) (z : Fin inst.n → GaussianInt) (hz : ∀ m, z m ≠ 0)
    (ht : ∀ i, (M i).motion.trans = complexToPlane (t i))
    (hR : ∀ i, (M i).motion.rot = complexToPlane ((z i).unitRot))
    (st : SignTable (normalizeConn inst).numEdges)
    (hst : RealizesSignTable (normalizeConn inst) τ t z st)
    (hdisj : let D := commonDenom inst
      let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
      let P : Fin inst.n → SimplePolygon := fun i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
      ∀ i j : Fin inst.n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    (∃ (L : ℕ) (cyc : Fin (normalizeConn inst).numEdges → Fin (normalizeConn inst).numEdges),
        validExposedCycle (normalizeConn inst) st L cyc = true) ↔
      let D := commonDenom inst
      let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
      let P : Fin inst.n → SimplePolygon := fun i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
      ∃ S : SimplePolygon, S.polyRegion = ⋃ i : Fin inst.n, (P i).polyRegion := by
  classical
  let N := normalizeConn inst
  let D := commonDenom inst
  let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
  let P : Fin inst.n → SimplePolygon := fun i =>
    (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
  let R : Fin inst.n → ℂ := fun i => (z i).unitRot
  have hM_trans : ∀ i, planeToComplex (M i).motion.trans = t i := fun i => by
    rw [ht i, planeToComplex_complexToPlane]
  have hM_rot : ∀ i, planeToComplex (M i).motion.rot = R i := fun i => by
    rw [hR i, planeToComplex_complexToPlane]
  have hcov := placed_verts_and_edges_cover inst τ M hM
  dsimp only at hcov
  simp_rw [hM_trans, hM_rot] at hcov
  let pPt : Fin N.numEdges → Plane := fun α => complexToPlane (placedVert τ t z α)
  let aPt : Fin N.numEdges → Plane := fun β => complexToPlane (placedVert τ t z β)
  let bPt : Fin N.numEdges → Plane := fun β => complexToPlane (placedEdgeEnd τ t z β)
  have hpPt_V : Set.range pPt = Vset P := hcov.1
  have honEdgeElem : ∀ α δ β : Fin N.numEdges,
      onEdgeElemSigma N st α δ β = true ↔
        pPt α ≠ pPt δ ∧
        segment ℝ (pPt α) (pPt δ) ⊆ segment ℝ (aPt β) (bPt β) ∧
        Disjoint (openSegment ℝ (pPt α) (pPt δ)) (Vset P) := by
    intro α δ β
    constructor
    · intro h
      simp only [onEdgeElemSigma, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.mem_finRange, true_implies] at h
      rcases h with ⟨⟨⟨hne_s, hαβ⟩, hδβ⟩, hno⟩
      have hpne : pPt α ≠ pPt δ := fun heq => by
        have hsm := (samePt_iff hst α δ).mpr heq
        rw [hsm] at hne_s; cases hne_s
      have hα_seg := (onEdgeSigma_iff hz hst α β).mp hαβ
      have hδ_seg := (onEdgeSigma_iff hz hst δ β).mp hδβ
      have hsub : segment ℝ (pPt α) (pPt δ) ⊆ segment ℝ (aPt β) (bPt β) :=
        (convex_segment (𝕜 := ℝ) (aPt β) (bPt β)).segment_subset hα_seg hδ_seg
      refine ⟨hpne, hsub, ?_⟩
      rw [Set.disjoint_left]
      intro x hx_open hx_V
      rw [← hpPt_V, Set.mem_range] at hx_V
      rcases hx_V with ⟨γ, rfl⟩
      have hbet := (betweenSigma_iff_of_collinear hz hst hαβ hδβ hne_s).mpr hx_open
      have hc := hno γ
      rw [hbet.1, hbet.2] at hc
      cases hc
    · rintro ⟨hpne, hsub, hdisj_V⟩
      have hne_s : samePt st α δ = false := by
        cases hsm : samePt st α δ
        · rfl
        · exact absurd ((samePt_iff hst α δ).mp hsm) hpne
      have hα_seg : aPt β ∈ segment ℝ (aPt β) (bPt β) := left_mem_segment ℝ _ _
      have hαβ : onEdgeSigma st α β = true :=
        (onEdgeSigma_iff hz hst α β).mpr (hsub (left_mem_segment ℝ _ _))
      have hδβ : onEdgeSigma st δ β = true :=
        (onEdgeSigma_iff hz hst δ β).mpr (hsub (right_mem_segment ℝ _ _))
      simp only [onEdgeElemSigma, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.mem_finRange, true_implies]
      refine ⟨⟨⟨hne_s, hαβ⟩, hδβ⟩, fun γ => ?_⟩
      cases hgb : onEdgeSigma st γ β && betweenSigma st α γ δ
      · simp
      · exfalso
        simp only [Bool.and_eq_true] at hgb
        have hx_open := (betweenSigma_iff_of_collinear hz hst hαβ hδβ hne_s).mp hgb
        have hx_V : pPt γ ∈ Vset P := by rw [← hpPt_V]; exact ⟨γ, rfl⟩
        exact Set.disjoint_left.1 hdisj_V hx_open hx_V
  have honPieceElem : ∀ α δ : Fin N.numEdges, ∀ i : Fin inst.n,
      onPieceElemSigma N st α δ i = true ↔
        ∃ r : ZMod ((P i).m + 3), OnSomeEdge P i r (pPt α) (pPt δ) := by
    intro α δ i
    simp only [onPieceElemSigma, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    · rintro ⟨β, hown, hβ⟩
      rcases (honEdgeElem α δ β).mp hβ with ⟨hpne, hsub, hdisj_V⟩
      obtain ⟨r, hr⟩ := (hcov.2 i).1 β hown
      refine ⟨r, hpne, ?_, ?_, ?_, hdisj_V⟩
      · rw [← hpPt_V]; exact ⟨α, rfl⟩
      · rw [← hpPt_V]; exact ⟨δ, rfl⟩
      · have hseg : segment ℝ (aPt β) (bPt β) = (P i).poly.edge r := by
          dsimp only [aPt, bPt, placedVert, placedEdgeEnd]
          rw [hown]
          exact hr
        rwa [← hseg]
    · rintro ⟨r, hpne, _, _, hsub, hdisj_V⟩
      obtain ⟨β, hown, hr⟩ := (hcov.2 i).2 r
      refine ⟨β, hown, (honEdgeElem α δ β).mpr ⟨hpne, ?_, hdisj_V⟩⟩
      have hseg : segment ℝ (aPt β) (bPt β) = (P i).poly.edge r := by
        dsimp only [aPt, bPt, placedVert, placedEdgeEnd]
        rw [hown]
        exact hr
      rwa [hseg]
  have hexposedElem : ∀ α δ : Fin N.numEdges,
      exposedElemSigma N st α δ = true ↔ ElemCount P (pPt α) (pPt δ) = 1 := by
    intro α δ
    unfold exposedElemSigma ElemCount
    rw [beq_iff_eq, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange N.n).filter _)]
    have hcard : ((List.finRange N.n).filter fun i => onPieceElemSigma N st α δ i).toFinset.card =
        (elemFinset P (pPt α) (pPt δ)).card := by
      refine Finset.card_bij (fun i _ => ⟨i.1, i.2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi
        rw [mem_elemFinset]
        exact (honPieceElem α δ ⟨i.1, i.2⟩).mp hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.ext_iff.mp h)
      · intro j hj
        rw [mem_elemFinset] at hj
        refine ⟨⟨j.1, j.2⟩, ?_, Fin.ext rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
        exact (honPieceElem α δ j).mpr hj
    rw [hcard]
  rw [exists_simplePolygon_iff_exposed_cycle inst.hn P hdisj]
  constructor
  · rintro ⟨L, cyc, hvalid⟩
    simp only [validExposedCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies] at hvalid
    rcases hvalid with ⟨⟨⟨⟨h3L, hLN⟩, hdist⟩, hadj⟩, hcov_exp⟩
    have hL0 : 0 < L := by omega
    refine ⟨L, fun k => pPt (cyc ⟨k.1, lt_of_lt_of_le k.2 hLN⟩), h3L, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      by_contra hne
      have hk := hdist ⟨k₁.1, lt_of_lt_of_le k₁.2 hLN⟩ ⟨k₂.1, lt_of_lt_of_le k₂.2 hLN⟩
      have hcond : k₁.1 < L ∧ k₂.1 < L ∧ k₁.1 ≠ k₂.1 :=
        ⟨k₁.2, k₂.2, fun h => hne (Fin.ext h)⟩
      rw [if_pos hcond, Bool.not_eq_true'] at hk
      have hsm := (samePt_iff hst _ _).mpr heq
      rw [hsm] at hk
      cases hk
    · intro k
      have hk := hadj ⟨k.1, lt_of_lt_of_le k.2 hLN⟩
      simp only [if_pos k.2, dif_pos hL0, dif_pos hLN] at hk
      exact (hexposedElem _ _).mp hk
    · intro a b hab
      obtain ⟨i₀, e₀, he₀⟩ := elemCount_eq_one_witness hab
      have haV : a ∈ Vset P := he₀.2.1
      have hbV : b ∈ Vset P := he₀.2.2.1
      rw [← hpPt_V, Set.mem_range] at haV hbV
      obtain ⟨α, rfl⟩ := haV
      obtain ⟨δ, rfl⟩ := hbV
      have hexp : exposedElemSigma N st α δ = true := (hexposedElem α δ).mpr hab
      have hfind := hcov_exp α δ
      rw [if_pos hexp, List.any_eq_true] at hfind
      rcases hfind with ⟨k, _, hk⟩
      by_cases hkL : k.1 < L
      · simp only [if_pos hkL, dif_pos hL0, dif_pos hLN, Bool.or_eq_true, Bool.and_eq_true] at hk
        refine ⟨⟨k.1, hkL⟩, ?_⟩
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(samePt_iff hst _ _).mp h1, (samePt_iff hst _ _).mp h2⟩
        · exact Or.inr ⟨(samePt_iff hst _ _).mp h1, (samePt_iff hst _ _).mp h2⟩
      · rw [if_neg hkL] at hk
        cases hk
  · rintro ⟨L, cyc', h3L, hinj, hadj', hcov'⟩
    have hL0 : 0 < L := by omega
    have hcyc_V : ∀ k : Fin L, cyc' k ∈ Vset P := fun k => by
      obtain ⟨i₀, e₀, he₀⟩ := elemCount_eq_one_witness (hadj' k)
      exact he₀.2.1
    have hchoose : ∀ k : Fin L, ∃ α : Fin N.numEdges, pPt α = cyc' k := fun k => by
      have h := hcyc_V k
      rw [← hpPt_V, Set.mem_range] at h
      exact h
    -- Pigeonhole: `L ≤ N.numEdges` because `cyc'` maps injectively into the range of `pPt`.
    let gIdx : Fin L → Fin N.numEdges := fun k => Classical.choose (hchoose k)
    have hgIdx_spec : ∀ k : Fin L, pPt (gIdx k) = cyc' k := fun k => Classical.choose_spec (hchoose k)
    have hgIdx_inj : Function.Injective gIdx := fun k₁ k₂ heq => by
      apply hinj
      rw [← hgIdx_spec k₁, ← hgIdx_spec k₂, heq]
    have hLN : L ≤ N.numEdges := by
      simpa using Fintype.card_le_of_injective gIdx hgIdx_inj
    have hNpos : 0 < N.numEdges := lt_of_lt_of_le hL0 hLN
    let cyc : Fin N.numEdges → Fin N.numEdges := fun k =>
      if hk : k.1 < L then gIdx ⟨k.1, hk⟩ else ⟨0, hNpos⟩
    refine ⟨L, cyc, ?_⟩
    simp only [validExposedCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies]
    refine ⟨⟨⟨⟨h3L, hLN⟩, ?_⟩, ?_⟩, ?_⟩
    · intro k₁ k₂
      split_ifs with hcond
      · rcases hcond with ⟨hk1, hk2, hne⟩
        simp only [Bool.not_eq_true', cyc, dif_pos hk1, dif_pos hk2]
        cases hsm : samePt st (gIdx ⟨k₁.1, hk1⟩) (gIdx ⟨k₂.1, hk2⟩)
        · rfl
        · exfalso
          have heq := (samePt_iff hst _ _).mp hsm
          change pPt (gIdx ⟨k₁.1, hk1⟩) = pPt (gIdx ⟨k₂.1, hk2⟩) at heq
          rw [hgIdx_spec, hgIdx_spec] at heq
          exact hne (congrArg (Fin.val : Fin L → ℕ) (hinj heq))
      · rfl
    · intro k
      split_ifs with hk
      · have hnxt_lt : (k.1 + 1) % L < L := Nat.mod_lt _ hL0
        simp only [cyc, dif_pos hk, dif_pos hnxt_lt]
        rw [hexposedElem, hgIdx_spec, hgIdx_spec]
        exact hadj' ⟨k.1, hk⟩
      · rfl
    · intro α δ
      split_ifs with hexp
      · rw [hexposedElem] at hexp
        rcases hcov' (pPt α) (pPt δ) hexp with ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rw [List.any_eq_true]
          refine ⟨⟨k.1, lt_of_lt_of_le k.2 hLN⟩, List.mem_finRange _, ?_⟩
          have hnxt_lt : (k.1 + 1) % L < L := Nat.mod_lt _ hL0
          simp only [if_pos k.2, Bool.or_eq_true, Bool.and_eq_true, cyc, dif_pos k.2, dif_pos hnxt_lt]
          have hs1 : samePt st α (gIdx k) = true :=
            (samePt_iff hst α (gIdx k)).mpr (by simpa [pPt] using h1.trans (hgIdx_spec k).symm)
          have hs2 : samePt st δ (gIdx ⟨(k.1 + 1) % L, hnxt_lt⟩) = true :=
            (samePt_iff hst δ (gIdx ⟨(k.1 + 1) % L, hnxt_lt⟩)).mpr
              (by simpa [pPt] using h2.trans (hgIdx_spec _).symm)
          exact Or.inl ⟨by simpa using hs1, by simpa using hs2⟩
        · rw [List.any_eq_true]
          refine ⟨⟨k.1, lt_of_lt_of_le k.2 hLN⟩, List.mem_finRange _, ?_⟩
          have hnxt_lt : (k.1 + 1) % L < L := Nat.mod_lt _ hL0
          simp only [if_pos k.2, Bool.or_eq_true, Bool.and_eq_true, cyc, dif_pos k.2, dif_pos hnxt_lt]
          have hs1 : samePt st δ (gIdx k) = true :=
            (samePt_iff hst δ (gIdx k)).mpr (by simpa [pPt] using h1.trans (hgIdx_spec k).symm)
          have hs2 : samePt st α (gIdx ⟨(k.1 + 1) % L, hnxt_lt⟩) = true :=
            (samePt_iff hst α (gIdx ⟨(k.1 + 1) % L, hnxt_lt⟩)).mpr
              (by simpa [pPt] using h2.trans (hgIdx_spec _).symm)
          exact Or.inr ⟨by simpa using hs1, by simpa using hs2⟩
      · rfl

end RefinedCell

/-! ## Section 4: LP Vertex Extraction, Adjugate + Hadamard Bounds & Master Equivalence -/

section MasterCert

/-- Boundedness of the refined cell polytope (inherited from `TranslationPolytope`). -/
lemma refinedPolytope_bounded (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz : T.Aligns z) (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    ∃ M : ℝ, ∀ x ∈ RefinedPolytope N τ T z sides st, ∀ k, |x k| ≤ M := by
  obtain ⟨M, hM⟩ := lemma_2_7_bounded (N.withRefl τ) T z hz sides
  exact ⟨M, fun x hx k => hM x (refinedPolytope_subset_translationPolytope N τ T z sides st hx) k⟩

/-- Basic feasible vertex extraction for `RefinedPolytope` (via `bounded_polytope_has_basic_feasible_max`). -/
theorem refinedPolytope_vertex_iff (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz : T.Aligns z) (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    (∃ x ∈ RefinedPolytope N τ T z sides st, 0 < vecToZeta (N.withRefl τ) x) ↔
      ∃ I : Fin (2 * N.n - 1) → Fin (refinedNumRows N),
        let A := refinedPolytopeA N τ T z sides st
        let B := refinedPolytopeB N τ T z sides st
        let AI := A.submatrix I id
        let BI := B.submatrix I id
        AI.det ≠ 0 ∧
        let M_rat : Matrix (Fin (2 * N.n - 1)) (Fin N.n) ℚ :=
          (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
        let xI : Fin (2 * N.n - 1) → ℝ :=
          (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
        xI ∈ RefinedPolytope N τ T z sides st ∧ 0 < vecToZeta (N.withRefl τ) xI := by
  let A := refinedPolytopeA N τ T z sides st
  let B := refinedPolytopeB N τ T z sides st
  let AR : Matrix (Fin (refinedNumRows N)) (Fin (2 * N.n - 1)) ℝ := A.map (Int.cast (R := ℝ))
  let BR : Matrix (Fin (refinedNumRows N)) (Fin N.n) ℝ := B.map (Rat.cast (K := ℝ))
  let μ := ContactTree.muVec z
  let c : Fin (2 * N.n - 1) → ℝ := fun k =>
    if k = ⟨2 * N.n - 2, by have := N.hn; omega⟩ then 1 else 0
  have hc_dot : ∀ x : Fin (2 * N.n - 1) → ℝ, dotProduct c x = vecToZeta (N.withRefl τ) x := by
    intro x
    simp only [dotProduct, c, vecToZeta]
    rw [Finset.sum_eq_single ⟨2 * N.n - 2, by have := N.hn; omega⟩]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rintro ⟨x₀, hx₀, hζ₀⟩
    have hbdd := refinedPolytope_bounded N τ T z hz sides st
    rcases bounded_polytope_has_basic_feasible_max AR (BR.mulVec μ) c hbdd hx₀ with
      ⟨I, hdetR, hfeas, hc_le⟩
    have hdetZ : (A.submatrix I id).det ≠ 0 := by
      intro h0
      apply hdetR
      have hmap : AR.submatrix I id = (Int.castRingHom ℝ).mapMatrix (A.submatrix I id) := rfl
      rw [hmap, ← RingHom.map_det, h0, map_zero]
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
    · change (((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map
          (Rat.cast (K := ℝ))).mulVec μ) ∈ RefinedPolytope N τ T z sides st
      rw [hxI_eq]
      exact hfeas
    · change 0 < vecToZeta (N.withRefl τ)
          (((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map
            (Rat.cast (K := ℝ))).mulVec μ)
      rw [hxI_eq, hc_dot, hc_dot] at *
      linarith
  · rintro ⟨I, _, hmem, hζ⟩
    exact ⟨_, hmem, hζ⟩

/-! ### Hadamard / Leibniz Determinant & Adjugate Bounds -/

private lemma nat_factorial_le_pow (d : ℕ) : d.factorial ≤ d ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : d ^ d ≤ (d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ d) d
    exact Nat.mul_le_mul_left (d + 1) (le_trans ih hpow)

lemma det_abs_le_leibniz {d B : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ r c, |M r c| ≤ (B : ℤ)) :
    |M.det| ≤ ((d * B : ℕ) : ℤ) ^ d := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i| ≤ (B : ℤ) ^ d := by
    intro σ
    have hprod : |∏ i : Fin d, M (σ i) i| ≤ (B : ℤ) ^ d := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin d, |M (σ i) i|
          ≤ ∏ _i : Fin d, (B : ℤ) :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
        _ = (B : ℤ) ^ d := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa [h] using hprod
    · simpa [h, abs_neg] using hprod
  calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (B : ℤ) ^ d := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (d.factorial : ℤ) * (B : ℤ) ^ d := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (d ^ d : ℤ) * (B : ℤ) ^ d := by
        gcongr
        exact_mod_cast nat_factorial_le_pow d
    _ = ((d * B : ℕ) : ℤ) ^ d := by
        push_cast; rw [mul_pow]

lemma adjugate_abs_le_leibniz {d B : ℕ} (hB : 1 ≤ B) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ r c, |M r c| ≤ (B : ℤ)) (k l : Fin d) :
    |M.adjugate k l| ≤ ((d * B : ℕ) : ℤ) ^ d := by
  rw [Matrix.adjugate_apply]
  apply det_abs_le_leibniz
  intro r c
  by_cases hr : r = l
  · subst hr
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · exact_mod_cast hB
    · simp
  · simp only [Matrix.updateRow_ne hr]
    exact hM r c

lemma adjugate_inv_iff {d B : ℕ} (hB : 1 ≤ B) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ r c, |M r c| ≤ (B : ℤ)) :
    M.det ≠ 0 ↔
      ∃ (Δ : ℤ) (C : Matrix (Fin d) (Fin d) ℤ),
        1 ≤ Δ ∧ Δ ≤ ((d * B : ℕ) : ℤ) ^ d ∧
        (∀ k l, |C k l| ≤ ((d * B : ℕ) : ℤ) ^ d) ∧
        C * M = Δ • 1 := by
  constructor
  · intro hdet
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · refine ⟨-M.det, -M.adjugate, by linarith, ?_, ?_, ?_⟩
      · have hd := det_abs_le_leibniz M hM
        rw [abs_of_neg hneg] at hd
        exact hd
      · intro k l
        simpa [abs_neg] using adjugate_abs_le_leibniz hB M hM k l
      · rw [neg_mul, Matrix.adjugate_mul, neg_smul]
    · refine ⟨M.det, M.adjugate, hpos, ?_, ?_, ?_⟩
      · have hd := det_abs_le_leibniz M hM
        rw [abs_of_pos hpos] at hd
        exact hd
      · intro k l
        exact adjugate_abs_le_leibniz hB M hM k l
      · exact Matrix.adjugate_mul M
  · rintro ⟨Δ, C, hΔ, _, _, hmul⟩ h0
    have hdet_mul := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet_mul
    have hpow : (0 : ℤ) < Δ ^ d := pow_pos (by omega) d
    simp only [Fintype.card_fin] at hdet_mul
    omega

lemma matrix_rat_inv_of_adjugate {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℤ) (Δ : ℤ)
    (hΔ : 1 ≤ Δ) (hmul : C * M = Δ • 1) :
    (M.map (Int.cast (R := ℚ)))⁻¹ = (Δ : ℚ)⁻¹ • C.map (Int.cast (R := ℚ)) := by
  have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  have hleft : ((Δ : ℚ)⁻¹ • C.map (Int.cast (R := ℚ))) * M.map (Int.cast (R := ℚ)) = 1 := by
    rw [Matrix.smul_mul]
    have hmap : C.map (Int.cast (R := ℚ)) * M.map (Int.cast (R := ℚ)) =
        (C * M).map (Int.cast (R := ℚ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmap, hmul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [inv_mul_cancel₀ hΔq]
  exact Matrix.inv_eq_left_inv hleft

/-! ### Uniform Matrix Entry Bound `refinedMaxEntry` -/

/-- Uniform coordinate bound on all edge vectors and triangle side vectors of `N` (at least `1`). -/
def geomBound (N : NormalizedConnInstance) : ℕ :=
  max
    (1 + ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).edges.map fun e => max e.vec.re.natAbs e.vec.im.natAbs).foldr max 0)
    (1 + ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).triangles.flatMap fun Δ =>
        (List.finRange 3).map fun s => max (Δ.sideVec s).re.natAbs (Δ.sideVec s).im.natAbs).foldr max 0)

/-- Uniform absolute entry bound on all entries of `refinedPolytopeA` for `BoundedContactTree`. -/
def refinedMaxEntry (N : NormalizedConnInstance) : ℕ :=
  1 + 4 * ((4 * (geomBound N) ^ 2) ^ N.n) * geomBound N

lemma one_le_geomBound (N : NormalizedConnInstance) : 1 ≤ geomBound N := by
  unfold geomBound
  exact le_trans (Nat.le_add_right 1 _) (le_max_left _ _)

lemma one_le_refinedMaxEntry (N : NormalizedConnInstance) : 1 ≤ refinedMaxEntry N := by
  unfold refinedMaxEntry
  omega

private lemma list_le_foldr_max : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by cases hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (list_le_foldr_max l hx) (le_max_right _ _)

private lemma edge_vec_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (e : IntEdge) (he : e ∈ ((N.withRefl τ).pieces i).edges) :
    e.vec.re.natAbs ≤ geomBound N ∧ e.vec.im.natAbs ≤ geomBound N := by
  have hmem0 : ∃ e₀ ∈ (N.pieces i).edges,
      e.vec.re.natAbs = e₀.vec.re.natAbs ∧ e.vec.im.natAbs = e₀.vec.im.natAbs := by
    dsimp only [NormalizedConnInstance.withRefl] at he
    split_ifs at he
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, he₀, by simp [IntEdge.reflectY_vec],
        by simp [IntEdge.reflectY_vec]⟩
    · exact ⟨e, he, rfl, rfl⟩
  rcases hmem0 with ⟨e₀, he₀, hre, him⟩
  have hle : max e₀.vec.re.natAbs e₀.vec.im.natAbs ≤ geomBound N := by
    have hmemL : max e₀.vec.re.natAbs e₀.vec.im.natAbs ∈
        ((List.finRange N.n).flatMap fun j =>
          (N.pieces j).edges.map fun e => max e.vec.re.natAbs e.vec.im.natAbs) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
    have h1 := list_le_foldr_max _ hmemL
    unfold geomBound
    exact le_trans h1 (le_trans (Nat.le_add_left _ 1) (le_max_left _ _))
  rw [hre, him]
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

private lemma IntTriangle.reflectY_sideVec_abs (Δ : IntTriangle) (s : Fin 3) :
    ∃ s₀ : Fin 3,
      (Δ.reflectY.sideVec s).re.natAbs = (Δ.sideVec s₀).re.natAbs ∧
      (Δ.reflectY.sideVec s).im.natAbs = (Δ.sideVec s₀).im.natAbs := by
  fin_cases s
  · refine ⟨2, ?_, ?_⟩
    · rw [← Int.natAbs_neg]; congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
    · congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring
  · refine ⟨1, ?_, ?_⟩
    · rw [← Int.natAbs_neg]; congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
    · congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring
  · refine ⟨0, ?_, ?_⟩
    · rw [← Int.natAbs_neg]; congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
    · congr 1
      simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring

private lemma tri_sideVec_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (Δ : IntTriangle) (hΔ : Δ ∈ ((N.withRefl τ).pieces i).triangles)
    (s : Fin 3) :
    (Δ.sideVec s).re.natAbs ≤ geomBound N ∧ (Δ.sideVec s).im.natAbs ≤ geomBound N := by
  have hmem0 : ∃ Δ₀ ∈ (N.pieces i).triangles, ∃ s₀ : Fin 3,
      (Δ.sideVec s).re.natAbs = (Δ₀.sideVec s₀).re.natAbs ∧
      (Δ.sideVec s).im.natAbs = (Δ₀.sideVec s₀).im.natAbs := by
    dsimp only [NormalizedConnInstance.withRefl] at hΔ
    split_ifs at hΔ
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at hΔ
      rcases hΔ with ⟨Δ₀, hΔ₀, rfl⟩
      rcases IntTriangle.reflectY_sideVec_abs Δ₀ s with ⟨s₀, hre, him⟩
      exact ⟨Δ₀, hΔ₀, s₀, hre, him⟩
    · exact ⟨Δ, hΔ, s, rfl, rfl⟩
  rcases hmem0 with ⟨Δ₀, hΔ₀, s₀, hre, him⟩
  have hle : max (Δ₀.sideVec s₀).re.natAbs (Δ₀.sideVec s₀).im.natAbs ≤ geomBound N := by
    have hmemL : max (Δ₀.sideVec s₀).re.natAbs (Δ₀.sideVec s₀).im.natAbs ∈
        ((List.finRange N.n).flatMap fun j =>
          (N.pieces j).triangles.flatMap fun Δ' =>
            (List.finRange 3).map fun s' => max (Δ'.sideVec s').re.natAbs (Δ'.sideVec s').im.natAbs) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_flatMap.mpr ⟨Δ₀, hΔ₀, List.mem_map.mpr ⟨s₀, List.mem_finRange s₀, rfl⟩⟩⟩
    have h1 := list_le_foldr_max _ hmemL
    unfold geomBound
    exact le_trans h1 (le_trans (Nat.le_add_left _ 1) (le_max_right _ _))
  rw [hre, him]
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

private lemma gaussianInt_mul_abs_le (x y : GaussianInt) {Bx By : ℕ}
    (hx : x.re.natAbs ≤ Bx ∧ x.im.natAbs ≤ Bx)
    (hy : y.re.natAbs ≤ By ∧ y.im.natAbs ≤ By) :
    (x * y).re.natAbs ≤ 2 * Bx * By ∧ (x * y).im.natAbs ≤ 2 * Bx * By := by
  have hre : (x * y).re.natAbs ≤ Bx * By + Bx * By := by
    calc (x.re * y.re - x.im * y.im).natAbs
        = (x.re * y.re + -(x.im * y.im)).natAbs := by ring_nf
      _ ≤ (x.re * y.re).natAbs + (-(x.im * y.im)).natAbs := Int.natAbs_add_le _ _
      _ = x.re.natAbs * y.re.natAbs + x.im.natAbs * y.im.natAbs := by
          rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Bx * By + Bx * By :=
          Nat.add_le_add (Nat.mul_le_mul hx.1 hy.1) (Nat.mul_le_mul hx.2 hy.2)
  have him : (x * y).im.natAbs ≤ Bx * By + Bx * By := by
    calc (x.re * y.im + x.im * y.re).natAbs
        ≤ (x.re * y.im).natAbs + (x.im * y.re).natAbs := Int.natAbs_add_le _ _
      _ = x.re.natAbs * y.im.natAbs + x.im.natAbs * y.re.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Bx * By + Bx * By :=
          Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  exact ⟨le_trans hre (by rw [show Bx * By + Bx * By = 2 * Bx * By by ring]),
         le_trans him (by rw [show Bx * By + Bx * By = 2 * Bx * By by ring])⟩

private lemma stdZ_bound_aux (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (d : ℕ) (j : Fin (N.withRefl τ).n)
    (hd : (T.depth j).1 ≤ d) :
    (T.toContactTree.stdZ j).re.natAbs ≤ (4 * (geomBound N) ^ 2) ^ (T.depth j).1 ∧
    (T.toContactTree.stdZ j).im.natAbs ≤ (4 * (geomBound N) ^ 2) ^ (T.depth j).1 := by
  induction d generalizing j with
  | zero =>
    have hj0 : (T.depth j).1 = 0 := by omega
    by_cases hj : j = ⟨0, (N.withRefl τ).hn⟩
    · subst hj
      rw [ContactTree.stdZ_root, T.depth_root]
      simp
    · have hlt := T.depth_parent_lt j hj
      omega
  | succ d ih =>
    by_cases hj : j = ⟨0, (N.withRefl τ).hn⟩
    · subst hj
      rw [ContactTree.stdZ_root, T.depth_root]
      simp
    · have hlt := T.depth_parent_lt j hj
      have hdp : (T.depth (T.parent j)).1 ≤ d := by omega
      have hp := ih (T.parent j) hdp
      have hpsi := edge_vec_bound N τ (T.parent j) (T.toContactTree.psiEdge j) (List.get_mem _ _)
      have hchi := edge_vec_bound N τ j (T.toContactTree.chiEdge j) (List.get_mem _ _)
      have hchi_conj : (T.toContactTree.chiEdge j).vec.conj.re.natAbs ≤ geomBound N ∧
          (T.toContactTree.chiEdge j).vec.conj.im.natAbs ≤ geomBound N := by
        simpa [GaussianInt.conj, Int.natAbs_neg] using hchi
      have hm1 := gaussianInt_mul_abs_le _ _ hp hpsi
      have hm2 := gaussianInt_mul_abs_le _ _ hm1 hchi_conj
      rw [ContactTree.stdZ_child T.toContactTree j hj]
      simp only [GaussianInt.neg_re, GaussianInt.neg_im, Int.natAbs_neg]
      have hstep : 2 * (2 * (4 * geomBound N ^ 2) ^ (T.depth (T.parent j)).1 * geomBound N) * geomBound N =
          (4 * geomBound N ^ 2) ^ ((T.depth (T.parent j)).1 + 1) := by
        rw [pow_succ]; ring
      have hbase : 1 ≤ 4 * geomBound N ^ 2 := by
        have := one_le_geomBound N
        nlinarith
      have hpow : (4 * geomBound N ^ 2) ^ ((T.depth (T.parent j)).1 + 1) ≤
          (4 * geomBound N ^ 2) ^ (T.depth j).1 :=
        Nat.pow_le_pow_right hbase (by omega)
      exact ⟨le_trans hm2.1 (by rw [hstep]; exact hpow),
             le_trans hm2.2 (by rw [hstep]; exact hpow)⟩

lemma stdZ_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (j : Fin (N.withRefl τ).n) :
    (T.toContactTree.stdZ j).re.natAbs ≤ (4 * (geomBound N) ^ 2) ^ N.n ∧
    (T.toContactTree.stdZ j).im.natAbs ≤ (4 * (geomBound N) ^ 2) ^ N.n := by
  have h := stdZ_bound_aux N τ T (T.depth j).1 j le_rfl
  have hbase : 1 ≤ 4 * geomBound N ^ 2 := by
    have := one_le_geomBound N
    nlinarith
  have hpow : (4 * geomBound N ^ 2) ^ (T.depth j).1 ≤ (4 * geomBound N ^ 2) ^ N.n :=
    Nat.pow_le_pow_right hbase (Nat.le_of_lt (T.depth j).2)
  exact ⟨le_trans h.1 hpow, le_trans h.2 hpow⟩

private lemma diffDotRow_entry_bound (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) {Bg : ℕ} (hg : g.re.natAbs ≤ Bg ∧ g.im.natAbs ≤ Bg)
    (i : Fin N_τ.n) (p₁ : GaussianInt) (j : Fin N_τ.n) (p₂ : GaussianInt)
    {cζ : ℤ} (hcζ : cζ.natAbs ≤ 1) (k : Fin (2 * N_τ.n - 1)) :
    |(diffDotRow N_τ z g i p₁ j p₂ cζ).a k| ≤ 1 + 2 * (Bg : ℤ) := by
  have hterm : ∀ m : Fin N_τ.n,
      |(if m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) then g.re else 0) +
       (if m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) + 1 then g.im else 0)| ≤ (Bg : ℤ) := by
    intro m
    have hgre : |g.re| ≤ (Bg : ℤ) := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hg.1
    have hgim : |g.im| ≤ (Bg : ℤ) := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hg.2
    have hBg0 : (0 : ℤ) ≤ (Bg : ℤ) := Int.natCast_nonneg _
    by_cases h1 : m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1)
    · have h2 : ¬(m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) + 1) := by omega
      simp [h1, hgre]
    · by_cases h2 : m.1 ≠ 0 ∧ k.1 = 2 * (m.1 - 1) + 1
      · simp [h2, hgim]
      · simp [h1, h2, hBg0]
  have hc : |(if k.1 = 2 * N_τ.n - 2 then cζ else 0)| ≤ 1 := by
    have hc1 : |cζ| ≤ 1 := by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hcζ
    split_ifs <;> [exact hc1; norm_num]
  have ha : (diffDotRow N_τ z g i p₁ j p₂ cζ).a k =
      (if k.1 = 2 * N_τ.n - 2 then cζ else 0) +
      ((if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then g.re else 0) +
       (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then g.im else 0)) -
      ((if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) then g.re else 0) +
       (if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) + 1 then g.im else 0)) := by
    simp only [diffDotRow]; ring
  rw [ha, sub_eq_add_neg]
  have ht1 := abs_add_le
    ((if k.1 = 2 * N_τ.n - 2 then cζ else 0) +
      ((if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then g.re else 0) +
       (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then g.im else 0)))
    (-((if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) then g.re else 0) +
       (if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) + 1 then g.im else 0)))
  have ht2 := abs_add_le
    (if k.1 = 2 * N_τ.n - 2 then cζ else 0)
    ((if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then g.re else 0) +
     (if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then g.im else 0))
  rw [abs_neg] at ht1
  have hti := hterm i
  have htj := hterm j
  linarith [ht1, ht2, hc, hti, htj]

private lemma mul_I_abs_le {x : GaussianInt} {B : ℕ}
    (hx : x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B) :
    (GaussianInt.I * x).re.natAbs ≤ B ∧ (GaussianInt.I * x).im.natAbs ≤ B := by
  simpa [GaussianInt.I, Int.natAbs_neg] using And.intro hx.2 hx.1

private lemma neg_mul_I_abs_le {x : GaussianInt} {B : ℕ}
    (hx : x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B) :
    (-GaussianInt.I * x).re.natAbs ≤ B ∧ (-GaussianInt.I * x).im.natAbs ≤ B := by
  simpa [GaussianInt.I, Int.natAbs_neg] using And.intro hx.2 hx.1

private lemma refinedRows_entry_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (k : Fin (2 * (N.withRefl τ).n - 1)) :
    ∀ row ∈ refinedRows N τ T.toContactTree T.toContactTree.stdZ sides st,
      |row.a k| ≤ (refinedMaxEntry N : ℤ) := by
  let z := T.toContactTree.stdZ
  let Z_bnd := (4 * (geomBound N) ^ 2) ^ N.n
  let Bg := 2 * Z_bnd * geomBound N
  have hBg_eq : (refinedMaxEntry N : ℤ) = 1 + 2 * (Bg : ℤ) := by
    dsimp only [Bg, Z_bnd, refinedMaxEntry]
    push_cast
    ring
  have hone_le : (1 : ℤ) ≤ (refinedMaxEntry N : ℤ) := by
    exact_mod_cast one_le_refinedMaxEntry N
  have h1_le_Bg : 1 ≤ Bg := by
    have hb0 := one_le_geomBound N
    have hz0 : 1 ≤ Z_bnd := Nat.one_le_pow _ _ (by nlinarith)
    dsimp only [Bg]
    nlinarith
  intro row hrow
  unfold refinedRows at hrow
  rw [List.mem_append] at hrow
  rcases hrow with hpoly | hsign
  · unfold polytopeRows at hpoly
    dsimp only at hpoly
    rw [List.mem_append, List.mem_append] at hpoly
    rcases hpoly with (hc | hs) | hm
    · rw [List.mem_flatMap] at hc
      rcases hc with ⟨idx, _, hmem⟩
      let j : Fin (N.withRefl τ).n := ⟨idx.1 + 1, by have := idx.2; have := (N.withRefl τ).hn; omega⟩
      let i : Fin (N.withRefl τ).n := T.toContactTree.parent j
      let eP := T.toContactTree.psiEdge j
      have hz_i := stdZ_bound N τ T i
      have heP := edge_vec_bound N τ i eP (List.get_mem _ _)
      have hgPar : (z i * eP.vec).re.natAbs ≤ Bg ∧ (z i * eP.vec).im.natAbs ≤ Bg :=
        gaussianInt_mul_abs_le _ _ hz_i heP
      have hgPerp : (GaussianInt.I * z i * eP.vec).re.natAbs ≤ Bg ∧
          (GaussianInt.I * z i * eP.vec).im.natAbs ≤ Bg := by
        have hmul : GaussianInt.I * z i * eP.vec = GaussianInt.I * (z i * eP.vec) := by
          apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
        rw [hmul]
        exact mul_I_abs_le hgPar
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rw [hBg_eq]
      rcases hmem with h | h | h | h <;> rw [h] <;>
        exact diffDotRow_entry_bound (N.withRefl τ) z _
          (by first | exact hgPerp | exact hgPar) _ _ _ _ (by decide) k
    · rw [List.mem_flatMap] at hs
      rcases hs with ⟨pIdx, _, hmem⟩
      rw [hBg_eq]
      let tp := (N.withRefl τ).triPairs.get pIdx
      change _ ∈ (let (owner, sideIdx) := sides pIdx
        if !owner then
          let g := -GaussianInt.I * z tp.i *
            (((N.withRefl τ).pieces tp.i).triangles.get tp.ti).sideVec sideIdx
          (List.finRange 3).map fun q =>
            diffDotRow (N.withRefl τ) z g tp.j ((((N.withRefl τ).pieces tp.j).triangles.get tp.tj).v q)
              tp.i ((((N.withRefl τ).pieces tp.i).triangles.get tp.ti).v sideIdx) 0
        else
          let g := -GaussianInt.I * z tp.j *
            (((N.withRefl τ).pieces tp.j).triangles.get tp.tj).sideVec sideIdx
          (List.finRange 3).map fun q =>
            diffDotRow (N.withRefl τ) z g tp.i ((((N.withRefl τ).pieces tp.i).triangles.get tp.ti).v q)
              tp.j ((((N.withRefl τ).pieces tp.j).triangles.get tp.tj).v sideIdx) 0) at hmem
      dsimp only at hmem
      split_ifs at hmem with hown
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨q, _, hrow_eq⟩
        rw [← hrow_eq]
        let Δi := ((N.withRefl τ).pieces tp.i).triangles.get tp.ti
        have hzi := stdZ_bound N τ T tp.i
        have hside := tri_sideVec_bound N τ tp.i Δi (List.get_mem _ _) (sides pIdx).2
        have hg_mul := gaussianInt_mul_abs_le _ _ hzi hside
        have hg : (-GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2).re.natAbs ≤ Bg ∧
            (-GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2).im.natAbs ≤ Bg := by
          have hmul : -GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2 =
              -GaussianInt.I * (z tp.i * Δi.sideVec (sides pIdx).2) := by
            apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
          rw [hmul]
          exact neg_mul_I_abs_le hg_mul
        exact diffDotRow_entry_bound (N.withRefl τ) z _ hg _ _ _ _ (by decide) k
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨q, _, hrow_eq⟩
        rw [← hrow_eq]
        let Δj := ((N.withRefl τ).pieces tp.j).triangles.get tp.tj
        have hzj := stdZ_bound N τ T tp.j
        have hside := tri_sideVec_bound N τ tp.j Δj (List.get_mem _ _) (sides pIdx).2
        have hg_mul := gaussianInt_mul_abs_le _ _ hzj hside
        have hg : (-GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2).re.natAbs ≤ Bg ∧
            (-GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2).im.natAbs ≤ Bg := by
          have hmul : -GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2 =
              -GaussianInt.I * (z tp.j * Δj.sideVec (sides pIdx).2) := by
            apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
          rw [hmul]
          exact neg_mul_I_abs_le hg_mul
        exact diffDotRow_entry_bound (N.withRefl τ) z _ hg _ _ _ _ (by decide) k
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> rw [h]
      · dsimp only [marginLowRow]
        split_ifs <;> [exact hone_le; exact le_trans (by norm_num) hone_le]
      · dsimp only [marginHighRow]
        split_ifs <;> [exact le_trans (by norm_num) hone_le; exact le_trans (by norm_num) hone_le]
  · unfold signTableRows at hsign
    rw [List.mem_flatMap] at hsign
    rcases hsign with ⟨α, _, hsign⟩
    rw [List.mem_flatMap] at hsign
    rcases hsign with ⟨β, _, hcell⟩
    have hpair_bnd : ∀ (g : GaussianInt) (hg : g.re.natAbs ≤ Bg ∧ g.im.natAbs ≤ Bg)
        (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
        (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt) (s : Sign3),
        row ∈ signPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ s →
        |row.a k| ≤ (refinedMaxEntry N : ℤ) := by
      intro g hg i₁ p₁ i₂ p₂ s hmem
      rw [hBg_eq]
      cases s <;> simp only [signPairRows, List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
        rcases hmem with h | h <;> rw [h] <;>
        exact diffDotRow_entry_bound (N.withRefl τ) z g hg _ _ _ _ (by decide) k
    have hg1 : (1 : GaussianInt).re.natAbs ≤ Bg ∧ (1 : GaussianInt).im.natAbs ≤ Bg := by
      simp [h1_le_Bg]
    have hgI : GaussianInt.I.re.natAbs ≤ Bg ∧ GaussianInt.I.im.natAbs ≤ Bg := by
      simp [h1_le_Bg]
    have heβ_mem : edgeAt N τ β ∈ ((N.withRefl τ).pieces ⟨(ownerPiece N β).1, (ownerPiece N β).2⟩).edges :=
      List.get_mem _ _
    have heβ := edge_vec_bound N τ ⟨(ownerPiece N β).1, (ownerPiece N β).2⟩ (edgeAt N τ β) heβ_mem
    have hzβ := stdZ_bound N τ T ⟨(ownerPiece N β).1, (ownerPiece N β).2⟩
    have hhβ : (z ⟨(ownerPiece N β).1, (ownerPiece N β).2⟩ * (edgeAt N τ β).vec).re.natAbs ≤ Bg ∧
        (z ⟨(ownerPiece N β).1, (ownerPiece N β).2⟩ * (edgeAt N τ β).vec).im.natAbs ≤ Bg :=
      gaussianInt_mul_abs_le _ _ hzβ heβ
    have hperp := neg_mul_I_abs_le hhβ
    unfold signCellRows at hcell
    dsimp only at hcell
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hcell
    rcases hcell with (((h | h) | h) | h) | h
    · exact hpair_bnd _ hg1 _ _ _ _ _ h
    · exact hpair_bnd _ hgI _ _ _ _ _ h
    · exact hpair_bnd _ hperp _ _ _ _ _ h
    · exact hpair_bnd _ hhβ _ _ _ _ _ h
    · exact hpair_bnd _ hhβ _ _ _ _ _ h

/-- Uniform integer entry bound on `refinedPolytopeA` when using `BoundedContactTree`. -/
lemma refinedPolytopeA_entry_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1)) :
    |refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st r k| ≤
      (refinedMaxEntry N : ℤ) :=
  refinedRows_entry_bound N τ T sides st ⟨k.1, k.2⟩ _ (List.get_mem _ _)

/-! ### Section 4D: Cleared-Denominator Integer Linear Length-Product Rows -/

/-- Product of `|z_{m'}|^2` for `m' ≠ m` (always `≥ 1`). -/
def otherNormSq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) : ℕ :=
  ∏ m' : Fin N.n, if m' = m then 1 else (T.toContactTree.stdZ ⟨m'.1, m'.2⟩).normSq

/-- Total denominator `∏ m', |z_{m'}|^2` (always `≥ 1`). -/
def totalNormSq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) : ℕ :=
  ∏ m' : Fin N.n, (T.toContactTree.stdZ ⟨m'.1, m'.2⟩).normSq

lemma totalNormSq_pos (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) :
    0 < totalNormSq N τ T := by
  unfold totalNormSq
  exact Finset.prod_pos fun m' _ =>
    (GaussianInt.normSq_pos_iff _).mpr (T.toContactTree.stdZ_ne_zero ⟨m'.1, m'.2⟩)

lemma normSq_mul_otherNormSq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) :
    (T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq * otherNormSq N τ T m = totalNormSq N τ T := by
  unfold otherNormSq totalNormSq
  have h1 : (T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq =
      ∏ m' : Fin N.n, if m' = m then (T.toContactTree.stdZ ⟨m'.1, m'.2⟩).normSq else 1 := by
    rw [Finset.prod_eq_single m]
    · simp
    · intro m' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m' _
  split_ifs <;> ring

/-- Numerator coefficient of `|z_m|` in `Δ * totalNormSq * x^I_k`. -/
def refinedXNumerator (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (k : Fin (2 * N.n - 1)) (m : Fin N.n) : ℤ :=
  (∑ l : Fin (2 * N.n - 1),
    C k l * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st (I l) m) *
    (otherNormSq N τ T m : ℤ)

/-- Integer coefficient of `edgeLenProd N τ T m` in the cleared-denominator weak inequality for row `r`. -/
def refinedWeakCoeff (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ) (Δ : ℤ)
    (r : Fin (refinedNumRows N)) (m : Fin N.n) : ℤ :=
  ((∑ k : Fin (2 * N.n - 1),
      refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k *
        refinedXNumerator N τ T sides st I C k m) -
    Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m *
      (otherNormSq N τ T m : ℤ)) *
    (kappaC T.toContactTree ⟨m.1, m.2⟩ : ℤ)

/-- Integer coefficient of `edgeLenProd N τ T m` in the cleared-denominator strict inequality `ζ > 0`. -/
def refinedStrictCoeff (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ) (m : Fin N.n) : ℤ :=
  refinedXNumerator N τ T sides st I C ⟨2 * N.n - 2, by have := N.hn; omega⟩ m *
    (kappaC T.toContactTree ⟨m.1, m.2⟩ : ℤ)

/-- Square-free radical edge-length product `∏_{e : αC(T, m, e)} ‖e‖` on `N`'s original edges. -/
noncomputable def edgeLenProd (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) : ℝ :=
  ∏ e : Fin N.numEdges,
    if alphaC T.toContactTree ⟨m.1, m.2⟩ ⟨e.1, by rw [N.withRefl_numEdges]; exact e.2⟩
    then (N.edgeVec e).len else 1

private lemma norm_stdZ_eq_kappa_edgeLenProd (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) :
    ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ =
      (kappaC T.toContactTree ⟨m.1, m.2⟩ : ℝ) * edgeLenProd N τ T m := by
  rw [lemma_2_9_lengthsC T.toContactTree ⟨m.1, m.2⟩]
  congr 1
  unfold edgeLenProd
  refine Finset.prod_bij (fun e _ => ⟨e.1, by rw [← N.withRefl_numEdges τ]; exact e.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ _ e₂ _ h
    have hv := congrArg (fun x : Fin N.numEdges => x.1) h
    exact Fin.ext hv
  · intro b _; exact ⟨⟨b.1, by rw [N.withRefl_numEdges τ]; exact b.2⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro e _
    split_ifs <;> [exact edgeVec_withRefl_len N τ e; rfl]

private lemma scaled_vertex_sol_eq (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ) (Δ : ℤ) (hΔ : 1 ≤ Δ)
    (hmul : C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1)
    (k : Fin (2 * N.n - 1)) :
    let A := refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st
    let B := refinedPolytopeB N τ T.toContactTree T.toContactTree.stdZ sides st
    let xI : Fin (2 * N.n - 1) → ℝ :=
      (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map (Rat.cast (K := ℝ))
        |>.mulVec (ContactTree.muVec T.toContactTree.stdZ)
    (Δ : ℝ) * (totalNormSq N τ T : ℝ) * xI k =
      ∑ m : Fin N.n, (refinedXNumerator N τ T sides st I C k m : ℝ) *
        ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ := by
  intro A B xI
  let z := T.toContactTree.stdZ
  have hz0 : z ⟨0, (N.withRefl τ).hn⟩ ≠ 0 := T.toContactTree.stdZ_ne_zero _
  have hinv := matrix_rat_inv_of_adjugate (A.submatrix I id) C Δ hΔ hmul
  have hrat : ∀ m : Fin N.n,
      (Δ : ℚ) * (totalNormSq N τ T : ℚ) *
        ((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id) k m) =
      (refinedXNumerator N τ T sides st I C k m : ℚ) := by
    intro m
    rw [hinv, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
    have hns0 : (z ⟨m.1, m.2⟩).normSq ≠ 0 :=
      Nat.pos_iff_ne_zero.mp ((GaussianInt.normSq_pos_iff _).mpr (T.toContactTree.stdZ_ne_zero ⟨m.1, m.2⟩))
    have hnsq : ((z ⟨m.1, m.2⟩).normSq : ℚ) ≠ 0 := by exact_mod_cast hns0
    have htot : (totalNormSq N τ T : ℚ) =
        ((z ⟨m.1, m.2⟩).normSq : ℚ) * (otherNormSq N τ T m : ℚ) := by
      exact_mod_cast (normSq_mul_otherNormSq N τ T m).symm
    have hb_eq : ∀ l : Fin (2 * N.n - 1),
        (B.submatrix I id l m : ℚ) =
          (refinedRowBNum N τ T.toContactTree z sides st (I l) m : ℚ) /
            ((z ⟨m.1, m.2⟩).normSq : ℚ) := fun l => by
      simpa [B] using refinedRows_b_eq N τ T.toContactTree z hz0 sides st (I l) m
    simp_rw [Matrix.map_apply, hb_eq, mul_div_assoc', ← Finset.sum_div]
    rw [htot]
    calc (Δ : ℚ) * (((z ⟨m.1, m.2⟩).normSq : ℚ) * (otherNormSq N τ T m : ℚ)) *
          ((Δ : ℚ)⁻¹ *
            ((∑ x_1, (C k x_1 : ℚ) * (refinedRowBNum N τ T.toContactTree z sides st (I x_1) m : ℚ)) /
              ((z ⟨m.1, m.2⟩).normSq : ℚ)))
        = ((Δ : ℚ) * (Δ : ℚ)⁻¹) * (((z ⟨m.1, m.2⟩).normSq : ℚ) / ((z ⟨m.1, m.2⟩).normSq : ℚ)) *
            ((∑ x_1, (C k x_1 : ℚ) * (refinedRowBNum N τ T.toContactTree z sides st (I x_1) m : ℚ)) *
              (otherNormSq N τ T m : ℚ)) := by ring
      _ = 1 * 1 * _ := by rw [mul_inv_cancel₀ hΔq, div_self hnsq]
      _ = (refinedXNumerator N τ T sides st I C k m : ℚ) := by
          unfold refinedXNumerator; push_cast; ring
  have hreal : ∀ m : Fin N.n,
      (Δ : ℝ) * (totalNormSq N τ T : ℝ) *
        ((((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id) k m : ℚ) : ℝ)) =
      (refinedXNumerator N τ T sides st I C k m : ℝ) := by
    intro m
    have := congrArg (Rat.cast (K := ℝ)) (hrat m)
    simpa using this
  dsimp only [xI, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  change (Δ : ℝ) * (totalNormSq N τ T : ℝ) *
      (((((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id) k m : ℚ) *
        ‖(z ⟨m.1, m.2⟩).toComplex‖) = _
  rw [← mul_assoc, hreal m]

lemma refined_row_cleared_iff (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ) (Δ : ℤ) (hΔ : 1 ≤ Δ)
    (hmul : C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1) :
    let A := refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st
    let B := refinedPolytopeB N τ T.toContactTree T.toContactTree.stdZ sides st
    let xI : Fin (2 * N.n - 1) → ℝ :=
      (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map (Rat.cast (K := ℝ))
        |>.mulVec (ContactTree.muVec T.toContactTree.stdZ)
    xI ∈ RefinedPolytope N τ T.toContactTree T.toContactTree.stdZ sides st ↔
      ∀ r : Fin (refinedNumRows N),
        0 ≤ ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m := by
  intro A B xI
  let z := T.toContactTree.stdZ
  have hz0 : z ⟨0, (N.withRefl τ).hn⟩ ≠ 0 := T.toContactTree.stdZ_ne_zero _
  have hpos : (0 : ℝ) < (Δ : ℝ) * (totalNormSq N τ T : ℝ) := by
    have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have htr : (0 : ℝ) < (totalNormSq N τ T : ℝ) := by exact_mod_cast totalNormSq_pos N τ T
    exact mul_pos hΔr htr
  have heval : ∀ r : Fin (refinedNumRows N),
      (Δ : ℝ) * (totalNormSq N τ T : ℝ) *
        ((A.map (Int.cast (R := ℝ))).mulVec xI r -
          (B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z) r) =
      ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m := by
    intro r
    have hA_eq : (Δ : ℝ) * (totalNormSq N τ T : ℝ) * ((A.map (Int.cast (R := ℝ))).mulVec xI r) =
        ∑ m : Fin N.n,
          (∑ k : Fin (2 * N.n - 1),
            (refinedRowA N τ T.toContactTree z sides st r k : ℝ) *
              (refinedXNumerator N τ T sides st I C k m : ℝ)) *
            ‖(z ⟨m.1, m.2⟩).toComplex‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.mul_sum]
      have hswap : (∑ k : Fin (2 * N.n - 1),
            (Δ : ℝ) * (totalNormSq N τ T : ℝ) * ((A r k : ℝ) * xI k)) =
          ∑ k : Fin (2 * N.n - 1), ∑ m : Fin N.n,
            (refinedRowA N τ T.toContactTree z sides st r k : ℝ) *
              (refinedXNumerator N τ T sides st I C k m : ℝ) *
              ‖(z ⟨m.1, m.2⟩).toComplex‖ := by
        apply Finset.sum_congr rfl
        intro k _
        have hx := scaled_vertex_sol_eq N τ T sides st I C Δ hΔ hmul k
        have ha : A r k = refinedRowA N τ T.toContactTree z sides st r k :=
          refinedRows_a_eq N τ T.toContactTree z hz0 sides st r k
        rw [ha]
        calc (Δ : ℝ) * (totalNormSq N τ T : ℝ) *
              ((refinedRowA N τ T.toContactTree z sides st r k : ℝ) * xI k)
            = (refinedRowA N τ T.toContactTree z sides st r k : ℝ) *
                ((Δ : ℝ) * (totalNormSq N τ T : ℝ) * xI k) := by ring
          _ = (refinedRowA N τ T.toContactTree z sides st r k : ℝ) *
                ∑ m : Fin N.n, (refinedXNumerator N τ T sides st I C k m : ℝ) *
                  ‖(z ⟨m.1, m.2⟩).toComplex‖ := by rw [hx]
          _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      rw [hswap, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_mul]
    have hB_eq : (Δ : ℝ) * (totalNormSq N τ T : ℝ) *
          ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z) r) =
        ∑ m : Fin N.n,
          ((Δ : ℝ) * (refinedRowBNum N τ T.toContactTree z sides st r m : ℝ) *
            (otherNormSq N τ T m : ℝ)) *
            ‖(z ⟨m.1, m.2⟩).toComplex‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have hb : B r m = (refinedRowBNum N τ T.toContactTree z sides st r m : ℚ) /
          ((z ⟨m.1, m.2⟩).normSq : ℚ) := refinedRows_b_eq N τ T.toContactTree z hz0 sides st r m
      have hns0 : (z ⟨m.1, m.2⟩).normSq ≠ 0 :=
        Nat.pos_iff_ne_zero.mp ((GaussianInt.normSq_pos_iff _).mpr (T.toContactTree.stdZ_ne_zero ⟨m.1, m.2⟩))
      have hnsR : ((z ⟨m.1, m.2⟩).normSq : ℝ) ≠ 0 := by exact_mod_cast hns0
      have htot : (totalNormSq N τ T : ℝ) =
          ((z ⟨m.1, m.2⟩).normSq : ℝ) * (otherNormSq N τ T m : ℝ) := by
        exact_mod_cast (normSq_mul_otherNormSq N τ T m).symm
      rw [hb]
      push_cast
      rw [htot]
      change (Δ : ℝ) * (((z ⟨m.1, m.2⟩).normSq : ℝ) * (otherNormSq N τ T m : ℝ)) *
          (((refinedRowBNum N τ T.toContactTree z sides st r m : ℝ) / ((z ⟨m.1, m.2⟩).normSq : ℝ)) *
            ‖(z ⟨m.1, m.2⟩).toComplex‖) = _
      field_simp [hnsR]
    rw [mul_sub, hA_eq, hB_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [norm_stdZ_eq_kappa_edgeLenProd N τ T m]
    unfold refinedWeakCoeff
    push_cast
    ring
  constructor
  · intro hx r
    have hr := sub_nonneg.mpr (hx r)
    have hmul_pos := mul_nonneg (le_of_lt hpos) hr
    rwa [heval r] at hmul_pos
  · intro h r
    have hr := h r
    rw [← heval r] at hr
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hr hpos)

lemma refined_zeta_cleared_iff (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ) (Δ : ℤ) (hΔ : 1 ≤ Δ)
    (hmul : C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1) :
    let A := refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st
    let B := refinedPolytopeB N τ T.toContactTree T.toContactTree.stdZ sides st
    let xI : Fin (2 * N.n - 1) → ℝ :=
      (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map (Rat.cast (K := ℝ))
        |>.mulVec (ContactTree.muVec T.toContactTree.stdZ)
    0 < vecToZeta (N.withRefl τ) xI ↔
      0 < ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m := by
  intro A B xI
  have hpos : (0 : ℝ) < (Δ : ℝ) * (totalNormSq N τ T : ℝ) := by
    have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have htr : (0 : ℝ) < (totalNormSq N τ T : ℝ) := by exact_mod_cast totalNormSq_pos N τ T
    exact mul_pos hΔr htr
  have heval : (Δ : ℝ) * (totalNormSq N τ T : ℝ) * vecToZeta (N.withRefl τ) xI =
      ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m := by
    change (Δ : ℝ) * (totalNormSq N τ T : ℝ) * xI ⟨2 * N.n - 2, by have := N.hn; omega⟩ = _
    rw [scaled_vertex_sol_eq N τ T sides st I C Δ hΔ hmul ⟨2 * N.n - 2, by have := N.hn; omega⟩]
    apply Finset.sum_congr rfl
    intro m _
    rw [norm_stdZ_eq_kappa_edgeLenProd N τ T m]
    unfold refinedStrictCoeff
    push_cast
    ring
  constructor
  · intro h
    rw [← heval]
    exact mul_pos hpos h
  · intro h
    rw [← heval] at h
    exact pos_of_mul_pos_right h (le_of_lt hpos)

/-! ### Section 4E: Contact-Tree Extraction, Translation Completeness & Master Equivalence -/

private lemma contactTree_of_normalized_placement (N_τ : NormalizedConnInstance)
    (pl1 : Placement N_τ.n) (hpl1_R0 : pl1.R ⟨0, N_τ.hn⟩ = 1)
    (hacc : IsConnectedAssembly N_τ pl1) :
    ∃ T : ContactTree N_τ,
      (∀ i : Fin N_τ.n, pl1.R i = (T.stdZ i).unitRot) ∧
      ∀ j : Fin N_τ.n, j ≠ ⟨0, N_τ.hn⟩ →
        EdgesInContact (pl1.t (T.parent j)) (pl1.R (T.parent j)) (pl1.t j) (pl1.R j)
          (T.psiEdge j) (T.chiEdge j) := by
  classical
  rcases hacc with ⟨_, hpl1_conn⟩
  let ReachStep : ℕ → Fin N_τ.n → Prop :=
    Nat.rec (fun i => i = ⟨0, N_τ.hn⟩)
      (fun _ prev j => ∃ i, prev i ∧ PiecesInContact N_τ pl1 i j)
  have hreach_ex : ∀ j : Fin N_τ.n, ∃ d : ℕ, ReachStep d j := by
    intro j
    induction hpl1_conn j with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨d + 1, _, hd, hstep⟩
  let depthFn (j : Fin N_τ.n) : ℕ := @Nat.find _ (Classical.decPred _) (hreach_ex j)
  have hdepth0 : depthFn ⟨0, N_τ.hn⟩ = 0 := by
    dsimp only [depthFn]
    exact (@Nat.find_eq_zero _ (Classical.decPred _) (hreach_ex ⟨0, N_τ.hn⟩)).mpr rfl
  have hdepth_pos : ∀ j : Fin N_τ.n, j ≠ ⟨0, N_τ.hn⟩ → 0 < depthFn j := by
    intro j hj
    by_contra h
    have h0 : depthFn j = 0 := by omega
    have hs : ReachStep 0 j := h0 ▸ @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    exact hj hs
  have hparent_ex : ∀ j : Fin N_τ.n, j ≠ ⟨0, N_τ.hn⟩ →
      ∃ i : Fin N_τ.n, depthFn i < depthFn j ∧ PiecesInContact N_τ pl1 i j := by
    intro j hj
    have hpos := hdepth_pos j hj
    have hs : ReachStep (depthFn j) j := @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    have hpred : depthFn j = (depthFn j - 1) + 1 := by omega
    rw [hpred] at hs
    rcases hs with ⟨i, hi, hcontact⟩
    refine ⟨i, ?_, hcontact⟩
    have hle : depthFn i ≤ depthFn j - 1 := @Nat.find_min' _ (Classical.decPred _) (hreach_ex i) _ hi
    omega
  let parentFn (j : Fin N_τ.n) : Fin N_τ.n :=
    if hj : j = ⟨0, N_τ.hn⟩ then ⟨0, N_τ.hn⟩ else Classical.choose (hparent_ex j hj)
  have hparent_spec : ∀ j : Fin N_τ.n, (hj : j ≠ ⟨0, N_τ.hn⟩) →
      depthFn (parentFn j) < depthFn j ∧ PiecesInContact N_τ pl1 (parentFn j) j := by
    intro j hj
    simp only [parentFn, dif_neg hj]
    exact Classical.choose_spec (hparent_ex j hj)
  have hedges_ex : ∀ j : Fin N_τ.n, (hj : j ≠ ⟨0, N_τ.hn⟩) →
      ∃ (ep : Fin (N_τ.pieces (parentFn j)).edges.length)
        (ec : Fin (N_τ.pieces j).edges.length),
        EdgesInContact (pl1.t (parentFn j)) (pl1.R (parentFn j)) (pl1.t j) (pl1.R j)
          ((N_τ.pieces (parentFn j)).edges.get ep) ((N_τ.pieces j).edges.get ec) := by
    intro j hj
    rcases (hparent_spec j hj).2 with ⟨_, e₁, he₁, e₂, he₂, hc⟩
    rcases List.mem_iff_get.mp he₁ with ⟨ep, rfl⟩
    rcases List.mem_iff_get.mp he₂ with ⟨ec, rfl⟩
    exact ⟨ep, ec, hc⟩
  let pEdge (j : Fin N_τ.n) : Fin (N_τ.pieces (parentFn j)).edges.length :=
    if hj : j = ⟨0, N_τ.hn⟩ then ⟨0, (N_τ.pieces (parentFn j)).edges_nonempty⟩
    else Classical.choose (hedges_ex j hj)
  let cEdge (j : Fin N_τ.n) : Fin (N_τ.pieces j).edges.length :=
    if hj : j = ⟨0, N_τ.hn⟩ then ⟨0, (N_τ.pieces j).edges_nonempty⟩
    else Classical.choose (Classical.choose_spec (hedges_ex j hj))
  let T : ContactTree N_τ := {
    parent := parentFn
    depth := depthFn
    depth_root := hdepth0
    depth_parent_lt := fun j hj => (hparent_spec j hj).1
    parentEdge := pEdge
    childEdge := cEdge
  }
  have hT_contact : ∀ j : Fin N_τ.n, j ≠ ⟨0, N_τ.hn⟩ →
      EdgesInContact (pl1.t (T.parent j)) (pl1.R (T.parent j)) (pl1.t j) (pl1.R j)
        (T.psiEdge j) (T.chiEdge j) := by
    intro j hj
    simp only [ContactTree.psiEdge, ContactTree.chiEdge, T, pEdge, cEdge, dif_neg hj]
    exact Classical.choose_spec (Classical.choose_spec (hedges_ex j hj))
  have hR_eq : ∀ i : Fin N_τ.n, pl1.R i = (T.stdZ i).unitRot := fun i =>
    T.aligns_rot_unique T.stdZ_aligns pl1.R pl1.R_unit hpl1_R0
      (fun j hj => (hT_contact j hj).1) i
  exact ⟨T, hR_eq, hT_contact⟩

private lemma lemma_2_7_complete_trans (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz : T.Aligns z)
    (t : Fin inst.n → ℂ) (ht0 : t ⟨0, inst.hn⟩ = 0)
    (hdisj : InteriorDisjoint inst
      ⟨t, fun i => (z i).unitRot, fun i => GaussianInt.norm_unitRot _ (hz.1 i)⟩)
    (htree : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      EdgesInContact (t (T.parent j)) (z (T.parent j)).unitRot (t j) (z j).unitRot
        (T.psiEdge j) (T.chiEdge j)) :
    ∃ (sides : ChoiceOfSides inst) (x : Fin (2 * inst.n - 1) → ℝ),
      x ∈ TranslationPolytope inst T z sides ∧
      0 < vecToZeta inst x ∧
      vecToTrans inst x = t := by
  classical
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
  have htx : ∀ i, vecToTrans inst x i = t i := vecToTrans_transZetaToVec inst t ht0 ζ
  refine ⟨sides, x, ?_, by rw [vecToZeta_transZetaToVec]; exact hζ_pos, funext htx⟩
  rw [mem_translationPolytope_iff inst T z hz sides x]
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

private def rigidComp (M₁ M₂ : PlaneRigidMotion) : PlaneRigidMotion where
  rot := Plane.mk (M₁.rot 0 * M₂.rot 0 - M₁.rot 1 * M₂.rot 1)
                  (M₁.rot 1 * M₂.rot 0 + M₁.rot 0 * M₂.rot 1)
  rot_unit := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := M₁.rot_unit
    have h2 := M₂.rot_unit
    nlinarith [sq_nonneg (M₁.rot 0), sq_nonneg (M₁.rot 1),
               sq_nonneg (M₂.rot 0), sq_nonneg (M₂.rot 1)]
  trans := M₁.apply M₂.trans

private lemma rigidComp_apply (M₁ M₂ : PlaneRigidMotion) (x : Plane) :
    (rigidComp M₁ M₂).apply x = M₁.apply (M₂.apply x) := by
  ext i
  fin_cases i <;>
    simp [rigidComp, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply] <;>
    ring

private lemma rigidComp_inv_self (M : PlaneRigidMotion) :
    rigidComp M.inv M = PlaneRigidMotion.id := by
  have h1 : M.rot 0 ^ 2 + M.rot 1 ^ 2 = 1 := M.rot_unit
  have hrot : (rigidComp M.inv M).rot = PlaneRigidMotion.id.rot := by
    ext i
    fin_cases i
    · simp [rigidComp, PlaneRigidMotion.inv, PlaneRigidMotion.id]; linarith only [h1]
    · simp [rigidComp, PlaneRigidMotion.inv, PlaneRigidMotion.id]; ring
  have htrans : (rigidComp M.inv M).trans = PlaneRigidMotion.id.trans := by
    change M.inv.apply M.trans = 0
    ext i
    fin_cases i <;> simp [PlaneRigidMotion.inv, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]
  cases hc : rigidComp M.inv M
  cases hid : PlaneRigidMotion.id
  rw [hc] at hrot htrans
  rw [hid] at hrot htrans
  simp only [PlaneRigidMotion.mk.injEq]
  exact ⟨hrot, htrans⟩

/-- Unified acceptance predicate for the four `(allowRefl, reqSimple)` CONN variants. -/
def VariantAccepted (allowRefl reqSimple : Bool) (inst : ConnInstance) : Prop :=
  if allowRefl then
    if reqSimple then CONNSimpleRefl.Accepted inst else CONNRefl.Accepted inst
  else
    if reqSimple then CONNSimple.Accepted inst else CONN.Accepted inst

/-- Finite + integer/length-product certificate predicate equivalent to `VariantAccepted`. -/
def VariantCert (allowRefl reqSimple : Bool) (inst : ConnInstance) : Prop :=
  let N := normalizeConn inst
  let B := refinedMaxEntry N
  let d := 2 * N.n - 1
  ∃ (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ))
    (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges)
    (I : Fin d → Fin (refinedNumRows N))
    (Δ : ℤ)
    (C : Matrix (Fin d) (Fin d) ℤ),
    (allowRefl = false → ∀ i, τ i = false) ∧
    1 ≤ Δ ∧ Δ ≤ ((d * B : ℕ) : ℤ) ^ d ∧
    (∀ k l, |C k l| ≤ ((d * B : ℕ) : ℤ) ^ d) ∧
    C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1 ∧
    (∀ r : Fin (refinedNumRows N),
      0 ≤ ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m) ∧
    (0 < ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m) ∧
    (reqSimple = true → ∃ (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges),
      validExposedCycle N st L cyc = true)

private lemma contactConnected_of_eq {n m : ℕ} (hnm : n = m)
    {P : Fin n → SimplePolygon} {Q : Fin m → SimplePolygon}
    (hPQ : ∀ i : Fin n, P i = Q ⟨i.1, hnm ▸ i.2⟩)
    (h : contactConnected P) : contactConnected Q := by
  subst hnm
  have heq : P = Q := funext fun i => hPQ i
  exact heq ▸ h

private lemma variantAccepted_iff_isometryAssembly (allowRefl reqSimple : Bool) (inst : ConnInstance) :
    VariantAccepted allowRefl reqSimple inst ↔
      let D := commonDenom inst
      let hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
      let P_of : (Fin inst.n → PlaneIsometry) → Fin inst.n → SimplePolygon := fun M i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon
      ∃ M : Fin inst.n → PlaneIsometry,
        (allowRefl = false → ∀ i, (M i).refl = false) ∧
        (∀ i j, i ≠ j → Disjoint (P_of M i).polyInt (P_of M j).polyInt) ∧
        contactConnected (P_of M) ∧
        (reqSimple = true → ∃ U : SimplePolygon, U.polyRegion = ⋃ i : Fin inst.n, (P_of M i).polyRegion) := by
  set D := commonDenom inst
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
  let instDP : Fin inst.n → RatSimplePolygon := (inst.scale (D : ℚ) hDQ).pieces
  let P_of : (Fin inst.n → PlaneIsometry) → Fin inst.n → SimplePolygon := fun M i =>
    (M i).mapSimplePolygon (instDP i).toSimplePolygon
  have hdisj_rig_iff : ∀ (M_rig : Fin inst.n → PlaneRigidMotion),
      (∀ i j : Fin (inst.scale (D : ℚ) hDQ).n, i ≠ j →
        Disjoint ((M_rig i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M_rig j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ↔
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint (P_of (fun k => PlaneIsometry.ofRigid (M_rig k)) i).polyInt
                 (P_of (fun k => PlaneIsometry.ofRigid (M_rig k)) j).polyInt) := by
    intro M_rig
    constructor <;> intro h i j hij
    · exact h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h0 => hij (Fin.ext (congrArg Fin.val h0)))
    · exact h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h0 => hij (Fin.ext (congrArg Fin.val h0)))
  have hdisj_iso_iff : ∀ (M : Fin inst.n → PlaneIsometry),
      (∀ i j : Fin (inst.scale (D : ℚ) hDQ).n, i ≠ j →
        Disjoint (P_of M ⟨i.1, i.2⟩).polyInt (P_of M ⟨j.1, j.2⟩).polyInt) ↔
      (∀ i j : Fin inst.n, i ≠ j → Disjoint (P_of M i).polyInt (P_of M j).polyInt) := by
    intro M
    constructor <;> intro h i j hij
    · exact h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h0 => hij (Fin.ext (congrArg Fin.val h0)))
    · exact h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h0 => hij (Fin.ext (congrArg Fin.val h0)))
  cases allowRefl <;> cases reqSimple
  · dsimp only [VariantAccepted]
    rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    rw [← CONN.Accepted_scale (D : ℚ) hDQ inst,
      CONN.Accepted_iff_contactConnected (inst.scale (D : ℚ) hDQ)]
    constructor
    · rintro ⟨M_rig, hdisj, hconn⟩
      let M_rig0 : Fin inst.n → PlaneRigidMotion := fun i => M_rig ⟨i.1, i.2⟩
      refine ⟨fun i => PlaneIsometry.ofRigid (M_rig0 i), fun _ _ => rfl, ?_, ?_, fun h => by cases h⟩
      · exact (hdisj_rig_iff M_rig0).mp hdisj
      · exact contactConnected_of_eq rfl (fun _ => rfl) hconn
    · rintro ⟨M, hrefl, hdisj, hconn, _⟩
      have hrefl0 : ∀ i, (M i).refl = false := hrefl rfl
      refine ⟨fun i => (M ⟨i.1, i.2⟩).motion, ?_, ?_⟩
      · intro i j hij
        have hd := hdisj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
        change Disjoint ((M ⟨i.1, i.2⟩).mapSimplePolygon (instDP ⟨i.1, i.2⟩).toSimplePolygon).polyInt
                        ((M ⟨j.1, j.2⟩).mapSimplePolygon (instDP ⟨j.1, j.2⟩).toSimplePolygon).polyInt at hd
        simpa [PlaneIsometry.mapSimplePolygon, hrefl0] using hd
      · refine contactConnected_of_eq rfl (fun i => ?_) hconn
        simp only [PlaneIsometry.mapSimplePolygon, hrefl0 i, Bool.false_eq_true, ↓reduceIte]
        rfl
  · dsimp only [VariantAccepted]
    rw [if_neg Bool.false_ne_true, if_pos rfl]
    rw [← CONNSimple.Accepted_scale inst (D : ℚ) hDQ]
    constructor
    · rintro ⟨M_rig, hdisj, U, hU⟩
      let M : Fin inst.n → PlaneIsometry := fun i => PlaneIsometry.ofRigid (M_rig ⟨i.1, i.2⟩)
      have hdisj' : ∀ i j : Fin inst.n, i ≠ j → Disjoint (P_of M i).polyInt (P_of M j).polyInt := by
        intro i j hij
        rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
        exact hdisj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
      have hreg : (⋃ i : Fin inst.n, (P_of M i).polyRegion) =
          ⋃ i : Fin (inst.scale (D : ℚ) hDQ).n,
            (M_rig i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).region := by
        congr 1; funext i
        exact PlaneIsometry.polyRegion_mapSimplePolygon (M i) (instDP i).toSimplePolygon
      have hconn_int : IsConnected (_root_.interior (⋃ i : Fin inst.n, (P_of M i).polyRegion)) := by
        rw [hreg, ← hU, U.interior_polyRegion_eq]
        exact U.isConnected_polyInt
      have hconn := (segment_contact_graph_iff (by have := inst.hn; omega) (P_of M) hdisj').mp hconn_int
      refine ⟨M, fun _ _ => rfl, hdisj', hconn, fun _ => ⟨U, ?_⟩⟩
      rw [hreg]
      exact hU
    · rintro ⟨M, hrefl, hdisj, _, hsimple⟩
      have hrefl0 : ∀ i, (M i).refl = false := hrefl rfl
      rcases hsimple rfl with ⟨U, hU⟩
      refine ⟨fun i => (M ⟨i.1, i.2⟩).motion, ?_, U, ?_⟩
      · intro i j hij
        have hd := hdisj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
        change Disjoint (P_of M ⟨i.1, i.2⟩).polyInt (P_of M ⟨j.1, j.2⟩).polyInt at hd
        rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon] at hd
        have hM_app : ∀ k : Fin inst.n, (M k).apply = (M k).motion.apply := fun k => by
          funext x; simp [PlaneIsometry.apply, hrefl0 k]
        change Disjoint ((M ⟨i.1, i.2⟩).apply '' (instDP ⟨i.1, i.2⟩).interior)
                        ((M ⟨j.1, j.2⟩).apply '' (instDP ⟨j.1, j.2⟩).interior) at hd
        rwa [hM_app, hM_app] at hd
      · have hreg : (⋃ i : Fin inst.n, (P_of M i).polyRegion) =
            ⋃ i : Fin (inst.scale (D : ℚ) hDQ).n,
              (M ⟨i.1, i.2⟩).motion.apply '' ((inst.scale (D : ℚ) hDQ).pieces i).region := by
          congr 1; funext i
          rw [PlaneIsometry.polyRegion_mapSimplePolygon]
          change (M i).apply '' (instDP i).region = (M i).motion.apply '' (instDP i).region
          have hM_app : (M i).apply = (M i).motion.apply := by
            funext x; simp [PlaneIsometry.apply, hrefl0 i]
          rw [hM_app]
        rw [hU, hreg]
  · dsimp only [VariantAccepted]
    rw [if_pos rfl, if_neg Bool.false_ne_true]
    rw [← CONNRefl.Accepted_scale inst (D : ℚ) hDQ,
      CONNRefl.Accepted_iff_contactConnected (inst.scale (D : ℚ) hDQ)]
    constructor
    · rintro ⟨M, hdisj, hconn⟩
      let M' : Fin inst.n → PlaneIsometry := fun i => M ⟨i.1, i.2⟩
      refine ⟨M', ?_, (hdisj_iso_iff M').mp hdisj,
        contactConnected_of_eq rfl (fun _ => rfl) hconn, ?_⟩
      · intro h; cases h
      · intro h; cases h
    · rintro ⟨M, _, hdisj, hconn, _⟩
      refine ⟨fun i => M ⟨i.1, i.2⟩, (hdisj_iso_iff M).mpr hdisj,
        contactConnected_of_eq rfl (fun _ => rfl) hconn⟩
  · dsimp only [VariantAccepted]
    rw [if_pos rfl, if_pos rfl]
    rw [← CONNSimpleRefl.Accepted_scale inst (D : ℚ) hDQ]
    constructor
    · rintro ⟨M, hdisj, U, hU⟩
      let M' : Fin inst.n → PlaneIsometry := fun i => M ⟨i.1, i.2⟩
      have hdisj' : ∀ i j : Fin inst.n, i ≠ j → Disjoint (P_of M' i).polyInt (P_of M' j).polyInt := by
        intro i j hij
        rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
        exact hdisj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
      have hreg : (⋃ i : Fin inst.n, (P_of M' i).polyRegion) =
          ⋃ i : Fin (inst.scale (D : ℚ) hDQ).n,
            (M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).region := by
        congr 1; funext i
        exact PlaneIsometry.polyRegion_mapSimplePolygon (M' i) (instDP i).toSimplePolygon
      have hconn_int : IsConnected (_root_.interior (⋃ i : Fin inst.n, (P_of M' i).polyRegion)) := by
        rw [hreg, ← hU, U.interior_polyRegion_eq]
        exact U.isConnected_polyInt
      have hconn := (segment_contact_graph_iff (by have := inst.hn; omega) (P_of M') hdisj').mp hconn_int
      refine ⟨M', ?_, hdisj', hconn, fun _ => ⟨U, ?_⟩⟩
      · intro h; cases h
      · rw [hreg]; exact hU
    · rintro ⟨M, _, hdisj, _, hsimple⟩
      rcases hsimple rfl with ⟨U, hU⟩
      refine ⟨fun i => M ⟨i.1, i.2⟩, ?_, U, ?_⟩
      · intro i j hij
        have hd := hdisj ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
        rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon] at hd
        exact hd
      · have hreg : (⋃ i : Fin inst.n, (P_of M i).polyRegion) =
            ⋃ i : Fin (inst.scale (D : ℚ) hDQ).n,
              (M ⟨i.1, i.2⟩).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).region := by
          congr 1; funext i
          exact PlaneIsometry.polyRegion_mapSimplePolygon (M i) (instDP i).toSimplePolygon
        rw [hU, hreg]

/-- **Master Certificate Equivalence**:
Each of the four CONN variants `(allowRefl, reqSimple) ∈ Bool × Bool` is equivalent to the
existence of a bounded discrete/integer + radical length-product certificate `VariantCert`. -/
theorem variantAccepted_iff_cert (allowRefl reqSimple : Bool) (inst : ConnInstance) :
    VariantAccepted allowRefl reqSimple inst ↔ VariantCert allowRefl reqSimple inst := by
  rw [variantAccepted_iff_isometryAssembly allowRefl reqSimple inst]
  set N := normalizeConn inst
  set D := commonDenom inst
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast commonDenom_pos inst
  let instDP : Fin inst.n → RatSimplePolygon := (inst.scale (D : ℚ) hDQ).pieces
  constructor
  · rintro ⟨M₀, hrefl₀, hdisj₀, hconn₀, hsimple₀⟩
    let G : PlaneRigidMotion := (M₀ ⟨0, inst.hn⟩).motion.inv
    let M : Fin inst.n → PlaneIsometry := fun i => ⟨(M₀ i).refl, rigidComp G (M₀ i).motion⟩
    have hM_refl : ∀ i, (M i).refl = (M₀ i).refl := fun _ => rfl
    have hM0_motion : (M ⟨0, inst.hn⟩).motion = PlaneRigidMotion.id := by
      simpa [M, G] using rigidComp_inv_self (M₀ ⟨0, inst.hn⟩).motion
    have hM_apply : ∀ i x, (M i).apply x = G.apply ((M₀ i).apply x) := fun i x => by
      simp only [M, PlaneIsometry.apply, rigidComp_apply]
    have hdisj : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon (instDP i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon (instDP j).toSimplePolygon).polyInt := by
      intro i j hij
      rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
      change Disjoint ((fun x => (M i).apply x) '' (instDP i).interior)
                      ((fun x => (M j).apply x) '' (instDP j).interior)
      simp_rw [hM_apply, ← Set.image_image (f := (M₀ _).apply) (g := G.apply)]
      have hd := hdisj₀ i j hij
      rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon] at hd
      exact Set.disjoint_image_of_injective G.isometry.injective hd
    have hconn : contactConnected (fun i => (M i).mapSimplePolygon (instDP i).toSimplePolygon) := by
      have hadj : ∀ i j : Fin inst.n,
          contactAdj (fun k => (M₀ k).mapSimplePolygon (instDP k).toSimplePolygon) i j →
          contactAdj (fun k => (M k).mapSimplePolygon (instDP k).toSimplePolygon) i j := by
        intro i j ⟨hij, p, q, hpq, hseg⟩
        refine ⟨hij, G.apply p, G.apply q, fun h => hpq (G.isometry.injective h), ?_⟩
        rw [← G.image_segment]
        have hcar : ∀ k, ((M k).mapSimplePolygon (instDP k).toSimplePolygon).carrier =
            G.apply '' ((M₀ k).mapSimplePolygon (instDP k).toSimplePolygon).carrier := by
          intro k
          rw [PlaneIsometry.carrier_mapSimplePolygon, PlaneIsometry.carrier_mapSimplePolygon]
          ext y
          simp [Set.mem_image, hM_apply]
        rw [hcar i, hcar j, ← Set.image_inter G.isometry.injective]
        exact Set.image_mono hseg
      intro i j
      induction hconn₀ i j with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (hadj _ _ hstep)
    let τ : Fin N.n → Bool := fun i => (M i).refl
    have hτ_allow : allowRefl = false → ∀ i, τ i = false := fun h i => by
      simpa [τ, hM_refl] using hrefl₀ h i
    let pl1 : Placement N.n := rigidMotionsToPlacement (fun i => (M i).motion)
    have hpl1_t0 : pl1.t ⟨0, N.hn⟩ = 0 := by
      change planeToComplex (M ⟨0, inst.hn⟩).motion.trans = 0
      rw [hM0_motion]
      apply Complex.ext <;> simp [PlaneRigidMotion.id, planeToComplex]
    have hpl1_R0 : pl1.R ⟨0, N.hn⟩ = 1 := by
      change planeToComplex (M ⟨0, inst.hn⟩).motion.rot = 1
      rw [hM0_motion]
      apply Complex.ext <;> simp [PlaneRigidMotion.id, planeToComplex]
    have hpl1_acc : IsConnectedAssembly (N.withRefl τ) pl1 :=
      (isConnectedAssembly_withRefl_iff inst τ M (fun _ => rfl)).mpr ⟨hdisj, hconn⟩
    rcases contactTree_of_normalized_placement (N.withRefl τ) pl1 hpl1_R0 hpl1_acc with
      ⟨T₀, hR_stdZ, hT_contact⟩
    let T : BoundedContactTree (N.withRefl τ) := T₀.toBounded
    let z := T.toContactTree.stdZ
    have hz_eq : z = T₀.stdZ := funext fun j => T₀.stdZ_toBounded j
    have hz0 : z ⟨0, (N.withRefl τ).hn⟩ = 1 := T.toContactTree.stdZ_root
    have hz_ne0 : ∀ m, z m ≠ 0 := T.toContactTree.stdZ_ne_zero
    have hR_eq : ∀ i, pl1.R i = (z i).unitRot := fun i => by rw [hz_eq]; exact hR_stdZ i
    have hpl_eq : (⟨pl1.t, fun i => (z i).unitRot,
        fun i => GaussianInt.norm_unitRot _ (hz_ne0 i)⟩ : Placement (N.withRefl τ).n) = pl1 := by
      rcases pl1 with ⟨t_pl, R_pl, hRu_pl⟩
      congr 1
      funext i; exact (hR_eq i).symm
    have hdisj_T : InteriorDisjoint (N.withRefl τ)
        ⟨pl1.t, fun i => (z i).unitRot, fun i => GaussianInt.norm_unitRot _ (hz_ne0 i)⟩ := by
      rw [hpl_eq]; exact hpl1_acc.1
    have htree_T : ∀ j : Fin (N.withRefl τ).n, j ≠ ⟨0, (N.withRefl τ).hn⟩ →
        EdgesInContact (pl1.t (T.toContactTree.parent j)) (z (T.toContactTree.parent j)).unitRot
          (pl1.t j) (z j).unitRot (T.toContactTree.psiEdge j) (T.toContactTree.chiEdge j) := by
      intro j hj
      have hc := hT_contact j hj
      rwa [hR_eq (T₀.parent j), hR_eq j] at hc
    rcases lemma_2_7_complete_trans (N.withRefl τ) T.toContactTree z T.toContactTree.stdZ_aligns
        pl1.t hpl1_t0 hdisj_T htree_T with
      ⟨sides, x₀, hx₀, hζ₀, htrans₀⟩
    rcases exists_signTable_refinedPolytope N τ T.toContactTree z hz0 hz_ne0 sides hx₀ hζ₀ with
      ⟨st, x₁, hx₁, hζ₁, htrans₁⟩
    have htrans1_eq : vecToTrans (N.withRefl τ) x₁ = pl1.t := htrans₁.trans htrans₀
    have hst_realizes : RealizesSignTable N τ pl1.t z st := by
      rw [← htrans1_eq]
      exact realizesSignTable_of_mem_refinedPolytope N τ T.toContactTree z hz_ne0 sides st hx₁ hζ₁
    have hcyc_ex : reqSimple = true → ∃ (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges),
        validExposedCycle N st L cyc = true := by
      intro hrs
      rcases hsimple₀ hrs with ⟨U₀, hU₀⟩
      have ht_M : ∀ i : Fin inst.n, (M i).motion.trans = complexToPlane (pl1.t i) := fun i => by
        change (M i).motion.trans = complexToPlane (planeToComplex (M i).motion.trans)
        rw [complexToPlane_planeToComplex]
      have hR_M : ∀ i : Fin inst.n, (M i).motion.rot = complexToPlane (z i).unitRot := fun i => by
        rw [← hR_eq i]
        change (M i).motion.rot = complexToPlane (planeToComplex (M i).motion.rot)
        rw [complexToPlane_planeToComplex]
      rw [validExposedCycle_iff_exists_simplePolygon inst τ M (fun _ => rfl) pl1.t z hz_ne0
        ht_M hR_M st hst_realizes hdisj]
      refine ⟨G.mapSimplePolygon U₀, ?_⟩
      rw [PlaneRigidMotion.polyRegion_mapSimplePolygon, hU₀, Set.image_iUnion]
      congr 1; funext i
      rw [PlaneIsometry.polyRegion_mapSimplePolygon, PlaneIsometry.polyRegion_mapSimplePolygon]
      ext y
      simp [Set.mem_image, hM_apply]
    rcases (refinedPolytope_vertex_iff N τ T.toContactTree z T.toContactTree.stdZ_aligns sides st).mp
        ⟨x₁, hx₁, hζ₁⟩ with
      ⟨I, hdetZ, hxI_mem, hζI_pos⟩
    have hA_bnd : ∀ r c,
        |(refinedPolytopeA N τ T.toContactTree z sides st).submatrix I id r c| ≤
          (refinedMaxEntry N : ℤ) :=
      fun r c => refinedPolytopeA_entry_bound N τ T sides st (I r) c
    rcases (adjugate_inv_iff (one_le_refinedMaxEntry N) _ hA_bnd).mp hdetZ with
      ⟨Δ, C, hΔ_ge1, hΔ_le, hC_bnd, hmul⟩
    have hweak := (refined_row_cleared_iff N τ T sides st I C Δ hΔ_ge1 hmul).mp hxI_mem
    have hstrict := (refined_zeta_cleared_iff N τ T sides st I C Δ hΔ_ge1 hmul).mp hζI_pos
    exact ⟨τ, T, sides, st, I, Δ, C, hτ_allow, hΔ_ge1, hΔ_le, hC_bnd, hmul, hweak, hstrict, hcyc_ex⟩
  · rintro ⟨τ, T, sides, st, I, Δ, C, hτ_allow, hΔ_ge1, _, _, hmul, hweak, hstrict, hcyc_ex⟩
    let z := T.toContactTree.stdZ
    have hz_ne0 : ∀ m, z m ≠ 0 := T.toContactTree.stdZ_ne_zero
    let A := refinedPolytopeA N τ T.toContactTree z sides st
    let B := refinedPolytopeB N τ T.toContactTree z sides st
    let xI : Fin (2 * N.n - 1) → ℝ :=
      (((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id).map (Rat.cast (K := ℝ))
        |>.mulVec (ContactTree.muVec z)
    have hxI_mem : xI ∈ RefinedPolytope N τ T.toContactTree z sides st :=
      (refined_row_cleared_iff N τ T sides st I C Δ hΔ_ge1 hmul).mpr hweak
    have hζI_pos : 0 < vecToZeta (N.withRefl τ) xI :=
      (refined_zeta_cleared_iff N τ T sides st I C Δ hΔ_ge1 hmul).mpr hstrict
    have hxI_trans := refinedPolytope_subset_translationPolytope N τ T.toContactTree z sides st hxI_mem
    have hpl_acc := lemma_2_7_sound (N.withRefl τ) T.toContactTree z T.toContactTree.stdZ_aligns
      sides hxI_trans hζI_pos
    let pl : Placement (N.withRefl τ).n :=
      ⟨vecToTrans (N.withRefl τ) xI, fun i => (z i).unitRot,
        fun i => GaussianInt.norm_unitRot _ (hz_ne0 i)⟩
    let M : Fin inst.n → PlaneIsometry := fun i => ⟨τ i, (placementToRigidMotions pl) i⟩
    have hM_refl : ∀ i, (M i).refl = τ i := fun _ => rfl
    have hpl_eq : rigidMotionsToPlacement (fun i => (M i).motion) = pl :=
      rigidMotionsToPlacement_placementToRigidMotions pl
    have hconn_M := (isConnectedAssembly_withRefl_iff inst τ M hM_refl).mp (hpl_eq.symm ▸ hpl_acc)
    have hst_realizes : RealizesSignTable N τ pl.t z st :=
      realizesSignTable_of_mem_refinedPolytope N τ T.toContactTree z hz_ne0 sides st hxI_mem hζI_pos
    have hsimple_M : reqSimple = true → ∃ U : SimplePolygon,
        U.polyRegion = ⋃ i : Fin inst.n,
          ((M i).mapSimplePolygon (instDP i).toSimplePolygon).polyRegion := by
      intro hrs
      have ht_M : ∀ i : Fin inst.n, (M i).motion.trans = complexToPlane (pl.t i) := fun _ => rfl
      have hR_M : ∀ i : Fin inst.n, (M i).motion.rot = complexToPlane (z i).unitRot := fun _ => rfl
      rw [← validExposedCycle_iff_exists_simplePolygon inst τ M hM_refl pl.t z hz_ne0
        ht_M hR_M st hst_realizes hconn_M.1]
      exact hcyc_ex hrs
    exact ⟨M, hτ_allow, hconn_M.1, hconn_M.2, hsimple_M⟩

end MasterCert

end ConnLean

