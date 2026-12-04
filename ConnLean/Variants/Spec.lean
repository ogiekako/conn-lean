import ConnLean.Spec
import ConnLean.Section6Convex

/-!
# Variants of CONN Acceptance Predicates (`ConnLean.Variants.Spec`)

This file defines planar reflections, general isometries (`PlaneIsometry`), the complement of
polyRegion, and the five variant acceptance predicates (`CONNRefl`, `CONNSimple`, `CONNSimpleRefl`,
`CONNHoleFree`, `CONNHoleFreeRefl`) along with their fundamental relationships and contact graph
characterization.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## 1. Planar Reflection and General Isometries (`PlaneIsometry`) -/

/-- Planar reflection across the x-axis: `(x, y) ↦ (x, -y)`. -/
def planeReflectY (x : Plane) : Plane :=
  Plane.mk (x 0) (- x 1)

@[simp] lemma planeReflectY_zero (x : Plane) : planeReflectY x 0 = x 0 := rfl

@[simp] lemma planeReflectY_one (x : Plane) : planeReflectY x 1 = - x 1 := rfl

@[simp] lemma planeReflectY_involutive (x : Plane) : planeReflectY (planeReflectY x) = x := by
  ext i
  fin_cases i <;> simp [planeReflectY]

lemma planeReflectY_injective : Function.Injective planeReflectY := fun x y h => by
  rw [← planeReflectY_involutive x, ← planeReflectY_involutive y, h]

lemma planeReflectY_add (x y : Plane) : planeReflectY (x + y) = planeReflectY x + planeReflectY y := by
  ext i
  fin_cases i <;> simp [planeReflectY]
  ring

lemma planeReflectY_sub (x y : Plane) : planeReflectY (x - y) = planeReflectY x - planeReflectY y := by
  ext i
  fin_cases i <;> simp [planeReflectY]
  ring

lemma planeReflectY_smul (c : ℝ) (x : Plane) : planeReflectY (c • x) = c • planeReflectY x := by
  ext i
  fin_cases i <;> simp [planeReflectY]

@[simp] lemma norm_planeReflectY (x : Plane) : ‖planeReflectY x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- `planeReflectY` is an isometry. -/
theorem isometry_planeReflectY : Isometry planeReflectY := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← planeReflectY_sub, norm_planeReflectY]

@[simp] lemma det_planeReflectY (u v : Plane) :
    Schoenflies.Plane.det (planeReflectY u) (planeReflectY v) = - Schoenflies.Plane.det u v := by
  simp [Schoenflies.Plane.det, planeReflectY]
  ring

lemma image_planeReflectY_segment (a b : Plane) :
    planeReflectY '' segment ℝ a b = segment ℝ (planeReflectY a) (planeReflectY b) := by
  ext y
  simp only [Set.mem_image, segment_eq_image' ℝ]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [planeReflectY_add, planeReflectY_smul, planeReflectY_sub]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨a + t • (b - a), ⟨t, ht, rfl⟩, ?_⟩
    rw [planeReflectY_add, planeReflectY_smul, planeReflectY_sub]

/-- Conditional reflection: reflect if `refl` is true, else identity. -/
def planeCondReflect (refl : Bool) (x : Plane) : Plane :=
  if refl then planeReflectY x else x

@[simp] lemma planeCondReflect_false (x : Plane) : planeCondReflect false x = x := rfl

@[simp] lemma planeCondReflect_true (x : Plane) : planeCondReflect true x = planeReflectY x := rfl

@[simp] lemma planeCondReflect_involutive (b : Bool) (x : Plane) :
    planeCondReflect b (planeCondReflect b x) = x := by
  cases b <;> simp

lemma planeCondReflect_injective (b : Bool) : Function.Injective (planeCondReflect b) := by
  cases b
  · exact Function.injective_id
  · exact planeReflectY_injective

lemma planeCondReflect_smul (b : Bool) (c : ℝ) (x : Plane) :
    planeCondReflect b (c • x) = c • planeCondReflect b x := by
  cases b
  · rfl
  · exact planeReflectY_smul c x

lemma planeCondReflect_compose (b₁ b₂ : Bool) (x : Plane) :
    planeCondReflect b₁ (planeCondReflect b₂ x) = planeCondReflect (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂ <;> simp

theorem isometry_planeCondReflect (b : Bool) : Isometry (planeCondReflect b) := by
  cases b
  · exact isometry_id
  · exact isometry_planeReflectY

/-- Conjugate a rigid motion by `planeReflectY`. -/
def PlaneRigidMotion.conjReflectY (R : PlaneRigidMotion) : PlaneRigidMotion where
  rot := Plane.mk (R.rot 0) (- R.rot 1)
  rot_unit := by simp; exact R.rot_unit
  trans := planeReflectY R.trans

lemma PlaneRigidMotion.planeReflectY_apply (R : PlaneRigidMotion) (x : Plane) :
    planeReflectY (R.apply x) = R.conjReflectY.apply (planeReflectY x) := by
  ext i
  fin_cases i <;> simp [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply,
    PlaneRigidMotion.conjReflectY, planeReflectY]
  ring

lemma PlaneRigidMotion.planeCondReflect_apply (b : Bool) (R : PlaneRigidMotion) (x : Plane) :
    planeCondReflect b (R.apply x) =
      (if b then R.conjReflectY else R).apply (planeCondReflect b x) := by
  cases b
  · rfl
  · exact R.planeReflectY_apply x

/-- Scale the translation component of a `PlaneRigidMotion` by `c`. -/
def PlaneRigidMotion.scaleTrans (c : ℝ) (R : PlaneRigidMotion) : PlaneRigidMotion where
  rot := R.rot
  rot_unit := R.rot_unit
  trans := c • R.trans

lemma PlaneRigidMotion.scaleTrans_apply (c : ℝ) (R : PlaneRigidMotion) (x : Plane) :
    (R.scaleTrans c).apply (c • x) = c • R.apply x := by
  ext k
  fin_cases k <;> simp [PlaneRigidMotion.scaleTrans, PlaneRigidMotion.apply,
    PlaneRigidMotion.rotApply] <;> ring

lemma PlaneRigidMotion.scaleTrans_inv_apply (c : ℝ) (hc : c ≠ 0) (R : PlaneRigidMotion) (x : Plane) :
    (R.scaleTrans c⁻¹).apply x = c⁻¹ • R.apply (c • x) := by
  ext k
  fin_cases k <;> simp [PlaneRigidMotion.scaleTrans, PlaneRigidMotion.apply,
    PlaneRigidMotion.rotApply] <;> field_simp [hc]

/-- A general plane isometry consisting of an optional reflection and a rigid motion. -/
structure PlaneIsometry where
  refl : Bool
  motion : PlaneRigidMotion

namespace PlaneIsometry

/-- Apply a `PlaneIsometry` to a point. -/
def apply (M : PlaneIsometry) (x : Plane) : Plane :=
  M.motion.apply (planeCondReflect M.refl x)

/-- Embed a rigid motion into a `PlaneIsometry` (with `refl = false`). -/
def ofRigid (M : PlaneRigidMotion) : PlaneIsometry := ⟨false, M⟩

@[simp] lemma ofRigid_apply (M : PlaneRigidMotion) (x : Plane) : (ofRigid M).apply x = M.apply x := rfl

/-- Every `PlaneIsometry` is an isometry. -/
theorem isometry (M : PlaneIsometry) : Isometry M.apply :=
  M.motion.isometry.comp (isometry_planeCondReflect M.refl)

/-- Inverse of a `PlaneIsometry`. -/
def inv (M : PlaneIsometry) : PlaneIsometry where
  refl := M.refl
  motion := if M.refl then M.motion.inv.conjReflectY else M.motion.inv

theorem left_inv (M : PlaneIsometry) (x : Plane) : M.inv.apply (M.apply x) = x := by
  cases h : M.refl
  · simp [apply, inv, h, M.motion.left_inv]
  · simp [apply, inv, h, ← M.motion.inv.planeReflectY_apply, M.motion.left_inv]

theorem right_inv (M : PlaneIsometry) (x : Plane) : M.apply (M.inv.apply x) = x := by
  cases h : M.refl
  · simp [apply, inv, h, M.motion.right_inv]
  · simp [apply, inv, h, ← M.motion.inv.planeReflectY_apply, M.motion.right_inv]

/-- Composition of two `PlaneIsometries`. -/
def comp (M₁ M₂ : PlaneIsometry) : PlaneIsometry where
  refl := xor M₁.refl M₂.refl
  motion := M₁.motion.comp (if M₁.refl then M₂.motion.conjReflectY else M₂.motion)

@[simp] lemma comp_apply (M₁ M₂ : PlaneIsometry) (x : Plane) :
    (M₁.comp M₂).apply x = M₁.apply (M₂.apply x) := by
  dsimp [apply, comp]
  rw [M₁.motion.comp_apply, ← planeCondReflect_compose M₁.refl M₂.refl x,
    ← M₂.motion.planeCondReflect_apply M₁.refl]

/-- Homeomorphism corresponding to a `PlaneIsometry`. -/
def toHomeomorph (M : PlaneIsometry) : Plane ≃ₜ Plane where
  toFun := M.apply
  invFun := M.inv.apply
  left_inv := M.left_inv
  right_inv := M.right_inv
  continuous_toFun := M.isometry.continuous
  continuous_invFun := M.inv.isometry.continuous

/-- Reflect a closed polygon across the x-axis. -/
def reflectClosedPolygon {m : ℕ} (P : Schoenflies.ClosedPolygon m) : Schoenflies.ClosedPolygon m where
  vertex i := planeReflectY (P.vertex i)
  vertex_inj := planeReflectY_injective.comp P.vertex_inj
  edges_meet i j hij := by
    rw [← image_planeReflectY_segment, ← image_planeReflectY_segment,
      ← Set.image_inter planeReflectY_injective]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases P.edges_meet i j hij hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  corner i := by
    rw [← planeReflectY_sub, ← planeReflectY_sub, det_planeReflectY]
    exact neg_ne_zero.2 (P.corner i)

lemma carrier_reflectClosedPolygon {m : ℕ} (P : Schoenflies.ClosedPolygon m) :
    (reflectClosedPolygon P).carrier = planeReflectY '' P.carrier := by
  simp only [ClosedPolygon.carrier, ClosedPolygon.edge, reflectClosedPolygon, Set.image_iUnion,
    image_planeReflectY_segment]

/-- Map a `SimplePolygon` by a `PlaneIsometry`. -/
def mapSimplePolygon (M : PlaneIsometry) (P : SimplePolygon) : SimplePolygon :=
  if M.refl then M.motion.mapSimplePolygon ⟨P.m, reflectClosedPolygon P.poly⟩
  else M.motion.mapSimplePolygon P

@[simp] lemma carrier_mapSimplePolygon (M : PlaneIsometry) (P : SimplePolygon) :
    (M.mapSimplePolygon P).carrier = M.apply '' P.carrier := by
  cases h : M.refl
  · dsimp only [mapSimplePolygon]
    rw [if_neg (by simp [h])]
    simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
      PlaneRigidMotion.carrier_mapClosedPolygon]
    ext y; simp [apply, h]
  · dsimp only [mapSimplePolygon]
    rw [if_pos h]
    simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
      PlaneRigidMotion.carrier_mapClosedPolygon, carrier_reflectClosedPolygon, Set.image_image]
    ext y; simp [apply, h]

lemma isBounded_image_iff (M : PlaneIsometry) (S : Set Plane) :
    IsBounded (M.apply '' S) ↔ IsBounded S := by
  constructor
  · intro h
    have hpre : M.inv.apply '' (M.apply '' S) = S := by
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [M.left_inv]
      · intro hx; exact ⟨M.apply x, ⟨x, hx, rfl⟩, M.left_inv x⟩
    rw [← hpre]
    exact M.inv.isometry.lipschitz.isBounded_image h
  · exact M.isometry.lipschitz.isBounded_image

lemma connectedComponentIn_image (M : PlaneIsometry) {S : Set Plane} {x : Plane}
    (hx : x ∈ S) :
    connectedComponentIn (M.apply '' S) (M.apply x) = M.apply '' connectedComponentIn S x :=
  (M.toHomeomorph.image_connectedComponentIn hx).symm

@[simp] lemma polyInt_mapSimplePolygon (M : PlaneIsometry) (P : SimplePolygon) :
    (M.mapSimplePolygon P).polyInt = M.apply '' P.polyInt := by
  ext y
  rw [← M.right_inv y]
  set x := M.inv.apply y
  have himg : M.apply '' P.poly.carrierᶜ = (M.apply '' P.poly.carrier)ᶜ := by
    ext z
    rw [← M.right_inv z]
    simp [M.isometry.injective.eq_iff]
  have hcar : (M.mapSimplePolygon P).poly.carrier = M.apply '' P.poly.carrier :=
    M.carrier_mapSimplePolygon P
  simp only [SimplePolygon.polyInt, hcar, Schoenflies.mem_inside_iff, Set.mem_image,
    M.isometry.injective.eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    rw [← himg, M.connectedComponentIn_image hx, M.isBounded_image_iff] at hb
    exact hb
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    rw [← himg, M.connectedComponentIn_image hx, M.isBounded_image_iff]
    exact hb

@[simp] lemma polyRegion_mapSimplePolygon (M : PlaneIsometry) (P : SimplePolygon) :
    (M.mapSimplePolygon P).polyRegion = M.apply '' P.polyRegion := by
  simp only [SimplePolygon.polyRegion, M.polyInt_mapSimplePolygon]
  exact (M.toHomeomorph.image_closure P.polyInt).symm

/-- Scale the translation component of a `PlaneIsometry` by `c`. -/
def scaleTrans (c : ℝ) (M : PlaneIsometry) : PlaneIsometry where
  refl := M.refl
  motion := M.motion.scaleTrans c

lemma scaleTrans_apply (c : ℝ) (M : PlaneIsometry) (x : Plane) :
    (M.scaleTrans c).apply (c • x) = c • M.apply x := by
  dsimp [apply, scaleTrans]
  rw [planeCondReflect_smul, M.motion.scaleTrans_apply]

lemma scaleTrans_inv_apply (c : ℝ) (hc : c ≠ 0) (M : PlaneIsometry) (x : Plane) :
    (M.scaleTrans c⁻¹).apply x = c⁻¹ • M.apply (c • x) := by
  dsimp [apply, scaleTrans]
  rw [planeCondReflect_smul, ← M.motion.scaleTrans_inv_apply c hc]

/-- Classification of planar isometries: every `Isometry f` of `Plane` is represented by
a `PlaneIsometry`. -/
theorem of_isometry (f : Plane → Plane) (hf : Isometry f) :
    ∃ M : PlaneIsometry, ∀ x, f x = M.apply x := by
  let g : Plane → Plane := fun x => f x - f 0
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hg_iso : Isometry g := by
    rw [isometry_iff_dist_eq]
    intro x y
    simpa [g, dist_eq_norm] using hf.dist_eq x y
  let u : Plane := g (Plane.mk 1 0)
  have hu_norm : ‖u‖ = 1 := by
    have hd : dist u 0 = dist (Plane.mk 1 0) 0 := by
      simpa [u, hg0] using hg_iso.dist_eq (Plane.mk 1 0) 0
    rw [dist_zero_right, dist_zero_right] at hd
    have h10 : ‖Plane.mk 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    exact hd.trans h10
  have hu_unit : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  let R₀ : PlaneRigidMotion := ⟨Plane.mk (u 0) (- u 1), by simp; exact hu_unit, 0⟩
  let h : Plane → Plane := fun x => R₀.rotApply (g x)
  have hR₀_eq : ∀ z, R₀.apply z = R₀.rotApply z := fun z => by
    simp [PlaneRigidMotion.apply, R₀]
  have hh_iso : Isometry h := by
    have : h = R₀.apply ∘ g := funext fun x => (hR₀_eq (g x)).symm
    rw [this]
    exact R₀.isometry.comp hg_iso
  have hh0 : h 0 = 0 := by
    simp [h, hg0, PlaneRigidMotion.rotApply]
  have hh10 : h (Plane.mk 1 0) = Plane.mk 1 0 := by
    ext i
    fin_cases i
    · simp [h, u, R₀, PlaneRigidMotion.rotApply]
      linear_combination hu_unit
    · simp [h, u, R₀, PlaneRigidMotion.rotApply]
      ring
  have hdist_sq : ∀ a b : Plane, dist (h a) (h b) ^ 2 = dist a b ^ 2 := fun a b => by
    rw [hh_iso.dist_eq a b]
  have hnorm_sq : ∀ p q : Plane, dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let v : Plane := h (Plane.mk 0 1)
  have hv_norm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := hdist_sq (Plane.mk 0 1) 0
    rw [hh0, hnorm_sq, hnorm_sq] at this
    simpa [v] using this
  have hv_10 : (v 0 - 1) ^ 2 + v 1 ^ 2 = 2 := by
    have := hdist_sq (Plane.mk 0 1) (Plane.mk 1 0)
    rw [hh10, hnorm_sq, hnorm_sq] at this
    simp at this
    linarith
  have hv0 : v 0 = 0 := by linarith
  have hv1_sq : v 1 ^ 2 = 1 := by
    rw [hv0] at hv_norm
    linarith
  have hcoord : ∀ x : Plane, h x 0 = x 0 ∧ v 1 * h x 1 = x 1 := by
    intro x
    have h0 : h x 0 ^ 2 + h x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      have := hdist_sq x 0
      rw [hh0, hnorm_sq, hnorm_sq] at this
      simpa using this
    have h1 : (h x 0 - 1) ^ 2 + h x 1 ^ 2 = (x 0 - 1) ^ 2 + x 1 ^ 2 := by
      have := hdist_sq x (Plane.mk 1 0)
      rw [hh10, hnorm_sq, hnorm_sq] at this
      simpa using this
    have hx0 : h x 0 = x 0 := by linarith
    have h2 : (h x 0 - v 0) ^ 2 + (h x 1 - v 1) ^ 2 = (x 0 - 0) ^ 2 + (x 1 - 1) ^ 2 := by
      have := hdist_sq x (Plane.mk 0 1)
      rw [hnorm_sq, hnorm_sq] at this
      simpa [v] using this
    rw [hx0, hv0] at h2
    have hy1_sq : h x 1 ^ 2 = x 1 ^ 2 := by linear_combination h0 - (h x 0 + x 0) * hx0
    have hx1 : v 1 * h x 1 = x 1 := by
      have hlin : -2 * (v 1 * h x 1) = -2 * x 1 := by linear_combination h2 - hy1_sq - hv1_sq
      linarith
    exact ⟨hx0, hx1⟩
  have hinv_rot : ∀ z, R₀.inv.apply (R₀.apply z) = z := R₀.left_inv
  rcases sq_eq_one_iff.1 hv1_sq with hv1 | hv1
  · refine ⟨⟨false, ⟨R₀.inv.rot, R₀.inv.rot_unit, f 0⟩⟩, fun x => ?_⟩
    have hhx : h x = x := by
      ext i
      fin_cases i
      · exact (hcoord x).1
      · simpa [hv1] using (hcoord x).2
    have hgx : g x = R₀.inv.rotApply x := by
      have h1 := hinv_rot (g x)
      rw [hR₀_eq, show R₀.rotApply (g x) = h x from rfl, hhx] at h1
      have htrans0 : R₀.inv.trans = 0 := by
        ext i; fin_cases i <;> simp [PlaneRigidMotion.inv, R₀]
      simpa [PlaneRigidMotion.apply, htrans0] using h1.symm
    have hfx : f x = g x + f 0 := by simp [g]
    rw [hfx, hgx]
    rfl
  · refine ⟨⟨true, ⟨R₀.inv.rot, R₀.inv.rot_unit, f 0⟩⟩, fun x => ?_⟩
    have hhx : h x = planeReflectY x := by
      ext i
      fin_cases i
      · exact (hcoord x).1
      · have := (hcoord x).2
        rw [hv1] at this
        simp [planeReflectY]
        linarith
    have hgx : g x = R₀.inv.rotApply (planeReflectY x) := by
      have h1 := hinv_rot (g x)
      rw [hR₀_eq, show R₀.rotApply (g x) = h x from rfl, hhx] at h1
      have htrans0 : R₀.inv.trans = 0 := by
        ext i; fin_cases i <;> simp [PlaneRigidMotion.inv, R₀]
      simpa [PlaneRigidMotion.apply, htrans0] using h1.symm
    have hfx : f x = g x + f 0 := by simp [g]
    rw [hfx, hgx]
    rfl

end PlaneIsometry

/-! ## 2. Complement of `SimplePolygon.polyRegion` & Scaling `SimplePolygon` -/

theorem SimplePolygon.compl_polyRegion_eq_outside (U : SimplePolygon) :
    (U.polyRegion)ᶜ = Schoenflies.outside U.carrier := by
  ext x
  rw [SimplePolygon.polyRegion_eq_union]
  simp only [Set.mem_compl_iff, Set.mem_union, not_or]
  constructor
  · rintro ⟨hnot_in, hnot_car⟩
    have hmem : x ∈ Schoenflies.inside U.carrier ∪ Schoenflies.outside U.carrier := by
      rw [Schoenflies.inside_union_outside]
      exact hnot_car
    exact hmem.resolve_left hnot_in
  · intro hout
    refine ⟨Set.disjoint_right.1 Schoenflies.disjoint_inside_outside hout, ?_⟩
    have hmem : x ∈ (U.carrier)ᶜ := by
      rw [← Schoenflies.inside_union_outside]
      exact Or.inr hout
    exact hmem

theorem SimplePolygon.isConnected_compl_polyRegion (U : SimplePolygon) :
    IsConnected (U.polyRegion)ᶜ := by
  rw [SimplePolygon.compl_polyRegion_eq_outside]
  exact U.poly.isSeparating_carrier.isConnected_outside

private lemma image_smul_segment_plane (c : ℝ) (a b : Plane) :
    (fun x : Plane => c • x) '' segment ℝ a b = segment ℝ (c • a) (c • b) := by
  ext y
  simp only [Set.mem_image, segment_eq_image, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [smul_add, smul_comm, smul_comm c t]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, ?_⟩
    rw [smul_add, smul_comm, smul_comm c t]

private lemma isBounded_image_smul_plane (c : ℝ) {S : Set Plane} (hS : IsBounded S) :
    IsBounded ((fun x : Plane => c • x) '' S) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hS ⊢
  rcases hS with ⟨R, hR⟩
  refine ⟨|c| * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have h2 : ‖x‖ ≤ max R 0 := le_trans h1 (le_max_left R 0)
  simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using
    mul_le_mul_of_nonneg_left h2 (abs_nonneg c)

/-- Uniform nonzero real dilation of a `SimplePolygon`. -/
noncomputable def SimplePolygon.scale (c : ℝ) (hc : c ≠ 0) (U : SimplePolygon) : SimplePolygon where
  m := U.m
  poly :=
    { vertex := fun i => c • U.poly.vertex i
      vertex_inj := fun i j hij => U.poly.vertex_inj (smul_right_injective Plane hc hij)
      edges_meet := fun i j hij => by
        have himg : ∀ k, segment ℝ (c • U.poly.vertex k) (c • U.poly.vertex (k + 1)) =
            (fun x : Plane => c • x) '' U.poly.edge k := fun k => by
          rw [ClosedPolygon.edge]
          exact (image_smul_segment_plane c (U.poly.vertex k) (U.poly.vertex (k + 1))).symm
        rw [himg i, himg j, ← Set.image_inter (smul_right_injective Plane hc)]
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        rcases U.poly.edges_meet i j hij hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      corner := fun i => by
        have hsub1 : c • U.poly.vertex (i - 1) - c • U.poly.vertex i =
            c • (U.poly.vertex (i - 1) - U.poly.vertex i) := (smul_sub _ _ _).symm
        have hsub2 : c • U.poly.vertex (i + 1) - c • U.poly.vertex i =
            c • (U.poly.vertex (i + 1) - U.poly.vertex i) := (smul_sub _ _ _).symm
        rw [hsub1, hsub2, Plane.det_smul_left, Plane.det_smul_right]
        exact mul_ne_zero hc (mul_ne_zero hc (U.poly.corner i)) }

lemma SimplePolygon.carrier_scale (c : ℝ) (hc : c ≠ 0) (U : SimplePolygon) :
    (U.scale c hc).carrier = (fun x : Plane => c • x) '' U.carrier := by
  simp only [SimplePolygon.carrier, SimplePolygon.scale, ClosedPolygon.carrier,
    ClosedPolygon.edge, Set.image_iUnion]
  congr 1; funext i
  exact (image_smul_segment_plane c (U.poly.vertex i) (U.poly.vertex (i + 1))).symm

lemma SimplePolygon.polyInt_scale (c : ℝ) (hc : c ≠ 0) (U : SimplePolygon) :
    (U.scale c hc).polyInt = (fun x : Plane => c • x) '' U.polyInt := by
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero c hc
  have himg_compl : (fun x : Plane => c • x) '' U.poly.carrierᶜ =
      ((fun x : Plane => c • x) '' U.poly.carrier)ᶜ := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hx ((smul_right_injective Plane hc hyx) ▸ hy)
    · intro hz
      refine ⟨c⁻¹ • z, fun hmem => hz ⟨c⁻¹ • z, hmem, smul_inv_smul₀ hc z⟩,
        smul_inv_smul₀ hc z⟩
  have hbdd_iff : ∀ S : Set Plane, IsBounded ((fun x : Plane => c • x) '' S) ↔ IsBounded S := by
    intro S
    constructor
    · intro h
      have hpre : (fun x : Plane => c⁻¹ • x) '' ((fun x : Plane => c • x) '' S) = S := by
        ext x; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [inv_smul_smul₀ hc]
        · intro hx; exact ⟨c • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hc x⟩
      rw [← hpre]
      exact isBounded_image_smul_plane c⁻¹ h
    · exact isBounded_image_smul_plane c
  ext y
  have hy_eq : y = c • (c⁻¹ • y) := (smul_inv_smul₀ hc y).symm
  rw [hy_eq]
  set x := c⁻¹ • y
  have hcar : (U.scale c hc).poly.carrier = (fun z : Plane => c • z) '' U.poly.carrier :=
    U.carrier_scale c hc
  simp only [SimplePolygon.polyInt, hcar, Schoenflies.mem_inside_iff, Set.mem_image,
    (smul_right_injective Plane hc).eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have hcomp : connectedComponentIn ((fun z : Plane => c • z) '' U.poly.carrierᶜ) (c • x) =
        (fun z : Plane => c • z) '' connectedComponentIn U.poly.carrierᶜ x :=
      (f.image_connectedComponentIn hx).symm
    rw [← himg_compl, hcomp] at hb
    exact (hbdd_iff _).mp hb
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have hcomp : connectedComponentIn ((fun z : Plane => c • z) '' U.poly.carrierᶜ) (c • x) =
        (fun z : Plane => c • z) '' connectedComponentIn U.poly.carrierᶜ x :=
      (f.image_connectedComponentIn hx).symm
    rw [← himg_compl, hcomp]
    exact (hbdd_iff _).mpr hb

lemma SimplePolygon.polyRegion_scale (c : ℝ) (hc : c ≠ 0) (U : SimplePolygon) :
    (U.scale c hc).polyRegion = (fun x : Plane => c • x) '' U.polyRegion := by
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero c hc
  change closure (U.scale c hc).polyInt = f '' closure U.polyInt
  rw [U.polyInt_scale c hc]
  exact (f.image_closure U.polyInt).symm

/-! ## 3. Five Variant Acceptance Predicates on `ConnInstance` -/

namespace CONNRefl
/-- Variant 1: `CONNRefl` (rigid motion + reflection, connected interior union). -/
def Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneIsometry,
    (∀ i j, i ≠ j → Disjoint ((M i).apply '' (inst.pieces i).interior) ((M j).apply '' (inst.pieces j).interior)) ∧
    IsConnected (_root_.interior (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region))
end CONNRefl

namespace CONNSimple
/-- Variant 2: `CONNSimple` (rigid motion only, enclosed by a simple polygon). -/
def Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneRigidMotion,
    (∀ i j, i ≠ j → Disjoint ((M i).apply '' (inst.pieces i).interior) ((M j).apply '' (inst.pieces j).interior)) ∧
    ∃ U : SimplePolygon, U.polyRegion = ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region
end CONNSimple

namespace CONNSimpleRefl
/-- Variant 3: `CONNSimpleRefl` (rigid motion + reflection, enclosed by a simple polygon). -/
def Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneIsometry,
    (∀ i j, i ≠ j → Disjoint ((M i).apply '' (inst.pieces i).interior) ((M j).apply '' (inst.pieces j).interior)) ∧
    ∃ U : SimplePolygon, U.polyRegion = ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region
end CONNSimpleRefl

namespace CONNHoleFree
/-- Variant 4: `CONNHoleFree` (rigid motion only, connected interior and hole-free complement). -/
def Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneRigidMotion,
    (∀ i j, i ≠ j → Disjoint ((M i).apply '' (inst.pieces i).interior) ((M j).apply '' (inst.pieces j).interior)) ∧
    IsConnected (_root_.interior (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region)) ∧
    IsConnected (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region)ᶜ
end CONNHoleFree

namespace CONNHoleFreeRefl
/-- Variant 5: `CONNHoleFreeRefl` (rigid motion + reflection, connected interior and hole-free). -/
def Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneIsometry,
    (∀ i j, i ≠ j → Disjoint ((M i).apply '' (inst.pieces i).interior) ((M j).apply '' (inst.pieces j).interior)) ∧
    IsConnected (_root_.interior (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region)) ∧
    IsConnected (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region)ᶜ
end CONNHoleFreeRefl

/-! ## 4. Immediate Implications & Contact-Graph Characterization -/

theorem CONN.to_refl {inst : ConnInstance} (h : CONN.Accepted inst) : CONNRefl.Accepted inst := by
  obtain ⟨M, hdisj, hconn⟩ := h
  exact ⟨fun i => PlaneIsometry.ofRigid (M i), hdisj, hconn⟩

theorem CONNSimple.to_holeFree {inst : ConnInstance} (h : CONNSimple.Accepted inst) :
    CONNHoleFree.Accepted inst := by
  obtain ⟨M, hdisj, U, hU⟩ := h
  refine ⟨M, hdisj, ?_, ?_⟩
  · rw [← hU, U.interior_polyRegion_eq]
    exact U.isConnected_polyInt
  · rw [← hU]
    exact U.isConnected_compl_polyRegion

theorem CONNSimpleRefl.to_holeFreeRefl {inst : ConnInstance} (h : CONNSimpleRefl.Accepted inst) :
    CONNHoleFreeRefl.Accepted inst := by
  obtain ⟨M, hdisj, U, hU⟩ := h
  refine ⟨M, hdisj, ?_, ?_⟩
  · rw [← hU, U.interior_polyRegion_eq]
    exact U.isConnected_polyInt
  · rw [← hU]
    exact U.isConnected_compl_polyRegion

theorem CONNSimple.to_simpleRefl {inst : ConnInstance} (h : CONNSimple.Accepted inst) :
    CONNSimpleRefl.Accepted inst := by
  obtain ⟨M, hdisj, U, hU⟩ := h
  exact ⟨fun i => PlaneIsometry.ofRigid (M i), hdisj, U, hU⟩

theorem CONNHoleFree.to_conn {inst : ConnInstance} (h : CONNHoleFree.Accepted inst) :
    CONN.Accepted inst := by
  obtain ⟨M, hdisj, hconn, _⟩ := h
  exact ⟨M, hdisj, hconn⟩

theorem CONNHoleFreeRefl.to_connRefl {inst : ConnInstance} (h : CONNHoleFreeRefl.Accepted inst) :
    CONNRefl.Accepted inst := by
  obtain ⟨M, hdisj, hconn, _⟩ := h
  exact ⟨M, hdisj, hconn⟩

theorem CONNSimple.to_conn {inst : ConnInstance} (h : CONNSimple.Accepted inst) :
    CONN.Accepted inst :=
  CONNHoleFree.to_conn (CONNSimple.to_holeFree h)

theorem CONNRefl.Accepted_iff_contactConnected (inst : ConnInstance) :
    CONNRefl.Accepted inst ↔
      ∃ M : Fin inst.n → PlaneIsometry,
        (∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt) ∧
        contactConnected (fun i => (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon) := by
  unfold CONNRefl.Accepted
  constructor <;> rintro ⟨M, hdisj, hconn⟩
  · have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt := by
      intro i j hij
      rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneIsometry.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    rw [← hreg] at hconn
    exact ⟨M, hdisj', (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj').mp hconn⟩
  · have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).apply '' (inst.pieces i).interior)
                 ((M j).apply '' (inst.pieces j).interior) := by
      intro i j hij
      change Disjoint ((M i).apply '' (inst.pieces i).toSimplePolygon.polyInt)
                      ((M j).apply '' (inst.pieces j).toSimplePolygon.polyInt)
      rw [← PlaneIsometry.polyInt_mapSimplePolygon, ← PlaneIsometry.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneIsometry.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    refine ⟨M, hdisj', ?_⟩
    rw [← hreg]
    exact (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj).mpr hconn

section ScalingHelpers

private lemma image_inv_scale_eq {c : ℝ} (hc : c ≠ 0) {app app' : Plane → Plane}
    (hcomm : ∀ x, app' x = c⁻¹ • app (c • x)) (S : Set Plane) :
    app' '' S = (Homeomorph.smulOfNeZero c hc).symm '' (app '' ((fun x : Plane => c • x) '' S)) := by
  ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨app (c • x), ⟨c • x, ⟨x, hx, rfl⟩, rfl⟩, (hcomm x).symm⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, hcomm x⟩

private lemma image_fwd_scale_eq {c : ℝ} {app app' : Plane → Plane}
    (hcomm : ∀ x, app' (c • x) = c • app x) (S : Set Plane) :
    app' '' ((fun x : Plane => c • x) '' S) = (fun x : Plane => c • x) '' (app '' S) := by
  ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨app x, ⟨x, hx, rfl⟩, (hcomm x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, hcomm x⟩

private lemma isConnected_compl_image_homeo (f : Plane ≃ₜ Plane) {S : Set Plane}
    (hS : IsConnected Sᶜ) : IsConnected (f '' S)ᶜ := by
  rw [← Set.image_compl_eq f.bijective]
  exact hS.image f f.continuous.continuousOn

end ScalingHelpers

theorem CONNRefl.Accepted_scale (inst : ConnInstance) (c : ℚ) (hc : 0 < c) :
    CONNRefl.Accepted (inst.scale c hc) ↔ CONNRefl.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  constructor
  · rintro ⟨M, hdisj, hconn⟩
    dsimp only [ConnInstance.scale] at M hdisj hconn
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)⁻¹
    have himg : ∀ i S, (M' i).apply '' S = f.symm '' ((M i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S)) :=
      fun i S => image_inv_scale_eq hcR ((M i).scaleTrans_inv_apply (c : ℝ) hcR) S
    refine ⟨M', fun i j hij => ?_, ?_⟩
    · rw [himg i, himg j]
      have h1 := hdisj i j hij
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
          f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.pieces i).scale c hc).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← f.symm.image_interior]
      exact hconn.image _ f.symm.continuous.continuousOn
  · rintro ⟨M, hdisj, hconn⟩
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)
    have himg : ∀ i S, (M' i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S) =
        (fun x : Plane => (c : ℝ) • x) '' ((M i).apply '' S) :=
      fun i S => image_fwd_scale_eq ((M i).scaleTrans_apply (c : ℝ)) S
    refine ⟨M', fun i j hij => ?_, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale, himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
          f '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        dsimp only [ConnInstance.scale]
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← f.image_interior]
      exact hconn.image _ f.continuous.continuousOn

theorem CONNSimple.Accepted_scale (inst : ConnInstance) (c : ℚ) (hc : 0 < c) :
    CONNSimple.Accepted (inst.scale c hc) ↔ CONNSimple.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  constructor
  · rintro ⟨M, hdisj, U, hU⟩
    dsimp only [ConnInstance.scale] at M hdisj hU
    let M' : Fin inst.n → PlaneRigidMotion := fun i => (M i).scaleTrans (c : ℝ)⁻¹
    have himg : ∀ i S, (M' i).apply '' S = f.symm '' ((M i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S)) :=
      fun i S => image_inv_scale_eq hcR ((M i).scaleTrans_inv_apply (c : ℝ) hcR) S
    refine ⟨M', fun i j hij => ?_, U.scale (c : ℝ)⁻¹ (inv_ne_zero hcR), ?_⟩
    · rw [himg i, himg j]
      have h1 := hdisj i j hij
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · rw [SimplePolygon.polyRegion_scale]
      have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
          f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.pieces i).scale c hc).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← hU]
      rfl
  · rintro ⟨M, hdisj, U, hU⟩
    let M' : Fin inst.n → PlaneRigidMotion := fun i => (M i).scaleTrans (c : ℝ)
    have himg : ∀ i S, (M' i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S) =
        (fun x : Plane => (c : ℝ) • x) '' ((M i).apply '' S) :=
      fun i S => image_fwd_scale_eq ((M i).scaleTrans_apply (c : ℝ)) S
    refine ⟨M', fun i j hij => ?_, U.scale (c : ℝ) hcR, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale, himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · rw [SimplePolygon.polyRegion_scale]
      have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
          (fun x : Plane => (c : ℝ) • x) '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        dsimp only [ConnInstance.scale]
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← hU]

theorem CONNSimpleRefl.Accepted_scale (inst : ConnInstance) (c : ℚ) (hc : 0 < c) :
    CONNSimpleRefl.Accepted (inst.scale c hc) ↔ CONNSimpleRefl.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  constructor
  · rintro ⟨M, hdisj, U, hU⟩
    dsimp only [ConnInstance.scale] at M hdisj hU
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)⁻¹
    have himg : ∀ i S, (M' i).apply '' S = f.symm '' ((M i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S)) :=
      fun i S => image_inv_scale_eq hcR ((M i).scaleTrans_inv_apply (c : ℝ) hcR) S
    refine ⟨M', fun i j hij => ?_, U.scale (c : ℝ)⁻¹ (inv_ne_zero hcR), ?_⟩
    · rw [himg i, himg j]
      have h1 := hdisj i j hij
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · rw [SimplePolygon.polyRegion_scale]
      have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
          f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.pieces i).scale c hc).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← hU]
      rfl
  · rintro ⟨M, hdisj, U, hU⟩
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)
    have himg : ∀ i S, (M' i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S) =
        (fun x : Plane => (c : ℝ) • x) '' ((M i).apply '' S) :=
      fun i S => image_fwd_scale_eq ((M i).scaleTrans_apply (c : ℝ)) S
    refine ⟨M', fun i j hij => ?_, U.scale (c : ℝ) hcR, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale, himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · rw [SimplePolygon.polyRegion_scale]
      have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
          (fun x : Plane => (c : ℝ) • x) '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        dsimp only [ConnInstance.scale]
        rw [RatSimplePolygon.region_scale]
        exact himg i _
      rw [hunion, ← hU]

theorem CONNHoleFree.Accepted_scale (inst : ConnInstance) (c : ℚ) (hc : 0 < c) :
    CONNHoleFree.Accepted (inst.scale c hc) ↔ CONNHoleFree.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  constructor
  · rintro ⟨M, hdisj, hconn, hcompl⟩
    dsimp only [ConnInstance.scale] at M hdisj hconn hcompl
    let M' : Fin inst.n → PlaneRigidMotion := fun i => (M i).scaleTrans (c : ℝ)⁻¹
    have himg : ∀ i S, (M' i).apply '' S = f.symm '' ((M i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S)) :=
      fun i S => image_inv_scale_eq hcR ((M i).scaleTrans_inv_apply (c : ℝ) hcR) S
    have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
        f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.pieces i).scale c hc).region) := by
      rw [Set.image_iUnion]
      congr 1; funext i
      rw [RatSimplePolygon.region_scale]
      exact himg i _
    refine ⟨M', fun i j hij => ?_, ?_, ?_⟩
    · rw [himg i, himg j]
      have h1 := hdisj i j hij
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · rw [hunion, ← f.symm.image_interior]
      exact hconn.image _ f.symm.continuous.continuousOn
    · rw [hunion]
      exact isConnected_compl_image_homeo f.symm hcompl
  · rintro ⟨M, hdisj, hconn, hcompl⟩
    let M' : Fin inst.n → PlaneRigidMotion := fun i => (M i).scaleTrans (c : ℝ)
    have himg : ∀ i S, (M' i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S) =
        (fun x : Plane => (c : ℝ) • x) '' ((M i).apply '' S) :=
      fun i S => image_fwd_scale_eq ((M i).scaleTrans_apply (c : ℝ)) S
    have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
        f '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
      rw [Set.image_iUnion]
      congr 1; funext i
      dsimp only [ConnInstance.scale]
      rw [RatSimplePolygon.region_scale]
      exact himg i _
    refine ⟨M', fun i j hij => ?_, ?_, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale, himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · rw [hunion, ← f.image_interior]
      exact hconn.image _ f.continuous.continuousOn
    · rw [hunion]
      exact isConnected_compl_image_homeo f hcompl

theorem CONNHoleFreeRefl.Accepted_scale (inst : ConnInstance) (c : ℚ) (hc : 0 < c) :
    CONNHoleFreeRefl.Accepted (inst.scale c hc) ↔ CONNHoleFreeRefl.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  constructor
  · rintro ⟨M, hdisj, hconn, hcompl⟩
    dsimp only [ConnInstance.scale] at M hdisj hconn hcompl
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)⁻¹
    have himg : ∀ i S, (M' i).apply '' S = f.symm '' ((M i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S)) :=
      fun i S => image_inv_scale_eq hcR ((M i).scaleTrans_inv_apply (c : ℝ) hcR) S
    have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
        f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.pieces i).scale c hc).region) := by
      rw [Set.image_iUnion]
      congr 1; funext i
      rw [RatSimplePolygon.region_scale]
      exact himg i _
    refine ⟨M', fun i j hij => ?_, ?_, ?_⟩
    · rw [himg i, himg j]
      have h1 := hdisj i j hij
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · rw [hunion, ← f.symm.image_interior]
      exact hconn.image _ f.symm.continuous.continuousOn
    · rw [hunion]
      exact isConnected_compl_image_homeo f.symm hcompl
  · rintro ⟨M, hdisj, hconn, hcompl⟩
    let M' : Fin inst.n → PlaneIsometry := fun i => (M i).scaleTrans (c : ℝ)
    have himg : ∀ i S, (M' i).apply '' ((fun x : Plane => (c : ℝ) • x) '' S) =
        (fun x : Plane => (c : ℝ) • x) '' ((M i).apply '' S) :=
      fun i S => image_fwd_scale_eq ((M i).scaleTrans_apply (c : ℝ)) S
    have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
        f '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
      rw [Set.image_iUnion]
      congr 1; funext i
      dsimp only [ConnInstance.scale]
      rw [RatSimplePolygon.region_scale]
      exact himg i _
    refine ⟨M', fun i j hij => ?_, ?_, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale, himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · rw [hunion, ← f.image_interior]
      exact hconn.image _ f.continuous.continuousOn
    · rw [hunion]
      exact isConnected_compl_image_homeo f hcompl

end ConnLean
