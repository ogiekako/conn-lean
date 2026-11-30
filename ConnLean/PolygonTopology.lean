import Schoenflies.PolygonalJordan
import ConnLean.Defs

/-!
# Planar Simple-Polygon Topology (Lemmas 2.3, 5.3 Part 2, and 5.8 Step 1)

This file builds on `Schoenflies.PolygonalJordan` to formalize:
1. Simple polygons (`SimplePolygon`), their Jordan interiors (`polyInt`) and closed regions
   (`polyRegion`), and planar rigid motions (`PlaneRigidMotion`).
2. **Lemma 2.3 (`segment_contact_graph_iff`)**: For a finite nonempty family of pairwise
   interior-disjoint simple polygons in `ℝ²`, the union interior is connected iff the
   positive-length segment-contact graph is connected.
3. **Lemma 5.3 Part 2**: Tree-union connectedness, no-triple-intersection, and inward-disk
   inheritance (including closure to subedge endpoints) for convex component families.
4. **Lemma 5.8 Step 1**: Star-shaped gear geometry — chord bound, valley-to-tip inner product,
   radial containment `B(0, R - d_tooth) ⊆ gearRegion ⊆ B̄(0, R)`, outward normal bound
   `ν · x / ‖x‖ < 1/50`, and nonaxis coordinate bound separating the slit to the two edges
   incident to `(-R, 0)`.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Part 1: Simple Polygons, Jordan Interior/Region API, and Rigid Motions -/

/-- A simple closed polygon in the Euclidean plane `Schoenflies.Plane`, wrapping
`Schoenflies.ClosedPolygon m`. -/
structure SimplePolygon where
  m : ℕ
  poly : Schoenflies.ClosedPolygon m

namespace SimplePolygon

/-- The polygonal boundary curve of `P`. -/
def carrier (P : SimplePolygon) : Set Plane := P.poly.carrier

/-- The open Jordan interior of `P`. -/
def polyInt (P : SimplePolygon) : Set Plane := Schoenflies.inside P.poly.carrier

/-- The closed polygonal region of `P`, defined as the closure of its Jordan interior. -/
def polyRegion (P : SimplePolygon) : Set Plane := closure (polyInt P)

/-- The finite set of vertices of `P`. -/
def vertices (P : SimplePolygon) : Set Plane := Set.range P.poly.vertex

theorem isOpen_polyInt (P : SimplePolygon) : IsOpen (polyInt P) :=
  P.poly.isSeparating_carrier.isOpen_inside

theorem isConnected_polyInt (P : SimplePolygon) : IsConnected (polyInt P) :=
  P.poly.isSeparating_carrier.isConnected_inside

theorem nonempty_polyInt (P : SimplePolygon) : (polyInt P).Nonempty :=
  (isConnected_polyInt P).nonempty

theorem isBounded_polyInt (P : SimplePolygon) : IsBounded (polyInt P) :=
  P.poly.isSeparating_carrier.isBounded_inside

theorem frontier_polyInt (P : SimplePolygon) : frontier (polyInt P) = P.carrier :=
  P.poly.isSeparating_carrier.frontier_inside

theorem isClosed_polyRegion (P : SimplePolygon) : IsClosed (polyRegion P) :=
  isClosed_closure

theorem isBounded_polyRegion (P : SimplePolygon) : IsBounded (polyRegion P) :=
  (isBounded_polyInt P).closure

theorem isCompact_polyRegion (P : SimplePolygon) : IsCompact (polyRegion P) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyRegion P) (isBounded_polyRegion P)

theorem polyInt_subset_polyRegion (P : SimplePolygon) : polyInt P ⊆ polyRegion P :=
  subset_closure

theorem disjoint_polyInt_carrier (P : SimplePolygon) : Disjoint (polyInt P) P.carrier :=
  Set.disjoint_left.2 fun _ hx => hx.1

theorem polyRegion_eq_union (P : SimplePolygon) : polyRegion P = polyInt P ∪ P.carrier := by
  rw [← frontier_polyInt P, (isOpen_polyInt P).frontier_eq, polyRegion]
  ext x
  by_cases hx : x ∈ polyInt P
  · exact ⟨fun _ => Or.inl hx, fun _ => subset_closure hx⟩
  · simp [hx]

theorem carrier_subset_polyRegion (P : SimplePolygon) : P.carrier ⊆ polyRegion P := by
  rw [polyRegion_eq_union]; exact Set.subset_union_right

theorem interior_polyRegion_eq (P : SimplePolygon) : interior (polyRegion P) = polyInt P := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    have hx_reg : x ∈ polyRegion P := interior_subset hx
    rw [polyRegion_eq_union] at hx_reg
    have hx_car : x ∈ P.carrier := hx_reg.resolve_left hnot
    have hx_cl : x ∈ closure (Schoenflies.outside P.poly.carrier) := by
      rw [SimplePolygon.carrier, ← P.poly.isSeparating_carrier.frontier_outside] at hx_car
      exact hx_car.1
    rw [_root_.mem_closure_iff] at hx_cl
    obtain ⟨y, hy_int, hy_out⟩ := hx_cl (interior (polyRegion P)) isOpen_interior hx
    have hy_reg : y ∈ polyRegion P := interior_subset hy_int
    rw [polyRegion_eq_union] at hy_reg
    rcases hy_reg with hy_in | hy_car
    · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hy_in hy_out
    · exact hy_out.1 hy_car
  · exact interior_maximal (polyInt_subset_polyRegion P) (isOpen_polyInt P)

theorem finite_vertices (P : SimplePolygon) : P.vertices.Finite :=
  Set.finite_range P.poly.vertex

end SimplePolygon

/-- A proper rigid motion (orientation-preserving isometry) of `Schoenflies.Plane`,
parameterized by a unit rotation vector `rot` and a translation `trans`. -/
structure PlaneRigidMotion where
  rot : Plane
  rot_unit : rot 0 ^ 2 + rot 1 ^ 2 = 1
  trans : Plane

namespace PlaneRigidMotion

/-- Linear rotation part of `M`. -/
def rotApply (M : PlaneRigidMotion) (x : Plane) : Plane :=
  Plane.mk (M.rot 0 * x 0 - M.rot 1 * x 1) (M.rot 1 * x 0 + M.rot 0 * x 1)

/-- Full rigid motion `x ↦ rotApply x + trans`. -/
def apply (M : PlaneRigidMotion) (x : Plane) : Plane :=
  M.rotApply x + M.trans

/-- Inverse rigid motion of `M`. -/
def inv (M : PlaneRigidMotion) : PlaneRigidMotion where
  rot := Plane.mk (M.rot 0) (-M.rot 1)
  rot_unit := by simp; exact M.rot_unit
  trans := -(Plane.mk (M.rot 0 * M.trans 0 + M.rot 1 * M.trans 1)
    (-M.rot 1 * M.trans 0 + M.rot 0 * M.trans 1))

@[simp] theorem rotApply_zero (M : PlaneRigidMotion) (x : Plane) :
    M.rotApply x 0 = M.rot 0 * x 0 - M.rot 1 * x 1 := rfl

@[simp] theorem rotApply_one (M : PlaneRigidMotion) (x : Plane) :
    M.rotApply x 1 = M.rot 1 * x 0 + M.rot 0 * x 1 := rfl

theorem rotApply_add (M : PlaneRigidMotion) (x y : Plane) :
    M.rotApply (x + y) = M.rotApply x + M.rotApply y := by
  ext i; fin_cases i <;> simp [rotApply] <;> ring

theorem rotApply_sub (M : PlaneRigidMotion) (x y : Plane) :
    M.rotApply (x - y) = M.rotApply x - M.rotApply y := by
  ext i; fin_cases i <;> simp [rotApply] <;> ring

theorem rotApply_smul (M : PlaneRigidMotion) (c : ℝ) (x : Plane) :
    M.rotApply (c • x) = c • M.rotApply x := by
  ext i; fin_cases i <;> simp [rotApply] <;> ring

theorem apply_sub (M : PlaneRigidMotion) (x y : Plane) :
    M.apply x - M.apply y = M.rotApply (x - y) := by
  rw [apply, apply, rotApply_sub]; abel

theorem norm_rotApply (M : PlaneRigidMotion) (x : Plane) : ‖M.rotApply x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rotApply_zero, rotApply_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * M.rot_unit

theorem isometry (M : PlaneRigidMotion) : Isometry M.apply := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, apply_sub, norm_rotApply]

theorem left_inv (M : PlaneRigidMotion) (x : Plane) : M.inv.apply (M.apply x) = x := by
  ext i
  fin_cases i
  · simp [apply, inv, rotApply]
    linear_combination x 0 * M.rot_unit
  · simp [apply, inv, rotApply]
    linear_combination x 1 * M.rot_unit

theorem right_inv (M : PlaneRigidMotion) (x : Plane) : M.apply (M.inv.apply x) = x := by
  ext i
  fin_cases i
  · simp [apply, inv, rotApply]
    linear_combination (x 0 - M.trans 0) * M.rot_unit
  · simp [apply, inv, rotApply]
    linear_combination (x 1 - M.trans 1) * M.rot_unit

/-- `M` as a homeomorphism of `Plane`. -/
def toHomeomorph (M : PlaneRigidMotion) : Plane ≃ₜ Plane where
  toFun := M.apply
  invFun := M.inv.apply
  left_inv := M.left_inv
  right_inv := M.right_inv
  continuous_toFun := M.isometry.continuous
  continuous_invFun := M.inv.isometry.continuous

theorem det_rotApply (M : PlaneRigidMotion) (u v : Plane) :
    det (M.rotApply u) (M.rotApply v) = det u v := by
  simp only [det, rotApply_zero, rotApply_one]
  linear_combination (u 0 * v 1 - u 1 * v 0) * M.rot_unit

theorem image_segment (M : PlaneRigidMotion) (a b : Plane) :
    M.apply '' segment ℝ a b = segment ℝ (M.apply a) (M.apply b) := by
  ext y
  simp only [Set.mem_image, segment_eq_image' ℝ]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [apply_sub, apply, apply, rotApply_add, rotApply_smul]
    abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨a + t • (b - a), ⟨t, ht, rfl⟩, ?_⟩
    rw [apply_sub, apply, apply, rotApply_add, rotApply_smul]
    abel

/-- Apply a rigid motion to a `Schoenflies.ClosedPolygon`. -/
def mapClosedPolygon (M : PlaneRigidMotion) {m : ℕ} (P : Schoenflies.ClosedPolygon m) :
    Schoenflies.ClosedPolygon m where
  vertex i := M.apply (P.vertex i)
  vertex_inj := M.isometry.injective.comp P.vertex_inj
  edges_meet i j hij := by
    rw [← M.image_segment, ← M.image_segment, ← Set.image_inter M.isometry.injective]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := P.edges_meet i j hij hx
    rcases hx' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  corner i := by
    rw [M.apply_sub, M.apply_sub, M.det_rotApply]
    exact P.corner i

/-- Apply a rigid motion to a `SimplePolygon`. -/
def mapSimplePolygon (M : PlaneRigidMotion) (P : SimplePolygon) : SimplePolygon where
  m := P.m
  poly := M.mapClosedPolygon P.poly

theorem carrier_mapClosedPolygon (M : PlaneRigidMotion) {m : ℕ} (P : Schoenflies.ClosedPolygon m) :
    (M.mapClosedPolygon P).carrier = M.apply '' P.carrier := by
  simp only [ClosedPolygon.carrier, ClosedPolygon.edge, mapClosedPolygon, Set.image_iUnion,
    M.image_segment]

theorem isBounded_image_iff (M : PlaneRigidMotion) (S : Set Plane) :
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

theorem connectedComponentIn_image (M : PlaneRigidMotion) {S : Set Plane} {x : Plane}
    (hx : x ∈ S) :
    connectedComponentIn (M.apply '' S) (M.apply x) = M.apply '' connectedComponentIn S x :=
  (M.toHomeomorph.image_connectedComponentIn hx).symm

theorem polyInt_mapSimplePolygon (M : PlaneRigidMotion) (P : SimplePolygon) :
    (M.mapSimplePolygon P).polyInt = M.apply '' P.polyInt := by
  ext y
  rw [← M.right_inv y]
  set x := M.inv.apply y
  have himg : M.apply '' P.poly.carrierᶜ = (M.apply '' P.poly.carrier)ᶜ := by
    ext z
    rw [← M.right_inv z]
    simp [M.isometry.injective.eq_iff]
  simp only [SimplePolygon.polyInt, mapSimplePolygon, carrier_mapClosedPolygon,
    Schoenflies.mem_inside_iff, Set.mem_image, M.isometry.injective.eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    rw [← himg, M.connectedComponentIn_image hx, M.isBounded_image_iff] at hb
    exact hb
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    rw [← himg, M.connectedComponentIn_image hx, M.isBounded_image_iff]
    exact hb

theorem polyRegion_mapSimplePolygon (M : PlaneRigidMotion) (P : SimplePolygon) :
    (M.mapSimplePolygon P).polyRegion = M.apply '' P.polyRegion := by
  simp only [SimplePolygon.polyRegion, M.polyInt_mapSimplePolygon]
  exact (M.toHomeomorph.image_closure P.polyInt).symm

end PlaneRigidMotion

/-- Two simple polygons share a positive-length boundary segment. -/
def ShareSegment (P Q : SimplePolygon) : Prop :=
  ∃ a b : Plane, a ≠ b ∧ segment ℝ a b ⊆ P.carrier ∩ Q.carrier

theorem ShareSegment.symm {P Q : SimplePolygon} (h : ShareSegment P Q) : ShareSegment Q P := by
  obtain ⟨a, b, hab, hsub⟩ := h
  exact ⟨a, b, hab, by rwa [Set.inter_comm]⟩

theorem PlaneRigidMotion.shareSegment_map (M : PlaneRigidMotion) {P Q : SimplePolygon}
    (h : ShareSegment P Q) : ShareSegment (M.mapSimplePolygon P) (M.mapSimplePolygon Q) := by
  obtain ⟨a, b, hab, hsub⟩ := h
  refine ⟨M.apply a, M.apply b, fun heq => hab (M.isometry.injective heq), ?_⟩
  rw [← M.image_segment]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ⟨hp, hq⟩ := hsub hx
  exact ⟨by rw [SimplePolygon.carrier, mapSimplePolygon, M.carrier_mapClosedPolygon]; exact ⟨x, hp, rfl⟩,
         by rw [SimplePolygon.carrier, mapSimplePolygon, M.carrier_mapClosedPolygon]; exact ⟨x, hq, rfl⟩⟩

/-! ## Part 2: Lemma 2.3 (Segment-Contact Graph Equivalence) -/

section PlanarConnectedness

/-- Helper: a punctured open ball in `ℝ²` is connected (covered by four overlapping open
half-balls). -/
theorem isConnected_ball_diff_singleton (p : Plane) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball p r \ {p}) := by
  let B1 : Set Plane := ball p r ∩ {x | p 0 < x 0}
  let B2 : Set Plane := ball p r ∩ {x | p 1 < x 1}
  let B3 : Set Plane := ball p r ∩ {x | x 0 < p 0}
  let B4 : Set Plane := ball p r ∩ {x | x 1 < p 1}
  have hlin0 : IsLinearMap ℝ (fun x : Plane => x 0) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hlin1 : IsLinearMap ℝ (fun x : Plane => x 1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hB1 : IsPreconnected B1 :=
    ((convex_ball p r).inter (convex_halfSpace_gt hlin0 (p 0))).isPreconnected
  have hB2 : IsPreconnected B2 :=
    ((convex_ball p r).inter (convex_halfSpace_gt hlin1 (p 1))).isPreconnected
  have hB3 : IsPreconnected B3 :=
    ((convex_ball p r).inter (convex_halfSpace_lt hlin0 (p 0))).isPreconnected
  have hB4 : IsPreconnected B4 :=
    ((convex_ball p r).inter (convex_halfSpace_lt hlin1 (p 1))).isPreconnected
  have hdist_quad : ∀ s0 s1 : ℝ, |s0| = r / 4 → |s1| = r / 4 →
      p + Plane.mk s0 s1 ∈ ball p r := by
    intro s0 s1 hs0 hs1
    rw [mem_ball, dist_eq_norm, show p + Plane.mk s0 s1 - p = Plane.mk s0 s1 by abel,
      EuclideanSpace.norm_eq]
    have hsq : s0 ^ 2 + s1 ^ 2 < r ^ 2 := by
      have h0 : s0 ^ 2 = (r / 4) ^ 2 := by rw [← sq_abs, hs0]
      have h1 : s1 ^ 2 = (r / 4) ^ 2 := by rw [← sq_abs, hs1]
      nlinarith
    have hsum : ∑ i : Fin 2, ‖Plane.mk s0 s1 i‖ ^ 2 = s0 ^ 2 + s1 ^ 2 := by
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hsum]
    calc Real.sqrt (s0 ^ 2 + s1 ^ 2) < Real.sqrt (r ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = r := Real.sqrt_sq hr.le
  have h12 : p + Plane.mk (r / 4) (r / 4) ∈ B1 ∩ B2 := by
    have hb := hdist_quad (r / 4) (r / 4) (abs_of_pos (by linarith)) (abs_of_pos (by linarith))
    refine ⟨⟨hb, ?_⟩, ⟨hb, ?_⟩⟩ <;> simp <;> linarith
  have h23 : p + Plane.mk (-(r / 4)) (r / 4) ∈ B2 ∩ B3 := by
    have hb := hdist_quad (-(r / 4)) (r / 4)
      (by rw [abs_neg, abs_of_pos (by linarith)]) (abs_of_pos (by linarith))
    refine ⟨⟨hb, ?_⟩, ⟨hb, ?_⟩⟩ <;> simp <;> linarith
  have h34 : p + Plane.mk (-(r / 4)) (-(r / 4)) ∈ B3 ∩ B4 := by
    have hb := hdist_quad (-(r / 4)) (-(r / 4))
      (by rw [abs_neg, abs_of_pos (by linarith)]) (by rw [abs_neg, abs_of_pos (by linarith)])
    refine ⟨⟨hb, ?_⟩, ⟨hb, ?_⟩⟩ <;> simp <;> linarith
  have hcov : ball p r \ {p} = ((B1 ∪ B2) ∪ B3) ∪ B4 := by
    ext x
    simp only [B1, B2, B3, B4, Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨hx, hne⟩
      have hcoord : x 0 ≠ p 0 ∨ x 1 ≠ p 1 := by
        by_contra hc
        push Not at hc
        exact hne (by ext i; fin_cases i <;> [exact hc.1; exact hc.2])
      rcases hcoord with h0 | h1
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inl (Or.inr ⟨hx, hlt⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hx, hgt⟩))
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hx, hgt⟩))
    · rintro (((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩)
      · exact ⟨hx, fun heq => by subst heq; exact lt_irrefl _ h⟩
      · exact ⟨hx, fun heq => by subst heq; exact lt_irrefl _ h⟩
      · exact ⟨hx, fun heq => by subst heq; exact lt_irrefl _ h⟩
      · exact ⟨hx, fun heq => by subst heq; exact lt_irrefl _ h⟩
  rw [hcov]
  refine ⟨⟨_, Or.inl (Or.inl (Or.inl h12.1))⟩, ?_⟩
  have h12u : IsPreconnected (B1 ∪ B2) := hB1.union _ h12.1 h12.2 hB2
  have h123u : IsPreconnected ((B1 ∪ B2) ∪ B3) := h12u.union _ (Or.inr h23.1) h23.2 hB3
  exact h123u.union _ (Or.inr h34.1) h34.2 hB4

/-- Removing a single point from an open connected subset of `ℝ²` preserves connectedness. -/
theorem isConnected_diff_singleton {U : Set Plane} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (p : Plane) : IsConnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open p hp
    have hpb_conn : IsConnected (ball p r \ {p}) := isConnected_ball_diff_singleton p hr
    have hpb_sub : ball p r \ {p} ⊆ U \ {p} := Set.sdiff_subset_sdiff_left hball
    refine ⟨hpb_conn.nonempty.mono hpb_sub, ?_⟩
    intro A B hA hB hcov hAm hBm
    -- Since the punctured ball is connected, it cannot meet both `A` and `B` disjointly.
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hpb_disj : ¬ ((ball p r \ {p}) ∩ A).Nonempty ∨ ¬ ((ball p r \ {p}) ∩ B).Nonempty := by
      by_contra hboth
      push Not at hboth
      obtain ⟨z, hzpb, hzA, hzB⟩ := hpb_conn.isPreconnected A B hA hB
        (hpb_sub.trans hcov) hboth.1 hboth.2
      have : z ∈ (U \ {p}) ∩ (A ∩ B) := ⟨hpb_sub hzpb, hzA, hzB⟩
      rw [hdisj] at this
      exact this
    -- WLOG one of `A`, `B` misses `ball p r \ {p}`; absorb `ball p r` into the other.
    have hsep : ∀ (X Y : Set Plane), IsOpen X → IsOpen Y →
        U \ {p} ⊆ X ∪ Y → ((U \ {p}) ∩ Y).Nonempty →
        (U \ {p}) ∩ (X ∩ Y) = ∅ → ¬ ((ball p r \ {p}) ∩ Y).Nonempty → False := by
      intro X Y hX hY hXY hYm hXYe hpbY
      let X' := X ∪ ball p r
      let Y' := Y \ {p}
      have hX' : IsOpen X' := hX.union isOpen_ball
      have hY' : IsOpen Y' := hY.sdiff isClosed_singleton
      have hcov' : U ⊆ X' ∪ Y' := by
        intro x hx
        by_cases hxp : x = p
        · exact Or.inl (Or.inr (hxp ▸ Metric.mem_ball_self hr))
        · rcases hXY ⟨hx, hxp⟩ with hxX | hxY
          · exact Or.inl (Or.inl hxX)
          · exact Or.inr ⟨hxY, hxp⟩
      have hX'm : (U ∩ X').Nonempty := ⟨p, hp, Or.inr (Metric.mem_ball_self hr)⟩
      obtain ⟨y, ⟨hyU, hyp⟩, hyY⟩ := hYm
      have hY'm : (U ∩ Y').Nonempty := ⟨y, hyU, hyY, hyp⟩
      obtain ⟨z, hzU, hzX', hzY, hzp⟩ := hU_conn.isPreconnected X' Y' hX' hY' hcov' hX'm hY'm
      rcases hzX' with hzX | hzball
      · have : z ∈ (U \ {p}) ∩ (X ∩ Y) := ⟨⟨hzU, hzp⟩, hzX, hzY⟩
        rw [hXYe] at this; exact this
      · exact hpbY ⟨z, ⟨hzball, hzp⟩, hzY⟩
    rcases hpb_disj with hpbA | hpbB
    · exact hsep B A hB hA (by rwa [Set.union_comm]) hAm (by rw [Set.inter_comm B A]; exact hdisj) hpbA
    · exact hsep A B hA hB hcov hBm hdisj hpbB
  · have : U \ {p} = U := Set.sdiff_singleton_eq_self hp
    rwa [this]

/-- Removing a finite set of points from an open connected subset of `ℝ²` preserves connectedness. -/
theorem isConnected_diff_finite {U F : Set Plane} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hF : F.Finite) : IsConnected (U \ F) := by
  classical
  obtain ⟨S, rfl⟩ := hF.exists_finset_coe
  induction S using Finset.induction_on with
  | empty => simpa using hU_conn
  | @insert a s _ ih =>
    have heq : U \ (insert a s : Finset Plane) = (U \ (s : Set Plane)) \ {a} := by
      ext x; simp [and_assoc, and_comm]
    rw [heq]
    exact isConnected_diff_singleton (hU_open.sdiff s.finite_toSet.isClosed) (ih s.finite_toSet) a

/-- Every nonempty open subset of `ℝ²` is infinite. -/
theorem infinite_of_nonempty_isOpen {U : Set Plane} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨p, hp⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open p hp
  let f : ℕ → Plane := fun n => p + Plane.mk (r / (n + 2 : ℝ)) 0
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 := congrArg (fun v : Plane => v 0) hmn
    simp [f] at h0
    have h1 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := by linarith
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := (div_eq_div_iff hm.ne' hn.ne').1 h1
      nlinarith
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  have hf_mem : Set.range f ⊆ U := by
    rintro _ ⟨n, rfl⟩
    apply hball
    rw [mem_ball, dist_eq_norm, show p + Plane.mk (r / (n + 2 : ℝ)) 0 - p =
      Plane.mk (r / (n + 2 : ℝ)) 0 by abel, EuclideanSpace.norm_eq]
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    have hlt : r / ((n : ℝ) + 2) < r := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    have hsum : ∑ i : Fin 2, ‖Plane.mk (r / ((n : ℝ) + 2)) 0 i‖ ^ 2 = (r / ((n : ℝ) + 2)) ^ 2 := by
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_sq hpos.le]
    exact hlt
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Every nondegenerate line segment in `ℝ²` is infinite. -/
theorem infinite_segment_of_ne {a b : Plane} (hab : a ≠ b) : (segment ℝ a b).Infinite := by
  let f : ℕ → Plane := fun n => a + (1 / ((n : ℝ) + 2)) • (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hsub : (1 / ((m : ℝ) + 2) - 1 / ((n : ℝ) + 2)) • (b - a) = 0 := by
      simp only [f] at hmn
      linear_combination (norm := module) hmn
    rcases smul_eq_zero.1 hsub with h | h
    · have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 1 / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := sub_eq_zero.1 h
      have h2 := (div_eq_div_iff hm.ne' hn.ne').1 h1
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    · exact absurd h hba
  have hf_mem : Set.range f ⊆ segment ℝ a b := by
    rintro _ ⟨n, rfl⟩
    rw [segment_eq_image' ℝ]
    refine ⟨1 / ((n : ℝ) + 2), ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Two line segments in `ℝ²` that meet do so in a (possibly degenerate) segment. -/
theorem segment_inter_segment_plane (a b c d : Plane)
    (hne : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    ∃ p q : Plane, segment ℝ a b ∩ segment ℝ c d = segment ℝ p q := by
  set S : Set Plane := segment ℝ a b ∩ segment ℝ c d
  have hScompact : IsCompact S := (isCompact_segment a b).inter (isCompact_segment c d)
  have hSconvex : Convex ℝ S := (convex_segment a b).inter (convex_segment c d)
  set f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  set T : Set ℝ := Icc 0 1 ∩ f ⁻¹' S
  have himage : f '' T = S := by
    refine subset_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨t, ht, rfl⟩ := hx; exact ht.2
    · have h1 : x ∈ segment ℝ a b := hx.1
      rw [segment_eq_image_lineMap] at h1
      obtain ⟨t, ht, rfl⟩ := h1
      exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← himage] at hx
    obtain ⟨t, ht, -⟩ := hx
    exact ⟨t, ht⟩
  have hTcompact : IsCompact T :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (hScompact.isClosed.preimage AffineMap.lineMap_continuous))
      inter_subset_left
  have hTconvex : Convex ℝ T := (convex_Icc 0 1).inter (hSconvex.affine_preimage f)
  obtain ⟨t₀, t₁, hTIcc⟩ : ∃ t₀ t₁, T = Icc t₀ t₁ :=
    ⟨_, _, eq_Icc_of_connected_compact ⟨hTne, hTconvex.isPreconnected⟩ hTcompact⟩
  have hle : t₀ ≤ t₁ := by rw [hTIcc] at hTne; exact nonempty_Icc.1 hTne
  exact ⟨f t₀, f t₁, by rw [← himage, hTIcc, ← segment_eq_Icc hle, image_segment]⟩

end PlanarConnectedness

section LocalHalfBalls

/-- **Local two-sided half-balls at any interior point of a polygon edge.**
At any interior point `x = P.pt e c` (`0 < c < P.len e`) of edge `e` of a `ClosedPolygon`,
a sufficiently small open ball `ball x r` meets `P.carrier` exclusively in `P.edge e`, and its
two open half-balls cut by the supporting line of `P.edge e` lie one in `inside P.carrier`
and one in `outside P.carrier`. -/
theorem ClosedPolygon.local_half_balls {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < P.len e) :
    ∃ r > 0,
      let x := P.pt e c
      let u := P.tang e
      let a := P.vertex e
      let Hpos := ball x r ∩ {y | 0 < coordAcross a u y}
      let Hneg := ball x r ∩ {y | coordAcross a u y < 0}
      (ball x r ∩ P.carrier ⊆ P.edge e) ∧
      (∀ y ∈ ball x r, coordAcross a u y = 0 → y ∈ P.edge e) ∧
      ((Hpos ⊆ Schoenflies.inside P.carrier ∧ Hneg ⊆ Schoenflies.outside P.carrier) ∨
       (Hneg ⊆ Schoenflies.inside P.carrier ∧ Hpos ⊆ Schoenflies.outside P.carrier)) := by
  set x := P.pt e c
  set u := P.tang e
  set a := P.vertex e
  have hu : Plane.IsDirection u := ClosedPolygon.isDirection_tang
  -- `x` is not an endpoint of edge `e`, hence not on any other edge `e' ≠ e`.
  have hx_ne_a : x ≠ P.vertex e := by
    intro h
    have h0 := congrArg (coordAlong (P.vertex e) (P.tang e)) h
    simp only [x, ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at h0
    have ha0 : coordAlong (P.vertex e) (P.tang e) (P.vertex e) = 0 := by simp [coordAlong]
    linarith
  have hx_ne_b : x ≠ P.vertex (e + 1) := by
    intro h
    have h0 := congrArg (coordAlong (P.vertex e) (P.tang e)) h
    rw [← ClosedPolygon.pt_len (P := P) (i := e)] at h0
    simp only [x, ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at h0
    linarith
  have hx_edge : x ∈ P.edge e := ClosedPolygon.pt_mem_edge ⟨hc0.le, hc1.le⟩
  let Kother : Set Plane := ⋃ e' ∈ ({e' : ZMod (m + 3) | e' ≠ e} : Set _), P.edge e'
  have hKother_compact : IsCompact Kother :=
    (Set.toFinite _).isCompact_biUnion fun e' _ => isCompact_segment _ _
  have hx_not_other : x ∉ Kother := by
    simp only [Kother, Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
    intro e' he' hxe'
    have hmeet := P.edges_meet e e' he'.symm ⟨hx_edge, hxe'⟩
    rcases hmeet with h | h
    · exact hx_ne_a h
    · exact hx_ne_b h
  obtain ⟨r0, hr0, hball_other⟩ := Plane.exists_ball_subset_diff isOpen_univ hKother_compact
    ⟨Set.mem_univ x, hx_not_other⟩
  set r := min r0 (min c (P.len e - c))
  have hr : 0 < r := lt_min hr0 (lt_min hc0 (by linarith))
  have hr_r0 : r ≤ r0 := min_le_left _ _
  have hr_c : r ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_len : r ≤ P.len e - c := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · -- `ball x r ∩ P.carrier ⊆ P.edge e`
    rintro y ⟨hyb, hyc⟩
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hyc
    obtain ⟨e', hye'⟩ := hyc
    by_cases he' : e' = e
    · rwa [← he']
    · exfalso
      have hy0 : y ∈ ball x r0 := ball_subset_ball hr_r0 hyb
      exact (hball_other hy0).2 (Set.mem_biUnion he' hye')
  · -- `y ∈ ball x r` with `coordAcross a u y = 0` lies in `P.edge e`
    intro y hyb hzero
    set t := coordAlong a u y
    have hyeq : y = P.pt e t := by
      have h := ClosedPolygon.off_coord P e y
      rw [hzero] at h
      exact h
    have hta : |t - c| ≤ dist y x := by
      have h := abs_coordAlong_sub_le hu (P.vertex e) y (P.pt e c)
      rw [ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at h
      exact h
    have hdist : dist y x < r := mem_ball.1 hyb
    have hlt := abs_lt.1 (lt_of_le_of_lt hta hdist)
    rw [hyeq]
    exact ClosedPolygon.pt_mem_edge ⟨by linarith, by linarith⟩
  · -- The two half-balls go to opposite regions (`inside` vs `outside`).
    set Hpos : Set Plane := ball x r ∩ {y | 0 < coordAcross a u y}
    set Hneg : Set Plane := ball x r ∩ {y | coordAcross a u y < 0}
    have hcar_sub : ball x r ∩ P.carrier ⊆ P.edge e := by
      rintro y ⟨hyb, hyc⟩
      rw [ClosedPolygon.carrier, Set.mem_iUnion] at hyc
      obtain ⟨e', hye'⟩ := hyc
      by_cases he' : e' = e
      · rwa [← he']
      · exact absurd (Set.mem_biUnion he' hye') (hball_other (ball_subset_ball hr_r0 hyb)).2
    have hzero_edge : ∀ y ∈ ball x r, coordAcross a u y = 0 → y ∈ P.edge e := by
      intro y hyb hzero
      set t := coordAlong a u y
      have hyeq : y = P.pt e t := by
        have h := ClosedPolygon.off_coord P e y
        rw [hzero] at h
        exact h
      have hta : |t - c| ≤ dist y x := by
        have h := abs_coordAlong_sub_le hu (P.vertex e) y (P.pt e c)
        rw [ClosedPolygon.pt, ClosedPolygon.coordAlong_off] at h
        exact h
      have hlt := abs_lt.1 (lt_of_le_of_lt hta (mem_ball.1 hyb))
      rw [hyeq]
      exact ClosedPolygon.pt_mem_edge ⟨by linarith, by linarith⟩
    have hedge_zero : ∀ y ∈ P.edge e, coordAcross a u y = 0 := by
      intro y hy
      rw [ClosedPolygon.mem_edge_iff] at hy
      obtain ⟨t, -, rfl⟩ := hy
      simp [a, u, ClosedPolygon.pt]
    have hHpos_compl : Hpos ⊆ P.carrierᶜ := by
      intro y ⟨hyb, hypos⟩ hyc
      simp only [mem_setOf_eq] at hypos
      have := hedge_zero y (hcar_sub ⟨hyb, hyc⟩)
      linarith
    have hHneg_compl : Hneg ⊆ P.carrierᶜ := by
      intro y ⟨hyb, hyneg⟩ hyc
      simp only [mem_setOf_eq] at hyneg
      have := hedge_zero y (hcar_sub ⟨hyb, hyc⟩)
      linarith
    have hHpos_ne : Hpos.Nonempty := by
      refine ⟨P.off e c (r / 2), ?_, ?_⟩
      · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos (by linarith)]; linarith
      · simp [a, u]
        linarith
    have hHneg_ne : Hneg.Nonempty := by
      refine ⟨P.off e c (-(r / 2)), ?_, ?_⟩
      · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos (by linarith)]; linarith
      · simp [a, u]
        linarith
    have hlin_det : IsLinearMap ℝ (fun y : Plane => det u y) := isLinearMap_det_right u
    have hHpos_conv : Convex ℝ Hpos := by
      have heq : {y : Plane | 0 < coordAcross a u y} = {y : Plane | det u a < det u y} := by
        ext y; simp only [mem_setOf_eq, coordAcross, det, PiLp.sub_apply]
        constructor <;> intro h <;> linarith
      rw [show Hpos = ball x r ∩ {y | det u a < det u y} by rw [← heq]]
      exact (convex_ball x r).inter (convex_halfSpace_gt hlin_det (det u a))
    have hHneg_conv : Convex ℝ Hneg := by
      have heq : {y : Plane | coordAcross a u y < 0} = {y : Plane | det u y < det u a} := by
        ext y; simp only [mem_setOf_eq, coordAcross, det, PiLp.sub_apply]
        constructor <;> intro h <;> linarith
      rw [show Hneg = ball x r ∩ {y | det u y < det u a} by rw [← heq]]
      exact (convex_ball x r).inter (convex_halfSpace_lt hlin_det (det u a))
    -- Each half-ball is connected in `P.carrierᶜ`, hence lies entirely in `inside` or `outside`.
    have hside : ∀ H : Set Plane, H.Nonempty → IsPreconnected H → H ⊆ P.carrierᶜ →
        H ⊆ Schoenflies.inside P.carrier ∨ H ⊆ Schoenflies.outside P.carrier := by
      intro H ⟨z, hz⟩ hHconn hHcompl
      have hsub := hHconn.subset_connectedComponentIn hz hHcompl
      rcases P.connectedComponentIn_eq_inside_or_outside (hHcompl hz) with hin | hout
      · exact Or.inl (hin ▸ hsub)
      · exact Or.inr (hout ▸ hsub)
    -- `ball x r` meets both `inside` and `outside` since `x ∈ P.carrier = frontier inside = frontier outside`.
    have hx_car : x ∈ P.carrier := ClosedPolygon.edge_subset_carrier hx_edge
    have hmeet_in : (ball x r ∩ Schoenflies.inside P.carrier).Nonempty := by
      have hxcl : x ∈ closure (Schoenflies.inside P.carrier) :=
        (P.isSeparating_carrier.frontier_inside ▸ hx_car).1
      exact _root_.mem_closure_iff.1 hxcl (ball x r) isOpen_ball (Metric.mem_ball_self hr)
    have hmeet_out : (ball x r ∩ Schoenflies.outside P.carrier).Nonempty := by
      have hxcl : x ∈ closure (Schoenflies.outside P.carrier) :=
        (P.isSeparating_carrier.frontier_outside ▸ hx_car).1
      exact _root_.mem_closure_iff.1 hxcl (ball x r) isOpen_ball (Metric.mem_ball_self hr)
    have hball_diff : ∀ y ∈ ball x r, y ∉ P.carrier → y ∈ Hpos ∨ y ∈ Hneg := by
      intro y hyb hyc
      rcases lt_trichotomy (coordAcross a u y) 0 with h | h | h
      · exact Or.inr ⟨hyb, h⟩
      · exact absurd (ClosedPolygon.edge_subset_carrier (hzero_edge y hyb h)) hyc
      · exact Or.inl ⟨hyb, h⟩
    rcases hside Hpos hHpos_ne hHpos_conv.isPreconnected hHpos_compl with hp_in | hp_out <;>
      rcases hside Hneg hHneg_ne hHneg_conv.isPreconnected hHneg_compl with hn_in | hn_out
    · -- Both in `inside`: impossible since `ball x r` meets `outside`.
      exfalso
      obtain ⟨y, hyb, hyout⟩ := hmeet_out
      rcases hball_diff y hyb hyout.1 with hyp | hyn
      · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside (hp_in hyp) hyout
      · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside (hn_in hyn) hyout
    · exact Or.inl ⟨hp_in, hn_out⟩
    · exact Or.inr ⟨hn_in, hp_out⟩
    · -- Both in `outside`: impossible since `ball x r` meets `inside`.
      exfalso
      obtain ⟨y, hyb, hyin⟩ := hmeet_in
      rcases hball_diff y hyb hyin.1 with hyp | hyn
      · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hyin (hp_out hyp)
      · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hyin (hn_out hyn)

end LocalHalfBalls

/-! ### Segment-Contact Graph and Lemma 2.3 -/

/-- Adjacency in the positive-length segment-contact graph of a family of simple polygons. -/
def contactAdj {n : ℕ} (P : Fin n → SimplePolygon) (i j : Fin n) : Prop :=
  i ≠ j ∧ ShareSegment (P i) (P j)

theorem contactAdj_symm {n : ℕ} {P : Fin n → SimplePolygon} {i j : Fin n}
    (h : contactAdj P i j) : contactAdj P j i :=
  ⟨h.1.symm, h.2.symm⟩

/-- Connectedness of the positive-length segment-contact graph on `Fin n`. -/
def contactConnected {n : ℕ} (P : Fin n → SimplePolygon) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (contactAdj P) i j

/-- Bridging lemma for Lemma 2.3 (`⇐`): if two interior-disjoint simple polygons share a
positive-length boundary segment, there is an open ball inside the union of their closed regions
that meets both polygon interiors. -/
theorem bridge_of_shareSegment {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {i j : Fin n} (hij : i ≠ j) (hshare : ShareSegment (P i) (P j)) :
    ∃ (x : Plane) (r : ℝ), 0 < r ∧
      ball x r ⊆ interior (⋃ k : Fin n, (P k).polyRegion) ∧
      (ball x r ∩ (P i).polyInt).Nonempty ∧
      (ball x r ∩ (P j).polyInt).Nonempty := by
  obtain ⟨a, b, hab, hseg⟩ := hshare
  -- Cover the infinite segment `segment ℝ a b` by finitely many pairs of edges `(e₁, e₂)`.
  have hinf_seg : (segment ℝ a b).Infinite := infinite_segment_of_ne hab
  have hcov_edges : segment ℝ a b ⊆
      ⋃ e₁ : ZMod ((P i).m + 3), ⋃ e₂ : ZMod ((P j).m + 3),
        (P i).poly.edge e₁ ∩ (P j).poly.edge e₂ := by
    intro z hz
    obtain ⟨hzi, hzj⟩ := hseg hz
    rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hzi hzj
    obtain ⟨e₁, he₁⟩ := hzi
    obtain ⟨e₂, he₂⟩ := hzj
    exact Set.mem_iUnion.2 ⟨e₁, Set.mem_iUnion.2 ⟨e₂, he₁, he₂⟩⟩
  have hex_inf : ∃ e₁ : ZMod ((P i).m + 3), ∃ e₂ : ZMod ((P j).m + 3),
      ((P i).poly.edge e₁ ∩ (P j).poly.edge e₂).Infinite := by
    by_contra hfin
    push Not at hfin
    have hfin_u : (⋃ e₁ : ZMod ((P i).m + 3), ⋃ e₂ : ZMod ((P j).m + 3),
        (P i).poly.edge e₁ ∩ (P j).poly.edge e₂).Finite :=
      Set.finite_iUnion fun e₁ => Set.finite_iUnion fun e₂ => hfin e₁ e₂
    exact hinf_seg (hfin_u.subset hcov_edges)
  obtain ⟨e₁, e₂, hinf_inter⟩ := hex_inf
  obtain ⟨p, q, hpq_eq⟩ := segment_inter_segment_plane _ _ _ _ hinf_inter.nonempty
  change (P i).poly.edge e₁ ∩ (P j).poly.edge e₂ = segment ℝ p q at hpq_eq
  have hpq : p ≠ q := by
    rintro rfl
    rw [hpq_eq, segment_same] at hinf_inter
    exact hinf_inter (Set.finite_singleton p)
  have hp_in : p ∈ (P i).poly.edge e₁ ∩ (P j).poly.edge e₂ := by
    rw [hpq_eq]; exact left_mem_segment ℝ p q
  have hq_in : q ∈ (P i).poly.edge e₁ ∩ (P j).poly.edge e₂ := by
    rw [hpq_eq]; exact right_mem_segment ℝ p q
  -- Express `p` and `q` in both edge frames.
  obtain ⟨cp, hcp, hpe₁⟩ := ClosedPolygon.mem_edge_iff.1 hp_in.1
  obtain ⟨cq, hcq, hqe₁⟩ := ClosedPolygon.mem_edge_iff.1 hq_in.1
  obtain ⟨dp, hdp, hpe₂⟩ := ClosedPolygon.mem_edge_iff.1 hp_in.2
  obtain ⟨dq, hdq, hqe₂⟩ := ClosedPolygon.mem_edge_iff.1 hq_in.2
  have hcpq : cp ≠ cq := fun h => hpq (by rw [hpe₁, hqe₁, h])
  have hdpq : dp ≠ dq := fun h => hpq (by rw [hpe₂, hqe₂, h])
  set c₁ := (cp + cq) / 2
  set c₂ := (dp + dq) / 2
  have hc₁0 : 0 < c₁ := by
    dsimp only [c₁]; rcases lt_or_gt_of_ne hcpq with h | h <;> linarith [hcp.1, hcq.1]
  have hc₁1 : c₁ < (P i).poly.len e₁ := by
    dsimp only [c₁]; rcases lt_or_gt_of_ne hcpq with h | h <;> linarith [hcp.2, hcq.2]
  have hc₂0 : 0 < c₂ := by
    dsimp only [c₂]; rcases lt_or_gt_of_ne hdpq with h | h <;> linarith [hdp.1, hdq.1]
  have hc₂1 : c₂ < (P j).poly.len e₂ := by
    dsimp only [c₂]; rcases lt_or_gt_of_ne hdpq with h | h <;> linarith [hdp.2, hdq.2]
  -- Both midpoints equal `(1/2) • (p + q)`.
  have hpt_eq : (P i).poly.pt e₁ c₁ = (P j).poly.pt e₂ c₂ := by
    have h1 : (P i).poly.pt e₁ c₁ = (1 / 2 : ℝ) • (p + q) := by
      rw [hpe₁, hqe₁]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero, c₁]
      module
    have h2 : (P j).poly.pt e₂ c₂ = (1 / 2 : ℝ) • (p + q) := by
      rw [hpe₂, hqe₂]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero, c₂]
      module
    exact h1.trans h2.symm
  -- The two edge tangents are equal or opposite.
  set u₁ := (P i).poly.tang e₁
  set u₂ := (P j).poly.tang e₂
  have hqsubp₁ : q - p = (cq - cp) • u₁ := by
    rw [hpe₁, hqe₁]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
  have hqsubp₂ : q - p = (dq - dp) • u₂ := by
    rw [hpe₂, hqe₂]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
  have hu₁_norm : ‖u₁‖ = 1 := ClosedPolygon.isDirection_tang.norm
  have hu₂_norm : ‖u₂‖ = 1 := ClosedPolygon.isDirection_tang.norm
  have habs_eq : |cq - cp| = |dq - dp| := by
    have h := congrArg (fun v : Plane => ‖v‖) (hqsubp₁.symm.trans hqsubp₂)
    simpa [norm_smul, Real.norm_eq_abs, hu₁_norm, hu₂_norm] using h
  have hu_rel : u₂ = u₁ ∨ u₂ = -u₁ := by
    have hne : dq - dp ≠ 0 := sub_ne_zero.2 (Ne.symm hdpq)
    have hvec : (cq - cp) • u₁ = (dq - dp) • u₂ := hqsubp₁.symm.trans hqsubp₂
    rcases abs_eq_abs.1 habs_eq with hpos | hneg
    · left
      rw [hpos] at hvec
      exact (smul_right_injective Plane hne hvec).symm
    · right
      rw [hneg] at hvec
      have hvec' : (dq - dp) • u₂ = (dq - dp) • (-u₁) := by rw [smul_neg, ← neg_smul, hvec]
      exact smul_right_injective Plane hne hvec'
  -- Apply `local_half_balls` at `x := (P i).poly.pt e₁ c₁` for both `P i` and `P j`.
  obtain ⟨r₁, hr₁, _, hzero₁, hside₁⟩ := ClosedPolygon.local_half_balls (P i).poly e₁ hc₁0 hc₁1
  obtain ⟨r₂, hr₂, _, _, hside₂⟩ := ClosedPolygon.local_half_balls (P j).poly e₂ hc₂0 hc₂1
  set x := (P i).poly.pt e₁ c₁
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr_le₁ : r ≤ r₁ := min_le_left _ _
  have hr_le₂ : r ≤ r₂ := min_le_right _ _
  -- Rewrite both `coordAcross` in terms of `det u₁ (y - x)`.
  have hca₁ : ∀ y : Plane, coordAcross ((P i).poly.vertex e₁) ((P i).poly.tang e₁) y = det u₁ (y - x) := by
    intro y
    have hx_sub : x - (P i).poly.vertex e₁ = c₁ • u₁ := ClosedPolygon.pt_sub_vertex
    rw [coordAcross, show y - (P i).poly.vertex e₁ = (y - x) + c₁ • u₁ by rw [← hx_sub]; abel,
      show (P i).poly.tang e₁ = u₁ from rfl, det_add_right, det_smul_right, det_self, mul_zero, add_zero]
  have hca₂ : ∀ y : Plane, coordAcross ((P j).poly.vertex e₂) ((P j).poly.tang e₂) y = det u₂ (y - x) := by
    intro y
    have hx_sub : x - (P j).poly.vertex e₂ = c₂ • u₂ := by
      rw [hpt_eq]; exact ClosedPolygon.pt_sub_vertex
    rw [coordAcross, show y - (P j).poly.vertex e₂ = (y - x) + c₂ • u₂ by rw [← hx_sub]; abel,
      show (P j).poly.tang e₂ = u₂ from rfl, det_add_right, det_smul_right, det_self, mul_zero, add_zero]
  -- Define the two open half-balls in `ball x r`.
  set Hpos : Set Plane := ball x r ∩ {y | 0 < det u₁ (y - x)}
  set Hneg : Set Plane := ball x r ∩ {y | det u₁ (y - x) < 0}
  have hHpos_ne : Hpos.Nonempty := by
    refine ⟨(P i).poly.off e₁ c₁ (r / 2), ?_, ?_⟩
    · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos (by linarith)]; linarith
    · rw [mem_setOf_eq, ← hca₁]; simp; linarith
  have hHneg_ne : Hneg.Nonempty := by
    refine ⟨(P i).poly.off e₁ c₁ (-(r / 2)), ?_, ?_⟩
    · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [mem_setOf_eq, ← hca₁]; simp; linarith
  have hi_half : Hpos ⊆ (P i).polyInt ∨ Hneg ⊆ (P i).polyInt := by
    rcases hside₁ with ⟨hp, _⟩ | ⟨hn, _⟩
    · left; intro y ⟨hyb, hypos⟩
      exact hp ⟨ball_subset_ball hr_le₁ hyb, by rw [mem_setOf_eq, hca₁]; exact hypos⟩
    · right; intro y ⟨hyb, hyneg⟩
      exact hn ⟨ball_subset_ball hr_le₁ hyb, by rw [mem_setOf_eq, hca₁]; exact hyneg⟩
  have hj_half : Hpos ⊆ (P j).polyInt ∨ Hneg ⊆ (P j).polyInt := by
    rcases hu_rel with hu_eq | hu_neg
    · rcases hside₂ with ⟨hp, _⟩ | ⟨hn, _⟩
      · left; intro y ⟨hyb, hypos⟩
        exact hp ⟨by rw [← hpt_eq]; exact ball_subset_ball hr_le₂ hyb,
          by rw [mem_setOf_eq, hca₂, hu_eq]; exact hypos⟩
      · right; intro y ⟨hyb, hyneg⟩
        exact hn ⟨by rw [← hpt_eq]; exact ball_subset_ball hr_le₂ hyb,
          by rw [mem_setOf_eq, hca₂, hu_eq]; exact hyneg⟩
    · rcases hside₂ with ⟨hp, _⟩ | ⟨hn, _⟩
      · right; intro y ⟨hyb, hyneg⟩
        exact hp ⟨by rw [← hpt_eq]; exact ball_subset_ball hr_le₂ hyb,
          by rw [mem_setOf_eq, hca₂, hu_neg, show det (-u₁) (y - x) = -det u₁ (y - x) by simp [det]; ring]; linarith [show det u₁ (y - x) < 0 from hyneg]⟩
      · left; intro y ⟨hyb, hypos⟩
        exact hn ⟨by rw [← hpt_eq]; exact ball_subset_ball hr_le₂ hyb,
          by rw [mem_setOf_eq, hca₂, hu_neg, show det (-u₁) (y - x) = -det u₁ (y - x) by simp [det]; ring]; linarith [show 0 < det u₁ (y - x) from hypos]⟩
  -- Because `(P i).polyInt` and `(P j).polyInt` are disjoint, they occupy opposite half-balls.
  have hpair : (Hpos ⊆ (P i).polyInt ∧ Hneg ⊆ (P j).polyInt) ∨
      (Hneg ⊆ (P i).polyInt ∧ Hpos ⊆ (P j).polyInt) := by
    rcases hi_half with hi | hi <;> rcases hj_half with hj | hj
    · exfalso
      obtain ⟨z, hz⟩ := hHpos_ne
      exact Set.disjoint_left.1 (hdisj i j hij) (hi hz) (hj hz)
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · exfalso
      obtain ⟨z, hz⟩ := hHneg_ne
      exact Set.disjoint_left.1 (hdisj i j hij) (hi hz) (hj hz)
  -- Hence `ball x r ⊆ (P i).polyRegion ∪ (P j).polyRegion ⊆ ⋃ k, (P k).polyRegion`.
  have hball_sub : ball x r ⊆ ⋃ k : Fin n, (P k).polyRegion := by
    intro y hyb
    rcases lt_trichotomy (det u₁ (y - x)) 0 with hneg | hzero | hpos
    · rcases hpair with ⟨_, hj⟩ | ⟨hi, _⟩
      · exact Set.mem_iUnion.2 ⟨j, (P j).polyInt_subset_polyRegion (hj ⟨hyb, hneg⟩)⟩
      · exact Set.mem_iUnion.2 ⟨i, (P i).polyInt_subset_polyRegion (hi ⟨hyb, hneg⟩)⟩
    · have hye : y ∈ (P i).poly.edge e₁ :=
        hzero₁ y (ball_subset_ball hr_le₁ hyb) (by rw [hca₁]; exact hzero)
      exact Set.mem_iUnion.2 ⟨i, (P i).carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier hye)⟩
    · rcases hpair with ⟨hi, _⟩ | ⟨_, hj⟩
      · exact Set.mem_iUnion.2 ⟨i, (P i).polyInt_subset_polyRegion (hi ⟨hyb, hpos⟩)⟩
      · exact Set.mem_iUnion.2 ⟨j, (P j).polyInt_subset_polyRegion (hj ⟨hyb, hpos⟩)⟩
  refine ⟨x, r, hr, interior_maximal hball_sub isOpen_ball, ?_, ?_⟩
  · rcases hpair with ⟨hi, _⟩ | ⟨hi, _⟩
    · obtain ⟨z, hz⟩ := hHpos_ne; exact ⟨z, hz.1, hi hz⟩
    · obtain ⟨z, hz⟩ := hHneg_ne; exact ⟨z, hz.1, hi hz⟩
  · rcases hpair with ⟨_, hj⟩ | ⟨_, hj⟩
    · obtain ⟨z, hz⟩ := hHneg_ne; exact ⟨z, hz.1, hj hz⟩
    · obtain ⟨z, hz⟩ := hHpos_ne; exact ⟨z, hz.1, hj hz⟩

/-- **Lemma 2.3 (Segment-contact graph equivalence).**
For a finite nonempty family of pairwise interior-disjoint simple polygons in `ℝ²`,
the interior of the union of their closed regions is connected if and only if
the positive-length segment-contact graph is connected. -/
theorem segment_contact_graph_iff {n : ℕ} (hn : 0 < n) (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    IsConnected (interior (⋃ k : Fin n, (P k).polyRegion)) ↔ contactConnected P := by
  set U := interior (⋃ k : Fin n, (P k).polyRegion)
  have hInt_sub_U : ∀ k : Fin n, (P k).polyInt ⊆ U := fun k =>
    interior_maximal ((P k).polyInt_subset_polyRegion.trans (Set.subset_iUnion (fun k => (P k).polyRegion) k))
      (P k).isOpen_polyInt
  constructor
  · -- `(⇒)`: Union interior connected ⇒ contact graph connected.
    classical
    intro hU_conn i₀ j₀
    -- Collect the finite set `F` of all singleton intersections between edges of distinct polygons.
    let pairSet : (k₁ : Fin n) × (k₂ : Fin n) × ZMod ((P k₁).m + 3) × ZMod ((P k₂).m + 3) → Set Plane :=
      fun ⟨k₁, k₂, e₁, e₂⟩ =>
        let S := (P k₁).poly.edge e₁ ∩ (P k₂).poly.edge e₂
        if S.Subsingleton then S else ∅
    let F : Set Plane := ⋃ t, pairSet t
    have hF_fin : F.Finite := by
      refine Set.finite_iUnion fun t => ?_
      dsimp only [pairSet]
      split_ifs with h
      · exact h.finite
      · exact Set.finite_empty
    have hUF_conn : IsConnected (U \ F) :=
      isConnected_diff_finite isOpen_interior hU_conn hF_fin
    -- Partition `Fin n` by reachability from `i₀` in `contactAdj P`.
    let Ssame : Set (Fin n) := {k | Relation.ReflTransGen (contactAdj P) i₀ k}
    let Sdiff : Set (Fin n) := {k | ¬ Relation.ReflTransGen (contactAdj P) i₀ k}
    let Csame : Set Plane := ⋃ k ∈ Ssame, (P k).polyRegion
    let Cdiff : Set Plane := ⋃ k ∈ Sdiff, (P k).polyRegion
    have hCsame_closed : IsClosed Csame :=
      (Set.toFinite Ssame).isClosed_biUnion fun k _ => (P k).isClosed_polyRegion
    have hCdiff_closed : IsClosed Cdiff :=
      (Set.toFinite Sdiff).isClosed_biUnion fun k _ => (P k).isClosed_polyRegion
    let Osame : Set Plane := Cdiffᶜ
    let Odiff : Set Plane := Csameᶜ
    have hOsame_open : IsOpen Osame := hCdiff_closed.isOpen_compl
    have hOdiff_open : IsOpen Odiff := hCsame_closed.isOpen_compl
    -- Helper: if `x ∈ (P k).polyInt`, then `x ∉ (P l).polyRegion` for `l ≠ k`.
    have hInt_not_other_reg : ∀ {k l : Fin n} {x : Plane}, k ≠ l →
        x ∈ (P k).polyInt → x ∉ (P l).polyRegion := by
      intro k l x hkl hxk hxl
      obtain ⟨y, hyk, hyl⟩ := _root_.mem_closure_iff.1 hxl (P k).polyInt (P k).isOpen_polyInt hxk
      exact Set.disjoint_left.1 (hdisj k l hkl) hyk hyl
    -- `U \ F ⊆ Osame ∪ Odiff`.
    have hcov : U \ F ⊆ Osame ∪ Odiff := by
      intro x ⟨_, hxF⟩
      by_contra hneither
      simp only [Osame, Odiff, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hneither
      obtain ⟨hx_diff, hx_same⟩ := hneither
      simp only [Cdiff, Csame, Set.mem_iUnion] at hx_diff hx_same
      obtain ⟨k₂, hk₂, hxk₂⟩ := hx_diff
      obtain ⟨k₁, hk₁, hxk₁⟩ := hx_same
      have hk₁₂ : k₁ ≠ k₂ := fun h => hk₂ (h ▸ hk₁)
      have hx_not_int₁ : x ∉ (P k₁).polyInt := fun h => hInt_not_other_reg hk₁₂ h hxk₂
      have hx_not_int₂ : x ∉ (P k₂).polyInt := fun h => hInt_not_other_reg hk₁₂.symm h hxk₁
      rw [SimplePolygon.polyRegion_eq_union] at hxk₁ hxk₂
      have hxc₁ : x ∈ (P k₁).carrier := hxk₁.resolve_left hx_not_int₁
      have hxc₂ : x ∈ (P k₂).carrier := hxk₂.resolve_left hx_not_int₂
      rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hxc₁ hxc₂
      obtain ⟨e₁, he₁⟩ := hxc₁
      obtain ⟨e₂, he₂⟩ := hxc₂
      obtain ⟨p, q, hpq_eq⟩ := segment_inter_segment_plane _ _ _ _ ⟨x, he₁, he₂⟩
      change (P k₁).poly.edge e₁ ∩ (P k₂).poly.edge e₂ = segment ℝ p q at hpq_eq
      have hpq : p ≠ q := by
        rintro rfl
        have hsub : ((P k₁).poly.edge e₁ ∩ (P k₂).poly.edge e₂).Subsingleton := by
          rw [hpq_eq, segment_same]; exact Set.subsingleton_singleton
        have hx_in_F : x ∈ F := by
          refine Set.mem_iUnion.2 ⟨⟨k₁, k₂, e₁, e₂⟩, ?_⟩
          simp only [pairSet, hsub, ↓reduceIte]
          exact ⟨he₁, he₂⟩
        exact hxF hx_in_F
      have hadj : contactAdj P k₁ k₂ := by
        refine ⟨hk₁₂, p, q, hpq, ?_⟩
        rw [← hpq_eq]
        intro z ⟨hz₁, hz₂⟩
        exact ⟨ClosedPolygon.edge_subset_carrier hz₁, ClosedPolygon.edge_subset_carrier hz₂⟩
      exact hk₂ (Relation.ReflTransGen.tail hk₁ hadj)
    -- `(U \ F) ∩ (Osame ∩ Odiff) = ∅`.
    have hdisj_open : ∀ x ∈ U \ F, x ∉ Osame ∩ Odiff := by
      intro x ⟨hxU, _⟩ ⟨hxs, hxd⟩
      have hxreg : x ∈ ⋃ k : Fin n, (P k).polyRegion := interior_subset hxU
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 hxreg
      by_cases hk : Relation.ReflTransGen (contactAdj P) i₀ k
      · exact hxd (Set.mem_biUnion hk hxk)
      · exact hxs (Set.mem_biUnion hk hxk)
    -- `(U \ F) ∩ Osame` is nonempty (contains a point of `(P i₀).polyInt \ F`).
    have hOsame_ne : ((U \ F) ∩ Osame).Nonempty := by
      have hinf : (P i₀).polyInt.Infinite :=
        infinite_of_nonempty_isOpen (P i₀).isOpen_polyInt (P i₀).nonempty_polyInt
      obtain ⟨x, hxi₀, hxF⟩ := (hinf.sdiff hF_fin).nonempty
      refine ⟨x, ⟨hInt_sub_U i₀ hxi₀, hxF⟩, ?_⟩
      intro hxc
      simp only [Cdiff, Set.mem_iUnion] at hxc
      obtain ⟨k, hk, hxk⟩ := hxc
      have hne : i₀ ≠ k := fun h => hk (h ▸ Relation.ReflTransGen.refl)
      exact hInt_not_other_reg hne hxi₀ hxk
    -- If `j₀ ∉ Ssame`, then `(U \ F) ∩ Odiff` is also nonempty, contradicting `IsConnected (U \ F)`.
    by_contra hj₀
    have hOdiff_ne : ((U \ F) ∩ Odiff).Nonempty := by
      have hinf : (P j₀).polyInt.Infinite :=
        infinite_of_nonempty_isOpen (P j₀).isOpen_polyInt (P j₀).nonempty_polyInt
      obtain ⟨x, hxj₀, hxF⟩ := (hinf.sdiff hF_fin).nonempty
      refine ⟨x, ⟨hInt_sub_U j₀ hxj₀, hxF⟩, ?_⟩
      intro hxc
      simp only [Csame, Set.mem_iUnion] at hxc
      obtain ⟨k, hk, hxk⟩ := hxc
      have hne : j₀ ≠ k := fun h => hj₀ (h ▸ hk)
      exact hInt_not_other_reg hne hxj₀ hxk
    obtain ⟨z, hzUF, hzOs, hzOd⟩ :=
      hUF_conn.isPreconnected Osame Odiff hOsame_open hOdiff_open hcov hOsame_ne hOdiff_ne
    exact hdisj_open z hzUF ⟨hzOs, hzOd⟩
  · -- `(⇐)`: Contact graph connected ⇒ union interior connected.
    intro hconn
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨p₀, hp₀⟩ := (P i₀).nonempty_polyInt
    let C := connectedComponentIn U p₀
    -- Show every `(P k).polyInt ⊆ C`.
    have hInt_sub_C : ∀ k : Fin n, (P k).polyInt ⊆ C := by
      intro k
      have hreach : Relation.ReflTransGen (contactAdj P) i₀ k := hconn i₀ k
      induction hreach with
      | refl =>
        exact (P i₀).isConnected_polyInt.isPreconnected.subset_connectedComponentIn hp₀ (hInt_sub_U i₀)
      | @tail a b _ hab ih =>
        obtain ⟨x, r, hr, hballU, ⟨za, hzaB, hzaA⟩, ⟨zb, hzbB, hzbB_int⟩⟩ :=
          bridge_of_shareSegment P hdisj hab.1 hab.2
        have hzaC : za ∈ C := ih hzaA
        have hballU' : ball x r ⊆ U := hballU
        have hballC : ball x r ⊆ C := by
          have hsub := (convex_ball x r).isPreconnected.subset_connectedComponentIn hzaB hballU'
          rwa [← connectedComponentIn_eq hzaC] at hsub
        have hzbC : zb ∈ C := hballC hzbB
        have hbsub := (P b).isConnected_polyInt.isPreconnected.subset_connectedComponentIn
          hzbB_int (hInt_sub_U b)
        rwa [← connectedComponentIn_eq hzbC] at hbsub
    -- `C ⊆ U ⊆ ⋃ k, closure (P k).polyInt = closure (⋃ k, (P k).polyInt) ⊆ closure C`.
    have hC_sub_U : C ⊆ U := connectedComponentIn_subset U p₀
    have hU_sub_cl : U ⊆ closure C := by
      calc U ⊆ ⋃ k : Fin n, (P k).polyRegion := interior_subset
        _ = ⋃ k : Fin n, closure (P k).polyInt := rfl
        _ = closure (⋃ k : Fin n, (P k).polyInt) := (closure_iUnion_of_finite _).symm
        _ ⊆ closure C := closure_mono (Set.iUnion_subset hInt_sub_C)
    exact ⟨⟨p₀, hInt_sub_U i₀ hp₀⟩,
      isPreconnected_connectedComponentIn.subset_closure hC_sub_U hU_sub_cl⟩

/-! ## Part 3A: Lemma 5.3 Part 2 (Tree Union of Convex Polygons) -/

section TreeUnion

/-- Adjacency in the nonempty-intersection graph of a family of sets in `Plane`. -/
def interGraphAdj {k : ℕ} (C : Fin k → Set Plane) (i j : Fin k) : Prop :=
  i ≠ j ∧ (C i ∩ C j).Nonempty

/-- A symmetric graph relation is triangle-free (in particular, holds for any tree). -/
def TriangleFree {k : ℕ} (R : Fin k → Fin k → Prop) : Prop :=
  ∀ i j l : Fin k, R i j → R j l → R l i → False

/-- **Lemma 5.3 Part 2 (no triple intersection):**
If the nonempty-intersection graph of a family `C` is triangle-free (e.g., a tree),
then no three distinct components share a point. -/
theorem tree_no_triple_inter {k : ℕ} {C : Fin k → Set Plane}
    (htf : TriangleFree (interGraphAdj C)) {i j l : Fin k}
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    C i ∩ C j ∩ C l = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hi, hj⟩, hl⟩
  exact htf i j l ⟨hij, x, hi, hj⟩ ⟨hjl, x, hj, hl⟩ ⟨hli, x, hl, hi⟩

/-- Every convex set in `ℝ²` with nonempty interior is contained in the closure of its interior. -/
theorem convex_subset_closure_interior {S : Set Plane} (hS : Convex ℝ S)
    (hne : (interior S).Nonempty) : S ⊆ closure (interior S) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxz : x = z
  · exact ⟨z, hz, by rw [hxz, dist_self]; exact hε⟩
  · have hdpos : 0 < dist x z := dist_pos.2 hxz
    set t : ℝ := min (1 / 2) (ε / (2 * dist x z))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set y : Plane := (1 - t) • x + t • z
    have hy_int : y ∈ interior S := by
      have hsub : ball y (t * r) ⊆ S := by
        intro u hu
        set w : Plane := z + t⁻¹ • (u - y)
        have hw_ball : w ∈ ball z r := by
          rw [mem_ball, dist_eq_norm, show w - z = t⁻¹ • (u - y) by simp [w],
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
          have hu' : ‖u - y‖ < t * r := by simpa [mem_ball, dist_eq_norm] using hu
          calc t⁻¹ * ‖u - y‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hu' (inv_pos.2 ht0)
            _ = r := by field_simp [ht0.ne']
        have hwS : w ∈ S := interior_subset (hball hw_ball)
        have hu_eq : u = (1 - t) • x + t • w := by
          simp only [w, y, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
          module
        rw [hu_eq]
        exact hS hx hwS (by linarith) ht0.le (by ring)
      exact interior_maximal hsub isOpen_ball (Metric.mem_ball_self (mul_pos ht0 hr))
    refine ⟨y, hy_int, ?_⟩
    rw [dist_eq_norm, show x - y = t • (x - z) by simp [y]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm]
    have hle : t ≤ ε / (2 * dist x z) := min_le_right _ _
    have hmul : ε / (2 * dist x z) * dist x z = ε / 2 := by field_simp [hdpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hle hdpos.le]

/-- **Lemma 5.3 Part 2 (union interior connectedness):**
If a finite nonempty family of convex sets in `ℝ²` with nonempty interiors has a connected
nonempty-intersection graph and every adjacent pair overlaps in its interior, then the interior
of the union is connected. -/
theorem tree_union_interior_isConnected {k : ℕ} (hk : 0 < k) (C : Fin k → Set Plane)
    (hconv : ∀ i, Convex ℝ (C i))
    (hne_int : ∀ i, (interior (C i)).Nonempty)
    (hconn : ∀ i j : Fin k, Relation.ReflTransGen (interGraphAdj C) i j)
    (hinter_int : ∀ i j : Fin k, interGraphAdj C i j →
      (interior (C i) ∩ interior (C j)).Nonempty) :
    IsConnected (interior (⋃ i : Fin k, C i)) := by
  set U := interior (⋃ i : Fin k, C i)
  have hInt_sub_U : ∀ i : Fin k, interior (C i) ⊆ U := fun i =>
    interior_mono (Set.subset_iUnion C i)
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨p₀, hp₀⟩ := hne_int i₀
  let K := connectedComponentIn U p₀
  have hInt_sub_K : ∀ i : Fin k, interior (C i) ⊆ K := by
    intro i
    have hreach := hconn i₀ i
    induction hreach with
    | refl =>
      exact (hconv i₀).interior.isPreconnected.subset_connectedComponentIn hp₀ (hInt_sub_U i₀)
    | @tail a b _ hab ih =>
      obtain ⟨z, hza, hzb⟩ := hinter_int a b hab
      have hzK : z ∈ K := ih hza
      have hbsub := (hconv b).interior.isPreconnected.subset_connectedComponentIn hzb (hInt_sub_U b)
      rwa [← connectedComponentIn_eq hzK] at hbsub
  have hK_sub_U : K ⊆ U := connectedComponentIn_subset U p₀
  have hU_sub_cl : U ⊆ closure K := by
    calc U ⊆ ⋃ i : Fin k, C i := interior_subset
      _ ⊆ ⋃ i : Fin k, closure (interior (C i)) :=
          Set.iUnion_mono fun i => convex_subset_closure_interior (hconv i) (hne_int i)
      _ = closure (⋃ i : Fin k, interior (C i)) := (closure_iUnion_of_finite _).symm
      _ ⊆ closure K := closure_mono (Set.iUnion_subset hInt_sub_K)
  exact ⟨⟨p₀, hInt_sub_U i₀ hp₀⟩,
    isPreconnected_connectedComponentIn.subset_closure hK_sub_U hU_sub_cl⟩

/-- The inward-disk property (Eq. (2) of `toolkit.tex`): at boundary point `x` with inward unit
normal `ν` and unit tangent `t`, some offset `|τ| ≤ 4ρ/5` places `closedBall (x + ρν + τt) ρ ⊆ S`. -/
def HasInwardDisk (S : Set Plane) (ρ : ℝ) (x ν t : Plane) : Prop :=
  ∃ τ : ℝ, |τ| ≤ 4 * ρ / 5 ∧ closedBall (x + ρ • ν + τ • t) ρ ⊆ S

theorem HasInwardDisk.mono {S₁ S₂ : Set Plane} {ρ : ℝ} {x ν t : Plane}
    (hsub : S₁ ⊆ S₂) (h : HasInwardDisk S₁ ρ x ν t) : HasInwardDisk S₂ ρ x ν t := by
  obtain ⟨τ, hτ, hball⟩ := h
  exact ⟨τ, hτ, hball.trans hsub⟩

/-- **Lemma 5.3 Part 2 (exposed boundary inheritance):**
Any exposed boundary point of a component union inherits the inward-disk property from its
host component. -/
theorem inward_disk_union_exposed {k : ℕ} (C : Fin k → Set Plane) {i : Fin k}
    {ρ : ℝ} {x ν t : Plane} (h : HasInwardDisk (C i) ρ x ν t) :
    HasInwardDisk (⋃ j : Fin k, C j) ρ x ν t :=
  h.mono (Set.subset_iUnion C i)

/-- **Lemma 5.3 Part 2 (continuity to subedge endpoints):**
For a closed set `S`, the inward-disk property at fixed `(ρ, ν, t)` is closed under limits
of boundary points `seq n → x`. -/
theorem hasInwardDisk_of_tendsto {S : Set Plane} (hS : IsClosed S) {ρ : ℝ}
    {seq : ℕ → Plane} {x ν t : Plane}
    (hlim : Filter.Tendsto seq Filter.atTop (nhds x))
    (hseq : ∀ n, HasInwardDisk S ρ (seq n) ν t) :
    HasInwardDisk S ρ x ν t := by
  choose τ hτ_abs hτ_ball using hseq
  have hτ_mem : ∀ n, τ n ∈ Icc (-(4 * ρ / 5)) (4 * ρ / 5) := fun n => abs_le.1 (hτ_abs n)
  obtain ⟨τ₀, hτ₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hτ_mem
  refine ⟨τ₀, abs_le.2 hτ₀_mem, ?_⟩
  intro y hy
  let yseq : ℕ → Plane := fun n => y + (seq (φ n) - x) + (τ (φ n) - τ₀) • t
  have hyseq_mem : ∀ n, yseq n ∈ S := fun n => by
    apply hτ_ball (φ n)
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : yseq n - (seq (φ n) + ρ • ν + τ (φ n) • t) = y - (x + ρ • ν + τ₀ • t) := by
      simp only [yseq]; module
    rw [hdiff, ← dist_eq_norm]
    exact mem_closedBall.1 hy
  have hyseq_lim : Filter.Tendsto yseq Filter.atTop (nhds y) := by
    have h1 : Filter.Tendsto (fun n => seq (φ n) - x) Filter.atTop (nhds 0) := by
      simpa using (hlim.comp hφ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := x))
    have h2 : Filter.Tendsto (fun n => (τ (φ n) - τ₀) • t) Filter.atTop (nhds 0) := by
      simpa using (hφ_lim.sub (tendsto_const_nhds (x := τ₀))).smul_const t
    have h3 := (tendsto_const_nhds (x := y)).add h1 |>.add h2
    simpa [yseq] using h3
  exact hS.mem_of_tendsto hyseq_lim (Filter.Eventually.of_forall hyseq_mem)

end TreeUnion

/-! ## Part 3B: Lemma 5.8 Step 1 (Star-Shaped Gear Geometry) -/

section GearGeometry

/-- Exterior gear tooth depth `d_tooth = 2 * 10⁻⁶`. -/
noncomputable def d_tooth : ℝ := 2 / 10 ^ 6

/-- Frame slit width `w_slit = 10⁻⁹`. -/
noncomputable def w_slit : ℝ := 1 / 10 ^ 9

/-- Gear quarter-count `K = 10⁸ * R` (even for every `R : ℕ`). -/
def gearQuarterCount (R : ℕ) : ℕ := 10 ^ 8 * R

theorem gearQuarterCount_even (R : ℕ) : Even (gearQuarterCount R) :=
  ⟨5 * 10 ^ 7 * R, by unfold gearQuarterCount; ring⟩

theorem gearQuarterCount_pos {R : ℕ} (hR : 1 ≤ R) : 0 < gearQuarterCount R := by
  unfold gearQuarterCount; omega

/-- Rational unit vector on the unit circle via Cayley parameterization:
`p(t) = ((1 - t²) / (1 + t²), 2t / (1 + t²))`. -/
noncomputable def cayleyUnit (t : ℝ) : Plane :=
  Plane.mk ((1 - t ^ 2) / (1 + t ^ 2)) ((2 * t) / (1 + t ^ 2))

@[simp] theorem cayleyUnit_zero_coord (t : ℝ) :
    cayleyUnit t 0 = (1 - t ^ 2) / (1 + t ^ 2) := rfl

@[simp] theorem cayleyUnit_one_coord (t : ℝ) :
    cayleyUnit t 1 = (2 * t) / (1 + t ^ 2) := rfl

theorem cayleyUnit_zero : cayleyUnit 0 = Plane.mk 1 0 := by
  ext i; fin_cases i <;> simp [cayleyUnit]

theorem cayleyUnit_one : cayleyUnit 1 = Plane.mk 0 1 := by
  ext i; fin_cases i
  · simp [cayleyUnit]
  · simp [cayleyUnit]; norm_num

theorem norm_sq_cayleyUnit (t : ℝ) : ‖cayleyUnit t‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, cayleyUnit_zero_coord, cayleyUnit_one_coord]
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem norm_cayleyUnit (t : ℝ) : ‖cayleyUnit t‖ = 1 := by
  have h := norm_sq_cayleyUnit t
  nlinarith [norm_nonneg (cayleyUnit t)]

/-- Exact chord-length identity for Cayley unit vectors:
`‖p(t₂) - p(t₁)‖² = 4 (t₂ - t₁)² / ((1 + t₁²)(1 + t₂²))`. -/
theorem norm_cayleyUnit_sub_sq (t₁ t₂ : ℝ) :
    ‖cayleyUnit t₂ - cayleyUnit t₁‖ ^ 2 =
      4 * (t₂ - t₁) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, cayleyUnit_zero_coord, cayleyUnit_one_coord]
  have h1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

theorem norm_cayleyUnit_sub_le {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    ‖cayleyUnit t₂ - cayleyUnit t₁‖ ≤ 2 * (t₂ - t₁) := by
  have hsq := norm_cayleyUnit_sub_sq t₁ t₂
  have hden : 1 ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
  have hle : ‖cayleyUnit t₂ - cayleyUnit t₁‖ ^ 2 ≤ (2 * (t₂ - t₁)) ^ 2 := by
    rw [hsq]
    have hnum : 0 ≤ 4 * (t₂ - t₁) ^ 2 := by positivity
    calc 4 * (t₂ - t₁) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))
        ≤ 4 * (t₂ - t₁) ^ 2 / 1 := div_le_div_of_nonneg_left hnum one_pos hden
      _ = (2 * (t₂ - t₁)) ^ 2 := by ring
  nlinarith [norm_nonneg (cayleyUnit t₂ - cayleyUnit t₁)]

/-- Counterclockwise quarter-turn rotation `perp^q`. -/
def quarterTurn (q : ℕ) (v : Plane) : Plane :=
  match q % 4 with
  | 0 => v
  | 1 => perp v
  | 2 => -v
  | _ => -(perp v)

theorem quarterTurn_add_one (q : ℕ) (v : Plane) :
    quarterTurn (q + 1) v = perp (quarterTurn q v) := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp [quarterTurn, Nat.add_mod, h]
  · simp [quarterTurn, Nat.add_mod, h]
  · simp [quarterTurn, Nat.add_mod, h]
    ext i; fin_cases i <;> simp [perp]
  · simp [quarterTurn, Nat.add_mod, h]
    ext i; fin_cases i <;> simp [perp]

theorem norm_quarterTurn (q : ℕ) (v : Plane) : ‖quarterTurn q v‖ = ‖v‖ := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [quarterTurn, h]

theorem quarterTurn_sub (q : ℕ) (u v : Plane) :
    quarterTurn q u - quarterTurn q v = quarterTurn q (u - v) := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp] <;> ring)

theorem quarterTurn_smul (q : ℕ) (c : ℝ) (v : Plane) :
    quarterTurn q (c • v) = c • quarterTurn q v := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp])

theorem quarterTurn_add (q : ℕ) (u v : Plane) :
    quarterTurn q (u + v) = quarterTurn q u + quarterTurn q v := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp] <;> ring)

/-- The `j`-th counterclockwise unit direction `w_j` of the exterior gear with quarter-count `K`. -/
noncomputable def gearDir (K j : ℕ) : Plane :=
  quarterTurn (j / K) (cayleyUnit (((j % K : ℕ) : ℝ) / (K : ℝ)))

theorem norm_gearDir (K j : ℕ) : ‖gearDir K j‖ = 1 := by
  rw [gearDir, norm_quarterTurn, norm_cayleyUnit]

theorem gearDir_two_mul (K : ℕ) (hK : 0 < K) : gearDir K (2 * K) = Plane.mk (-1) 0 := by
  have hdiv : 2 * K / K = 2 := Nat.mul_div_cancel 2 hK
  have hmod : 2 * K % K = 0 := Nat.mul_mod_left 2 K
  simp only [gearDir, hdiv, hmod, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn]
  ext i; fin_cases i <;> simp

/-- Adjacent gear directions satisfy `‖w_{j+1} - w_j‖ ≤ 2 / K`. -/
theorem gearDir_chord_le {K : ℕ} (hK : 0 < K) (j : ℕ) :
    ‖gearDir K (j + 1) - gearDir K j‖ ≤ 2 / (K : ℝ) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  by_cases hlast : j % K + 1 < K
  · -- Same quadrant
    have hdiv : (j + 1) / K = j / K := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K) + (j % K + 1) := by omega
      rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hlast, add_zero]
    have hmod : (j + 1) % K = j % K + 1 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K) + (j % K + 1) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    rw [gearDir, gearDir, hdiv, hmod, quarterTurn_sub, norm_quarterTurn]
    have hle : ((j % K : ℕ) : ℝ) / K ≤ ((j % K + 1 : ℕ) : ℝ) / K := by
      apply div_le_div_of_nonneg_right _ hKr.le
      exact_mod_cast Nat.le_succ (j % K)
    calc ‖cayleyUnit (((j % K + 1 : ℕ) : ℝ) / K) - cayleyUnit (((j % K : ℕ) : ℝ) / K)‖
        ≤ 2 * (((j % K + 1 : ℕ) : ℝ) / K - ((j % K : ℕ) : ℝ) / K) := norm_cayleyUnit_sub_le hle
      _ = 2 / (K : ℝ) := by push_cast; field_simp [hKr.ne']; ring
  · -- Crossing a quadrant boundary: `j % K = K - 1`
    have hrem : j % K = K - 1 := by have := Nat.mod_lt j hK; omega
    have hdiv : (j + 1) / K = j / K + 1 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_div_cancel_left _ hK]
    have hmod : (j + 1) % K = 0 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    have hnext : gearDir K (j + 1) = quarterTurn (j / K) (cayleyUnit 1) := by
      rw [gearDir, hdiv, hmod, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn_add_one,
        cayleyUnit_one]
      have hperp : perp (Plane.mk 1 0) = Plane.mk 0 1 := by ext i; fin_cases i <;> simp [perp]
      rw [← hperp]
      -- `perp (quarterTurn q v) = quarterTurn q (perp v)`
      have hcomm : ∀ q v, perp (quarterTurn q v) = quarterTurn q (perp v) := by
        intro q v
        have hm : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp])
      exact hcomm (j / K) (Plane.mk 1 0)
    rw [hnext, gearDir, quarterTurn_sub, norm_quarterTurn]
    have hle : ((j % K : ℕ) : ℝ) / K ≤ 1 := by
      rw [div_le_one hKr]; exact_mod_cast (Nat.mod_lt j hK).le
    have hsub : 1 - ((j % K : ℕ) : ℝ) / K = 1 / (K : ℝ) := by
      rw [hrem]
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK]; simp
      rw [hK1]; field_simp [hKr.ne']; ring
    calc ‖cayleyUnit 1 - cayleyUnit (((j % K : ℕ) : ℝ) / K)‖
        ≤ 2 * (1 - ((j % K : ℕ) : ℝ) / K) := norm_cayleyUnit_sub_le hle
      _ = 2 / (K : ℝ) := by rw [hsub]; ring

/-- Radius of the `j`-th gear vertex: `R` at tips (`j` even), `R - d_tooth` at valleys (`j` odd). -/
noncomputable def gearRadius (R j : ℕ) : ℝ :=
  if Even j then (R : ℝ) else (R : ℝ) - d_tooth

/-- The `j`-th gear vertex in gear-centered coordinates. -/
noncomputable def gearVert (R j : ℕ) : Plane :=
  gearRadius R j • gearDir (gearQuarterCount R) j

/-- The closed star-shaped gear region as the union of its `4K` radial triangles. -/
def gearRegion (R : ℕ) : Set Plane :=
  ⋃ j : Fin (4 * gearQuarterCount R),
    convexHull ℝ ({(0 : Plane), gearVert R j.1, gearVert R (j.1 + 1)} : Set Plane)

/-- **Lemma 5.8 Step 1 (valley-to-tip inner product):**
For every valley vertex `p_val = gearVert R j` (`j` odd) and adjacent tip `p_tip = gearVert R j'`,
`p_val · (p_tip - p_val) > 0`, so every gear edge attains its minimum radius at its valley. -/
theorem gear_val_tip_inner_pos {R : ℕ} (hR : 1 ≤ R) {j j' : ℕ}
    (hodd : Odd j) (hadj : j' = j + 1 ∨ j = j' + 1) :
    0 < inner ℝ (gearVert R j) (gearVert R j' - gearVert R j) := by
  have heven : Even j' := by
    rcases hadj with rfl | rfl
    · exact hodd.add_one
    · obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hneven : ¬ Even j := Nat.not_even_iff_odd.2 hodd
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hKpos : 0 < gearQuarterCount R := gearQuarterCount_pos hR
  set K := gearQuarterCount R
  set w := gearDir K j
  set w' := gearDir K j'
  have hw : ‖w‖ = 1 := norm_gearDir K j
  have hw' : ‖w'‖ = 1 := norm_gearDir K j'
  have hchord : ‖w' - w‖ ≤ 2 / (K : ℝ) := by
    rcases hadj with rfl | rfl
    · exact gearDir_chord_le hKpos j
    · rw [norm_sub_rev]; exact gearDir_chord_le hKpos j'
  -- `inner ℝ w w' = 1 - (1/2) * ‖w' - w‖^2`.
  have hdot : inner ℝ w w' = 1 - (1 / 2 : ℝ) * ‖w' - w‖ ^ 2 := by
    have h := norm_sub_sq_real w' w
    rw [hw, hw', real_inner_comm] at h
    linarith
  have hinner_eq : inner ℝ (gearVert R j) (gearVert R j' - gearVert R j) =
      ((R : ℝ) - d_tooth) * (d_tooth - (1 / 2 : ℝ) * (R : ℝ) * ‖w' - w‖ ^ 2) := by
    simp only [gearVert, gearRadius, heven, hneven, ↓reduceIte]
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change ((R : ℝ) - d_tooth) * ((R : ℝ) * inner ℝ w w') -
      ((R : ℝ) - d_tooth) * (((R : ℝ) - d_tooth) * ‖w‖ ^ 2) = _
    rw [hdot, hw]
    ring
  rw [hinner_eq]
  have hKeq : (K : ℝ) = 10 ^ 8 * (R : ℝ) := by simp [K, gearQuarterCount]; norm_num
  have hchord_sq : ‖w' - w‖ ^ 2 ≤ (2 / (K : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w' - w), show (0 : ℝ) < 2 / (K : ℝ) by positivity]) hchord
  have hdt : d_tooth = 2 / 10 ^ 6 := rfl
  have hpos1 : 0 < (R : ℝ) - d_tooth := by rw [hdt]; linarith
  have hbound : (1 / 2 : ℝ) * (R : ℝ) * ‖w' - w‖ ^ 2 < d_tooth := by
    calc (1 / 2 : ℝ) * (R : ℝ) * ‖w' - w‖ ^ 2
        ≤ (1 / 2 : ℝ) * (R : ℝ) * (2 / (K : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hchord_sq (by positivity)
      _ = 2 / (10 ^ 16 * (R : ℝ)) := by rw [hKeq]; field_simp
      _ ≤ 2 / 10 ^ 16 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
      _ < d_tooth := by rw [hdt]; norm_num
  exact mul_pos hpos1 (sub_pos.2 hbound)

/-- Every point on a gear edge has norm in `[R - d_tooth, R]`. -/
theorem gear_edge_norm_bounds {R : ℕ} (hR : 1 ≤ R) (j : ℕ) {x : Plane}
    (hx : x ∈ segment ℝ (gearVert R j) (gearVert R (j + 1))) :
    (R : ℝ) - d_tooth ≤ ‖x‖ ∧ ‖x‖ ≤ (R : ℝ) := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hdt_pos : 0 < d_tooth := by unfold d_tooth; norm_num
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  have hnorm_vert : ∀ i : ℕ, ‖gearVert R i‖ = gearRadius R i := fun i => by
    rw [gearVert, norm_smul, Real.norm_eq_abs, norm_gearDir, mul_one, abs_of_pos]
    unfold gearRadius; split_ifs <;> linarith
  have hle_R : ∀ i : ℕ, ‖gearVert R i‖ ≤ (R : ℝ) := fun i => by
    rw [hnorm_vert]; unfold gearRadius; split_ifs <;> linarith
  constructor
  · -- Lower bound: write the edge starting from its valley endpoint.
    have hval_low : ∀ {v_val v_tip : Plane},
        ‖v_val‖ = (R : ℝ) - d_tooth →
        0 < inner ℝ v_val (v_tip - v_val) →
        x ∈ segment ℝ v_val v_tip →
        (R : ℝ) - d_tooth ≤ ‖x‖ := by
      intro v_val v_tip hvnorm hinner hseg
      rw [segment_eq_image' ℝ] at hseg
      obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hseg
      have hsq : ((R : ℝ) - d_tooth) ^ 2 ≤ ‖v_val + t • (v_tip - v_val)‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, hvnorm]
        have h1 : 0 ≤ 2 * (t * inner ℝ v_val (v_tip - v_val)) := by positivity
        have h2 : 0 ≤ ‖t • (v_tip - v_val)‖ ^ 2 := sq_nonneg _
        linarith
      nlinarith [norm_nonneg (v_val + t • (v_tip - v_val))]
    rcases Nat.even_or_odd j with hev | hodd
    · have hodd1 : Odd (j + 1) := hev.add_one
      have hnorm1 : ‖gearVert R (j + 1)‖ = (R : ℝ) - d_tooth := by
        rw [hnorm_vert, gearRadius, if_neg (Nat.not_even_iff_odd.2 hodd1)]
      exact hval_low hnorm1 (gear_val_tip_inner_pos hR hodd1 (Or.inr rfl))
        (by rwa [segment_symm])
    · have hnorm0 : ‖gearVert R j‖ = (R : ℝ) - d_tooth := by
        rw [hnorm_vert, gearRadius, if_neg (Nat.not_even_iff_odd.2 hodd)]
      exact hval_low hnorm0 (gear_val_tip_inner_pos hR hodd (Or.inl rfl)) hx
  · -- Upper bound: convexity of `closedBall 0 R`.
    have hsub : segment ℝ (gearVert R j) (gearVert R (j + 1)) ⊆ closedBall (0 : Plane) (R : ℝ) :=
      (convex_closedBall (0 : Plane) (R : ℝ)).segment_subset
        (by simpa [mem_closedBall, dist_zero_right] using hle_R j)
        (by simpa [mem_closedBall, dist_zero_right] using hle_R (j + 1))
    simpa [mem_closedBall, dist_zero_right] using hsub hx

/-- **Lemma 5.8 Step 1 (outer radial containment):** `gearRegion R ⊆ closedBall 0 R`. -/
theorem gearRegion_subset_closedBall {R : ℕ} (hR : 1 ≤ R) :
    gearRegion R ⊆ closedBall (0 : Plane) (R : ℝ) := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hdt_pos : 0 < d_tooth := by unfold d_tooth; norm_num
  have hle_R : ∀ i : ℕ, gearVert R i ∈ closedBall (0 : Plane) (R : ℝ) := fun i => by
    rw [mem_closedBall, dist_zero_right, gearVert, norm_smul, Real.norm_eq_abs, norm_gearDir,
      mul_one, abs_of_pos]
    · unfold gearRadius; split_ifs <;> linarith
    · unfold gearRadius; split_ifs
      · linarith
      · unfold d_tooth; linarith
  refine Set.iUnion_subset fun j => convexHull_min ?_ (convex_closedBall 0 (R : ℝ))
  rintro x (rfl | rfl | rfl)
  · simp [mem_closedBall]
  · exact hle_R j.1
  · exact hle_R (j.1 + 1)

/-- Cramer's rule in `ℝ²`: `det u v • w = det w v • u + det u w • v`. -/
private theorem cramer_plane (u v w : Plane) :
    det u v • w = det w v • u + det u w • v := by
  ext i; fin_cases i <;> simp [det] <;> ring

/-- Exact Cayley determinant identity:
`det (cayleyUnit t₁) (cayleyUnit t₂) = 2 (t₂ - t₁) (1 + t₁ t₂) / ((1 + t₁²)(1 + t₂²))`. -/
private theorem det_cayleyUnit (t₁ t₂ : ℝ) :
    det (cayleyUnit t₁) (cayleyUnit t₂) =
      2 * (t₂ - t₁) * (1 + t₁ * t₂) / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  simp only [det, cayleyUnit_zero_coord, cayleyUnit_one_coord]
  have h1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Every nonzero point `x ∈ ℝ²` lies in the nonnegative cone spanned by some adjacent pair
of gear directions `gearDir K j`, `gearDir K (j + 1)` with `j < 4K`. -/
private theorem exists_gear_sector_comb {K : ℕ} (hKpos : 0 < K) {x : Plane} (hx0 : x ≠ 0) :
    ∃ (j : ℕ) (a b : ℝ), j < 4 * K ∧ 0 ≤ a ∧ 0 ≤ b ∧
      x = a • gearDir K j + b • gearDir K (j + 1) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  -- Find quadrant `q < 4` such that rotating `x` back by `q` puts it in `{y 0 > 0, y 1 ≥ 0}`.
  have hquad : ∃ q : ℕ, q < 4 ∧ 0 < quarterTurn (4 - q) x 0 ∧ 0 ≤ quarterTurn (4 - q) x 1 := by
    by_cases h1 : 0 < x 0 ∧ 0 ≤ x 1
    · exact ⟨0, by omega, by simpa [quarterTurn] using h1.1, by simpa [quarterTurn] using h1.2⟩
    · by_cases h2 : x 0 ≤ 0 ∧ 0 < x 1
      · exact ⟨1, by omega, by simp [quarterTurn, perp]; linarith, by simp [quarterTurn, perp]; linarith⟩
      · by_cases h3 : x 0 < 0 ∧ x 1 ≤ 0
        · exact ⟨2, by omega, by simp [quarterTurn]; linarith, by simp [quarterTurn]; linarith⟩
        · have h4 : 0 ≤ x 0 ∧ x 1 < 0 := by
            by_contra hc
            have hx_eq : x 0 = 0 ∧ x 1 = 0 := by
              by_contra hne
              rcases lt_trichotomy (x 0) 0 with hx_lt | hx_eq0 | hx_gt
              · rcases lt_or_ge 0 (x 1) with hy_gt | hy_le
                · exact h2 ⟨hx_lt.le, hy_gt⟩
                · exact h3 ⟨hx_lt, hy_le⟩
              · rcases lt_trichotomy (x 1) 0 with hy_lt | hy_eq0 | hy_gt
                · exact hc ⟨hx_eq0.ge, hy_lt⟩
                · exact hne ⟨hx_eq0, hy_eq0⟩
                · exact h2 ⟨hx_eq0.le, hy_gt⟩
              · rcases lt_or_ge (x 1) 0 with hy_lt | hy_ge
                · exact hc ⟨hx_gt.le, hy_lt⟩
                · exact h1 ⟨hx_gt, hy_ge⟩
            exact hx0 (by ext i; fin_cases i <;> [exact hx_eq.1; exact hx_eq.2])
          exact ⟨3, by omega, by simp [quarterTurn, perp]; linarith, by simp [quarterTurn, perp]; linarith⟩
  obtain ⟨q, hq4, hy0, hy1⟩ := hquad
  set y : Plane := quarterTurn (4 - q) x
  have hxq : x = quarterTurn q y := by
    have hqt : ∀ a b : ℕ, ∀ v : Plane, quarterTurn a (quarterTurn b v) = quarterTurn (a + b) v := by
      intro a b v
      have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        (ext i; fin_cases i <;> simp [quarterTurn, Nat.add_mod, ha, hb, perp])
    have h4 : q + (4 - q) = 4 := by omega
    rw [hqt, h4]; simp [quarterTurn]
  have hynorm_pos : 0 < ‖y‖ := by rw [norm_quarterTurn]; exact norm_pos_iff.2 hx0
  set u : ℝ := y 0 / ‖y‖
  set v : ℝ := y 1 / ‖y‖
  have hu_pos : 0 < u := div_pos hy0 hynorm_pos
  have hv_nonneg : 0 ≤ v := div_nonneg hy1 hynorm_pos.le
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    have hsq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
    simp only [u, v]; field_simp [hynorm_pos.ne']; exact hsq
  set t : ℝ := v / (1 + u)
  have h1u_pos : 0 < 1 + u := by linarith
  have ht0 : 0 ≤ t := div_nonneg hv_nonneg h1u_pos.le
  have ht1 : t < 1 := by
    rw [div_lt_one h1u_pos]; nlinarith [sq_nonneg u, sq_nonneg v]
  have hy_cayley : y = ‖y‖ • cayleyUnit t := by
    have h1u : 1 + u ≠ 0 := h1u_pos.ne'
    have hcu : (1 - t ^ 2) / (1 + t ^ 2) = u := by
      simp only [t]; field_simp [h1u]; linear_combination -huv_sq * (1 + u)
    have hcv : (2 * t) / (1 + t ^ 2) = v := by
      simp only [t]; field_simp [h1u]; linear_combination -v * huv_sq
    ext i
    fin_cases i
    · simp [cayleyUnit, hcu, u]; field_simp [hynorm_pos.ne']
    · simp [cayleyUnit, hcv, v]; field_simp [hynorm_pos.ne']
  set k : ℕ := Nat.floor (t * (K : ℝ))
  have hk_lt : k < K := by
    rw [Nat.floor_lt (mul_nonneg ht0 hKr.le)]
    exact (mul_lt_iff_lt_one_left hKr).2 ht1
  set t₁ : ℝ := (k : ℝ) / (K : ℝ)
  set t₂ : ℝ := ((k + 1 : ℕ) : ℝ) / (K : ℝ)
  have ht₁_le : t₁ ≤ t := by
    rw [div_le_iff₀ hKr]; exact Nat.floor_le (mul_nonneg ht0 hKr.le)
  have ht_lt₂ : t < t₂ := by
    rw [lt_div_iff₀ hKr]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * (K : ℝ))
  have ht₁0 : 0 ≤ t₁ := by positivity
  have ht₂0 : 0 ≤ t₂ := by positivity
  set j : ℕ := q * K + k
  have hj_lt : j < 4 * K := by dsimp only [j]; nlinarith
  have hwj : gearDir K j = quarterTurn q (cayleyUnit t₁) := by
    have hdiv : j / K = q := by
      simp only [j]; rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hk_lt, add_zero]
    have hmod : j % K = k := by
      simp only [j]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    rw [gearDir, hdiv, hmod]
  have hwj1 : gearDir K (j + 1) = quarterTurn q (cayleyUnit t₂) := by
    by_cases hklast : k + 1 < K
    · have hdiv : (j + 1) / K = q := by
        have : j + 1 = K * q + (k + 1) := by simp [j]; ring
        rw [this, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hklast, add_zero]
      have hmod : (j + 1) % K = k + 1 := by
        have : j + 1 = K * q + (k + 1) := by simp [j]; ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hklast]
      rw [gearDir, hdiv, hmod]
    · have hk_eq : k + 1 = K := by omega
      have ht₂_eq : t₂ = 1 := by simp only [t₂, hk_eq, div_self hKr.ne']
      have hdiv : (j + 1) / K = q + 1 := by
        have : j + 1 = K * (q + 1) := by simp [j]; nlinarith
        rw [this, Nat.mul_div_cancel_left _ hKpos]
      have hmod : (j + 1) % K = 0 := by
        have : j + 1 = K * (q + 1) := by simp [j]; nlinarith
        rw [this, Nat.mul_mod_right]
      rw [gearDir, hdiv, hmod, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn_add_one,
        ht₂_eq, cayleyUnit_one]
      have hcomm : ∀ q' v, perp (quarterTurn q' v) = quarterTurn q' (perp v) := by
        intro q' v
        have hm : q' % 4 = 0 ∨ q' % 4 = 1 ∨ q' % 4 = 2 ∨ q' % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp])
      have hperp : perp (Plane.mk 1 0) = Plane.mk 0 1 := by ext i; fin_cases i <;> simp [perp]
      rw [hcomm, hperp]
  have hdet12 : 0 < det (cayleyUnit t₁) (cayleyUnit t₂) := by
    rw [det_cayleyUnit]
    have hdiff : 0 < t₂ - t₁ := by linarith
    have hfac : 0 < 1 + t₁ * t₂ := by nlinarith
    positivity
  have hdet_t2 : 0 ≤ det (cayleyUnit t) (cayleyUnit t₂) := by
    rw [det_cayleyUnit]
    have hdiff : 0 ≤ t₂ - t := by linarith
    have hfac : 0 ≤ 1 + t * t₂ := by nlinarith
    positivity
  have hdet_1t : 0 ≤ det (cayleyUnit t₁) (cayleyUnit t) := by
    rw [det_cayleyUnit]
    have hdiff : 0 ≤ t - t₁ := by linarith
    have hfac : 0 ≤ 1 + t₁ * t := by nlinarith
    positivity
  set a : ℝ := ‖y‖ * det (cayleyUnit t) (cayleyUnit t₂) / det (cayleyUnit t₁) (cayleyUnit t₂)
  set b : ℝ := ‖y‖ * det (cayleyUnit t₁) (cayleyUnit t) / det (cayleyUnit t₁) (cayleyUnit t₂)
  refine ⟨j, a, b, hj_lt, by positivity, by positivity, ?_⟩
  have hc := cramer_plane (cayleyUnit t₁) (cayleyUnit t₂) (cayleyUnit t)
  have hy_ab : y = a • cayleyUnit t₁ + b • cayleyUnit t₂ := by
    rw [hy_cayley]
    have h1 : cayleyUnit t = (det (cayleyUnit t) (cayleyUnit t₂) / det (cayleyUnit t₁) (cayleyUnit t₂)) • cayleyUnit t₁ +
        (det (cayleyUnit t₁) (cayleyUnit t) / det (cayleyUnit t₁) (cayleyUnit t₂)) • cayleyUnit t₂ := by
      apply smul_right_injective Plane hdet12.ne'
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hdet12.ne',
        mul_div_cancel₀ _ hdet12.ne']
      exact hc
    rw [h1, smul_add, smul_smul, smul_smul]
    simp only [a, b, mul_div_assoc]
  rw [hxq, hy_ab, quarterTurn_add, quarterTurn_smul, quarterTurn_smul, hwj, hwj1]

/-- **Lemma 5.8 Step 1 (inner radial containment):** `ball 0 (R - d_tooth) ⊆ gearRegion R`. -/
theorem ball_subset_gearRegion {R : ℕ} (hR : 1 ≤ R) :
    ball (0 : Plane) ((R : ℝ) - d_tooth) ⊆ gearRegion R := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  intro x hx
  have hx_norm : ‖x‖ < (R : ℝ) - d_tooth := by simpa [mem_ball, dist_zero_right] using hx
  by_cases hx0 : x = 0
  · subst hx0
    refine Set.mem_iUnion.2 ⟨⟨0, by omega⟩, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
  · obtain ⟨j, a, b, hj_lt, ha0, hb0, hx_comb⟩ := exists_gear_sector_comb hKpos hx0
    have hrj_pos : 0 < gearRadius R j := by unfold gearRadius; split_ifs <;> linarith
    have hrj1_pos : 0 < gearRadius R (j + 1) := by unfold gearRadius; split_ifs <;> linarith
    set α : ℝ := a / gearRadius R j
    set β : ℝ := b / gearRadius R (j + 1)
    have hα0 : 0 ≤ α := div_nonneg ha0 hrj_pos.le
    have hβ0 : 0 ≤ β := div_nonneg hb0 hrj1_pos.le
    have hx_verts : x = α • gearVert R j + β • gearVert R (j + 1) := by
      rw [hx_comb, gearVert, gearVert, smul_smul, smul_smul]
      simp only [α, β]
      rw [div_mul_cancel₀ _ hrj_pos.ne', div_mul_cancel₀ _ hrj1_pos.ne']
    set s : ℝ := α + β
    have hs_pos : 0 < s := by
      by_contra hle
      have hle' : α + β ≤ 0 := not_lt.1 hle
      have hαz : α = 0 := by linarith only [hle', hα0, hβ0]
      have hβz : β = 0 := by linarith only [hle', hα0, hβ0]
      rw [hαz, hβz, zero_smul, zero_smul, add_zero] at hx_verts
      exact hx0 hx_verts
    set p : Plane := (α / s) • gearVert R j + (β / s) • gearVert R (j + 1)
    have hp_seg : p ∈ segment ℝ (gearVert R j) (gearVert R (j + 1)) := by
      refine ⟨α / s, β / s, div_nonneg hα0 hs_pos.le, div_nonneg hβ0 hs_pos.le, ?_, rfl⟩
      rw [← add_div, div_self hs_pos.ne']
    have hp_norm : (R : ℝ) - d_tooth ≤ ‖p‖ := (gear_edge_norm_bounds hR j hp_seg).1
    have hx_sp : x = s • p := by
      rw [hx_verts]; simp only [p, smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne']
    have hs_lt1 : s < 1 := by
      have hnx : ‖x‖ = s * ‖p‖ := by
        rw [hx_sp, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      by_contra hs1
      have hge1 : 1 ≤ s := not_lt.1 hs1
      have hmul : (R : ℝ) - d_tooth ≤ s * ‖p‖ := by
        calc (R : ℝ) - d_tooth = 1 * ((R : ℝ) - d_tooth) := (one_mul _).symm
          _ ≤ s * ‖p‖ := mul_le_mul hge1 hp_norm hRdt_pos.le hs_pos.le
      exact not_lt.2 (hnx ▸ hmul) hx_norm
    refine Set.mem_iUnion.2 ⟨⟨j, hj_lt⟩, ?_⟩
    have hconv_hull := convex_convexHull ℝ ({(0 : Plane), gearVert R j, gearVert R (j + 1)} : Set Plane)
    have h0_mem : (0 : Plane) ∈ convexHull ℝ ({(0 : Plane), gearVert R j, gearVert R (j + 1)} : Set Plane) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    have hp_mem : p ∈ convexHull ℝ ({(0 : Plane), gearVert R j, gearVert R (j + 1)} : Set Plane) :=
      hconv_hull.segment_subset
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        hp_seg
    have hx_0p : x = (1 - s) • (0 : Plane) + s • p := by rw [smul_zero, zero_add, hx_sp]
    rw [hx_0p]
    exact hconv_hull h0_mem hp_mem (sub_nonneg.2 hs_lt1.le) hs_pos.le (sub_add_cancel 1 s)

/-- **Lemma 5.8 Step 1 (outward unit normal bound):**
For any unit normal `ν` orthogonal to a gear edge and any point `x` on that edge,
`ν · x / ‖x‖ < 1 / 50`. -/
theorem gear_outward_normal_bound {R : ℕ} (hR : 1 ≤ R) (j : ℕ) {ν x : Plane}
    (hν_unit : ‖ν‖ = 1)
    (hν_orth : inner ℝ ν (gearVert R (j + 1) - gearVert R j) = 0)
    (hx : x ∈ segment ℝ (gearVert R j) (gearVert R (j + 1))) :
    inner ℝ ν x / ‖x‖ < 1 / 50 := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hKpos : 0 < gearQuarterCount R := gearQuarterCount_pos hR
  set K := gearQuarterCount R
  set p := gearVert R j
  set q := gearVert R (j + 1)
  have hdt_pos : 0 < d_tooth := by unfold d_tooth; norm_num
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  -- Step 1: `‖q - p‖ ≥ d_tooth`.
  have hnorm_vert : ∀ i : ℕ, ‖gearVert R i‖ = gearRadius R i := fun i => by
    rw [gearVert, norm_smul, Real.norm_eq_abs, norm_gearDir, mul_one, abs_of_pos]
    unfold gearRadius; split_ifs <;> linarith
  have hlen_ge : d_tooth ≤ ‖q - p‖ := by
    have htri : |‖q‖ - ‖p‖| ≤ ‖q - p‖ := abs_norm_sub_norm_le q p
    have hdiff : |‖q‖ - ‖p‖| = d_tooth := by
      rw [hnorm_vert, hnorm_vert]
      rcases Nat.even_or_odd j with hev | hodd
      · have hne : ¬ Even (j + 1) := Nat.not_even_iff_odd.2 hev.add_one
        simp only [gearRadius, hev, hne, ↓reduceIte]
        rw [show (R : ℝ) - d_tooth - (R : ℝ) = -d_tooth by ring, abs_neg, abs_of_pos hdt_pos]
      · have hne : ¬ Even j := Nat.not_even_iff_odd.2 hodd
        have hev1 : Even (j + 1) := hodd.add_one
        simp only [gearRadius, hev1, hne, ↓reduceIte]
        rw [show (R : ℝ) - ((R : ℝ) - d_tooth) = d_tooth by ring, abs_of_pos hdt_pos]
    linarith
  have hlen_pos : 0 < ‖q - p‖ := lt_of_lt_of_le hdt_pos hlen_ge
  -- Step 2: `|det q p| ≤ 2 * 10⁻⁸ * R`.
  have hdet_bound : |det q p| ≤ 2 / 10 ^ 8 * (R : ℝ) := by
    have hdet_eq : det q p = gearRadius R (j + 1) * gearRadius R j *
        det (gearDir K (j + 1)) (gearDir K j) := by
      simp only [q, p, gearVert, det_smul_left, det_smul_right]; ring
    have hdet_w : |det (gearDir K (j + 1)) (gearDir K j)| ≤ 2 / (K : ℝ) := by
      have h1 : det (gearDir K (j + 1)) (gearDir K j) =
          det (gearDir K (j + 1) - gearDir K j) (gearDir K j) := by
        rw [show gearDir K (j + 1) - gearDir K j = gearDir K (j + 1) + (-1 : ℝ) • gearDir K j by module,
          det_add_left, det_smul_left, det_self, mul_zero, add_zero]
      rw [h1]
      calc |det (gearDir K (j + 1) - gearDir K j) (gearDir K j)|
          ≤ ‖gearDir K (j + 1) - gearDir K j‖ * ‖gearDir K j‖ := abs_det_le _ _
        _ = ‖gearDir K (j + 1) - gearDir K j‖ := by rw [norm_gearDir, mul_one]
        _ ≤ 2 / (K : ℝ) := gearDir_chord_le hKpos j
    have hr_le : ∀ i, |gearRadius R i| ≤ (R : ℝ) := fun i => by
      unfold gearRadius; split_ifs
      · rw [abs_of_pos (by linarith)]
      · rw [abs_of_pos hRdt_pos]; linarith
    rw [hdet_eq, abs_mul, abs_mul]
    have hKeq : (K : ℝ) = 10 ^ 8 * (R : ℝ) := by simp [K, gearQuarterCount]; norm_num
    calc |gearRadius R (j + 1)| * |gearRadius R j| * |det (gearDir K (j + 1)) (gearDir K j)|
        ≤ (R : ℝ) * (R : ℝ) * (2 / (K : ℝ)) := by
          gcongr
          · exact hr_le (j + 1)
          · exact hr_le j
      _ = 2 / 10 ^ 8 * (R : ℝ) := by rw [hKeq]; field_simp
  -- Step 3: `|inner ℝ ν x| = |det q p| / ‖q - p‖ ≤ R / 100`.
  have hinner_const : inner ℝ ν x = inner ℝ ν p := by
    rw [segment_eq_image' ℝ] at hx
    obtain ⟨t, -, rfl⟩ := hx
    rw [inner_add_right, real_inner_smul_right, hν_orth, mul_zero, add_zero]
  -- Since `ν` is a unit vector orthogonal to `q - p`, `|inner ℝ ν p| * ‖q - p‖ = |det (q - p) p| = |det q p|`.
  have hν_perp : |inner ℝ ν p| * ‖q - p‖ = |det q p| := by
    have hdet_qp : det (q - p) p = det q p := by
      rw [show q - p = q + (-1 : ℝ) • p by module, det_add_left, det_smul_left, det_self,
        mul_zero, add_zero]
    rw [← hdet_qp]
    -- `inner ℝ ν (q - p) = 0` means `det (perp ν) (q - p) = 0`, so `q - p = r • perp ν` for some `r`.
    have hdet0 : det (perp ν) (q - p) = 0 := by rw [det_perp_left, hν_orth, neg_zero]
    have hperp_ne : perp ν ≠ 0 := by
      intro h; have := congrArg (fun v => ‖v‖) h; rw [norm_perp, hν_unit, norm_zero] at this; norm_num at this
    obtain ⟨c, hc⟩ := (det_eq_zero_iff_smul (perp ν) (q - p) hperp_ne).1 hdet0
    rw [hc, norm_smul, Real.norm_eq_abs, norm_perp, hν_unit, mul_one, det_smul_left,
      det_perp_left, abs_mul, abs_neg]
    ring
  have hinner_le : |inner ℝ ν x| ≤ (R : ℝ) / 100 := by
    rw [hinner_const]
    have h1 : |inner ℝ ν p| = |det q p| / ‖q - p‖ := eq_div_of_mul_eq hlen_pos.ne' hν_perp
    rw [h1]
    calc |det q p| / ‖q - p‖
        ≤ (2 / 10 ^ 8 * (R : ℝ)) / d_tooth := by
          exact div_le_div₀ (by positivity) hdet_bound hdt_pos hlen_ge
      _ = (R : ℝ) / 100 := by unfold d_tooth; ring
  -- Step 4: Divide by `‖x‖ ≥ R - d_tooth`.
  have hx_ge : (R : ℝ) - d_tooth ≤ ‖x‖ := (gear_edge_norm_bounds hR j hx).1
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hRdt_pos hx_ge
  calc inner ℝ ν x / ‖x‖
      ≤ |inner ℝ ν x| / ‖x‖ := div_le_div_of_nonneg_right (le_abs_self _) hx_pos.le
    _ ≤ ((R : ℝ) / 100) / ((R : ℝ) - d_tooth) :=
        div_le_div₀ (by positivity) hinner_le hRdt_pos hx_ge
    _ < 1 / 50 := by
        rw [div_lt_div_iff₀ hRdt_pos (by norm_num : (0 : ℝ) < 50)]
        unfold d_tooth; linarith

/-- **Lemma 5.8 Step 1 (left axis tip):** `gearVert R (2 * K) = (-R, 0)`. -/
theorem gear_left_tip {R : ℕ} (hR : 1 ≤ R) :
    gearVert R (2 * gearQuarterCount R) = Plane.mk (-(R : ℝ)) 0 := by
  have hev : Even (2 * gearQuarterCount R) := ⟨gearQuarterCount R, by ring⟩
  rw [gearVert, gearRadius, if_pos hev, gearDir_two_mul _ (gearQuarterCount_pos hR)]
  ext i; fin_cases i <;> simp

/-- **Lemma 5.8 Step 1 (nonaxis gear vertex coordinate bound):**
Every nonaxis gear vertex (i.e. `¬ (K ∣ j)`) has both coordinate magnitudes strictly above
`9 * 10⁻⁹ > w_slit / 2`. -/
theorem gear_nonaxis_coord_gt {R : ℕ} (hR : 1 ≤ R) {j : ℕ}
    (hnonaxis : ¬ (gearQuarterCount R ∣ j)) :
    9 / 10 ^ 9 < |(gearVert R j) 0| ∧ 9 / 10 ^ 9 < |(gearVert R j) 1| := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hrem_pos : 0 < j % K := Nat.pos_of_ne_zero (fun h => hnonaxis (Nat.dvd_of_mod_eq_zero h))
  have hrem_lt : j % K < K := Nat.mod_lt j hKpos
  set t : ℝ := ((j % K : ℕ) : ℝ) / (K : ℝ)
  have ht_ge : 1 / (K : ℝ) ≤ t := by
    apply div_le_div_of_nonneg_right _ hKr.le; exact_mod_cast hrem_pos
  have ht_le : t ≤ 1 - 1 / (K : ℝ) := by
    have hk1 : ((j % K : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by
      have : j % K + 1 ≤ K := hrem_lt
      have hcast : ((j % K : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    rw [show 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / (K : ℝ) by field_simp [hKr.ne']]
    exact div_le_div_of_nonneg_right hk1 hKr.le
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht1 : t < 1 := lt_of_le_of_lt ht_le (by linarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity])
  -- Show both coordinates of `cayleyUnit t` strictly exceed `1 / K`.
  have hcx : 1 / (K : ℝ) < cayleyUnit t 0 := by
    simp only [cayleyUnit_zero_coord]
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have h1t : 1 / (K : ℝ) ≤ 1 - t := by linarith
    have hsq : t ^ 2 < t := by nlinarith
    have hmul : (1 / (K : ℝ)) * (1 + t ^ 2) < (1 - t) * (1 + t) := by
      calc (1 / (K : ℝ)) * (1 + t ^ 2)
          ≤ (1 - t) * (1 + t ^ 2) := mul_le_mul_of_nonneg_right h1t hden.le
        _ < (1 - t) * (1 + t) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hcy : 1 / (K : ℝ) < cayleyUnit t 1 := by
    simp only [cayleyUnit_one_coord]
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have hlt2 : 1 + t ^ 2 < 2 := by nlinarith
    calc (1 / (K : ℝ)) * (1 + t ^ 2) ≤ t * (1 + t ^ 2) := mul_le_mul_of_nonneg_right ht_ge hden.le
      _ < t * 2 := mul_lt_mul_of_pos_left hlt2 ht0
      _ = 2 * t := by ring
  -- Quarter turns preserve the set of coordinate magnitudes `{|v 0|, |v 1|}`.
  have hdir_gt : 1 / (K : ℝ) < |(gearDir K j) 0| ∧ 1 / (K : ℝ) < |(gearDir K j) 1| := by
    rw [gearDir]
    change 1 / (K : ℝ) < |quarterTurn (j / K) (cayleyUnit t) 0| ∧
      1 / (K : ℝ) < |quarterTurn (j / K) (cayleyUnit t) 1|
    have hmod : (j / K) % 4 = 0 ∨ (j / K) % 4 = 1 ∨ (j / K) % 4 = 2 ∨ (j / K) % 4 = 3 := by omega
    have hcx_pos : 0 < cayleyUnit t 0 := lt_trans (by positivity) hcx
    have hcy_pos : 0 < cayleyUnit t 1 := lt_trans (by positivity) hcy
    rcases hmod with h | h | h | h
    · simp only [quarterTurn, h, abs_of_pos hcx_pos, abs_of_pos hcy_pos]; exact ⟨hcx, hcy⟩
    · simp only [quarterTurn, h, perp_zero, perp_one, abs_neg, abs_of_pos hcx_pos, abs_of_pos hcy_pos]
      exact ⟨hcy, hcx⟩
    · simp only [quarterTurn, h, PiLp.neg_apply, abs_neg, abs_of_pos hcx_pos, abs_of_pos hcy_pos]
      exact ⟨hcx, hcy⟩
    · simp only [quarterTurn, h, PiLp.neg_apply, perp_zero, perp_one, neg_neg, abs_neg,
        abs_of_pos hcx_pos, abs_of_pos hcy_pos]
      exact ⟨hcy, hcx⟩
  -- Multiply by `gearRadius R j ≥ R - d_tooth`.
  have hrad_ge : (R : ℝ) - d_tooth ≤ gearRadius R j := by
    unfold gearRadius; split_ifs <;> unfold d_tooth <;> linarith
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  have hrad_pos : 0 < gearRadius R j := lt_of_lt_of_le hRdt_pos hrad_ge
  have hval_gt : 9 / 10 ^ 9 < ((R : ℝ) - d_tooth) / (K : ℝ) := by
    have hKeq : (K : ℝ) = 10 ^ 8 * (R : ℝ) := by simp [K, gearQuarterCount]; norm_num
    rw [hKeq, lt_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 8 * (R : ℝ))]
    unfold d_tooth; linarith
  have hscale : ∀ c : ℝ, 1 / (K : ℝ) < |c| → 9 / 10 ^ 9 < |gearRadius R j * c| := fun c hc => by
    rw [abs_mul, abs_of_pos hrad_pos]
    calc 9 / 10 ^ 9 < ((R : ℝ) - d_tooth) / (K : ℝ) := hval_gt
      _ = ((R : ℝ) - d_tooth) * (1 / (K : ℝ)) := by ring
      _ ≤ gearRadius R j * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_right hrad_ge (by positivity)
      _ < gearRadius R j * |c| := mul_lt_mul_of_pos_left hc hrad_pos
  exact ⟨hscale _ hdir_gt.1, hscale _ hdir_gt.2⟩

/-- **Lemma 5.8 Step 1 (slit meets gear boundary exclusively on the two edges incident to `(-R, 0)`):**
For any gear edge `(j, j + 1)` with `j < 4K` not incident to vertex `2K` (`(-R, 0)`),
every point `x` on that edge in the left half-plane `x 0 ≤ 0` satisfies `w_slit / 2 < |x 1|`. -/
theorem gear_slit_exclusive_edges {R : ℕ} (hR : 1 ≤ R) {j : ℕ}
    (hj : j < 4 * gearQuarterCount R)
    (hnot1 : j ≠ 2 * gearQuarterCount R)
    (hnot2 : j + 1 ≠ 2 * gearQuarterCount R)
    {x : Plane} (hx : x ∈ segment ℝ (gearVert R j) (gearVert R (j + 1)))
    (hx_left : x 0 ≤ 0) :
    w_slit / 2 < |x 1| := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  have hrad_pos : ∀ i, 0 < gearRadius R i := fun i => by
    unfold gearRadius; split_ifs <;> linarith
  have hws : w_slit / 2 < 9 / 10 ^ 9 := by unfold w_slit; norm_num
  have hwsR : w_slit / 2 < (R : ℝ) := by unfold w_slit; linarith
  -- Helper: coordinates of `cayleyUnit t` for `t ∈ [0, 1)`.
  have hcu_nonneg : ∀ i : ℕ, 0 < cayleyUnit (((i % K : ℕ) : ℝ) / K) 0 ∧
      0 ≤ cayleyUnit (((i % K : ℕ) : ℝ) / K) 1 := fun i => by
    have hlt : ((i % K : ℕ) : ℝ) / (K : ℝ) < 1 := by
      rw [div_lt_one hKr]; exact_mod_cast Nat.mod_lt i hKpos
    have hge : 0 ≤ ((i % K : ℕ) : ℝ) / (K : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · simp only [cayleyUnit_zero_coord]; apply div_pos _ (by positivity); nlinarith
    · simp only [cayleyUnit_one_coord]; positivity
  -- Split by which quadrant `j` belongs to.
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
  have hcoord : ∀ idx : Fin 2,
      (gearVert R j + s • (gearVert R (j + 1) - gearVert R j)) idx =
        (1 - s) * (gearVert R j) idx + s * (gearVert R (j + 1)) idx := fun idx => by
    simp; ring
  have hx0_eq := hcoord 0
  have hx1_eq := hcoord 1
  rw [hx0_eq] at hx_left
  rw [hx1_eq]
  have hcomb_gt : ∀ {a b c : ℝ}, c < a → c < b → c < (1 - s) * a + s * b := by
    intro a b c ha hb
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa using ha
    · have h1 : 0 ≤ (1 - s) * (a - c) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 < s * (b - c) := mul_pos hs_pos (by linarith)
      linarith
  have hcomb_lt : ∀ {a b c : ℝ}, a < c → b < c → (1 - s) * a + s * b < c := by
    intro a b c ha hb
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa using ha
    · have h1 : (1 - s) * (a - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : s * (b - c) < 0 := mul_neg_of_pos_of_neg hs_pos (by linarith)
      linarith
  by_cases hq0 : j < K
  · -- Quadrant 0: `gearVert R j` has `x > 0`, `gearVert R (j+1)` has `x ≥ 0`.
    have hj_x_pos : 0 < (gearVert R j) 0 := by
      have hdiv : j / K = 0 := Nat.div_eq_of_lt hq0
      simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
      rw [show gearDir K j 0 = cayleyUnit (((j % K : ℕ) : ℝ) / K) 0 by simp [gearDir, hdiv, quarterTurn]]
      exact mul_pos (hrad_pos j) (hcu_nonneg j).1
    by_cases hj1_lt : j + 1 < K
    · have hj1_x_pos : 0 < (gearVert R (j + 1)) 0 := by
        have hdiv : (j + 1) / K = 0 := Nat.div_eq_of_lt hj1_lt
        simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
        rw [show gearDir K (j + 1) 0 = cayleyUnit ((((j + 1) % K : ℕ) : ℝ) / K) 0 by simp [gearDir, hdiv, quarterTurn]]
        exact mul_pos (hrad_pos (j + 1)) (hcu_nonneg (j + 1)).1
      exact absurd hx_left (not_le.2 (hcomb_gt hj_x_pos hj1_x_pos))
    · have hj1_eq : j + 1 = K := by omega
      have hK_ev : Even K := gearQuarterCount_even R
      have hj1_vert : gearVert R (j + 1) = Plane.mk 0 (R : ℝ) := by
        rw [hj1_eq, gearVert, gearRadius, if_pos hK_ev, gearDir,
          Nat.div_self hKpos, Nat.mod_self, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn]
        ext i; fin_cases i <;> simp [perp]
      rw [hj1_vert] at hx_left ⊢
      simp at hx_left
      have hs_eq1 : s = 1 := by nlinarith
      rw [hs_eq1]; simp [abs_of_pos (by linarith : (0 : ℝ) < (R : ℝ)), hwsR]
  · by_cases hq1 : j < 2 * K
    · -- Quadrant 1 (`K ≤ j < 2K - 1`): both endpoints have `y > 9/10^9`.
      have hK_ev : Even K := gearQuarterCount_even R
      have hy_gt : ∀ i : ℕ, K ≤ i → i < 2 * K → 9 / 10 ^ 9 < (gearVert R i) 1 := by
        intro i hi1 hi2
        by_cases hiK : i = K
        · rw [hiK, gearVert, gearRadius, if_pos hK_ev, gearDir,
            Nat.div_self hKpos, Nat.mod_self, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn]
          simp [perp]; linarith
        · have hnd : ¬ (K ∣ i) := by
            rintro ⟨c, hc⟩
            have hc1 : c = 1 := by nlinarith
            rw [hc1, mul_one] at hc; exact hiK hc
          have hgt := (gear_nonaxis_coord_gt hR hnd).2
          have hdiv : i / K = 1 := by
            have h1 : i = K * 1 + (i - K) := by omega
            rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
          have hpos : 0 < (gearVert R i) 1 := by
            simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
            rw [show gearDir K i 1 = cayleyUnit (((i % K : ℕ) : ℝ) / K) 0 by simp [gearDir, hdiv, quarterTurn, perp]]
            exact mul_pos (hrad_pos i) (hcu_nonneg i).1
          rwa [abs_of_pos hpos] at hgt
      have h1 := hy_gt j (by omega) hq1
      have h2 := hy_gt (j + 1) (by omega) (by omega)
      have hcomb := hcomb_gt h1 h2
      have hpos : 0 < (1 - s) * (gearVert R j) 1 + s * (gearVert R (j + 1)) 1 := by linarith
      rw [abs_of_pos hpos]; linarith
    · by_cases hq2 : j < 3 * K
      · -- Quadrant 2 (`2K < j < 3K`): both endpoints have `y < -9/10^9`.
        have h3K_ev : Even (3 * K) := by
          obtain ⟨m, hm⟩ := gearQuarterCount_even R; exact ⟨3 * m, by omega⟩
        have hy_lt : ∀ i : ℕ, 2 * K < i → i ≤ 3 * K → (gearVert R i) 1 < -(9 / 10 ^ 9) := by
          intro i hi1 hi2
          by_cases hi3K : i = 3 * K
          · rw [hi3K, gearVert, gearRadius, if_pos h3K_ev, gearDir,
              Nat.mul_div_cancel 3 hKpos, Nat.mul_mod_left, Nat.cast_zero, zero_div,
              cayleyUnit_zero, quarterTurn]
            simp [perp]; linarith
          · have hnd : ¬ (K ∣ i) := by
              rintro ⟨c, hc⟩
              have hi3 : i < 3 * K := lt_of_le_of_ne hi2 hi3K
              have hlt3 : c < 3 := by nlinarith
              have hgt2 : 2 < c := by nlinarith
              omega
            have hgt := (gear_nonaxis_coord_gt hR hnd).2
            have hdiv : i / K = 2 := by
              have h1 : i = K * 2 + (i - 2 * K) := by omega
              rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
            have hneg : (gearVert R i) 1 < 0 := by
              have hrem : 0 < i % K := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
              have hcy_pos : 0 < cayleyUnit (((i % K : ℕ) : ℝ) / K) 1 := by
                simp only [cayleyUnit_one_coord]; positivity
              simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
              rw [show gearDir K i 1 = -cayleyUnit (((i % K : ℕ) : ℝ) / K) 1 by simp [gearDir, hdiv, quarterTurn]]
              nlinarith [hrad_pos i]
            rw [abs_of_neg hneg] at hgt; linarith
        have h1 := hy_lt j (by omega) (by omega)
        have h2 := hy_lt (j + 1) (by omega) (by omega)
        have hcomb := hcomb_lt h1 h2
        have hneg : (1 - s) * (gearVert R j) 1 + s * (gearVert R (j + 1)) 1 < 0 := by linarith
        rw [abs_of_neg hneg]; linarith
      · -- Quadrant 3 (`3K ≤ j < 4K`): `gearVert R (j+1)` has `x > 0`, `gearVert R j` has `x ≥ 0`.
        have h3K_ev : Even (3 * K) := by
          obtain ⟨m, hm⟩ := gearQuarterCount_even R; exact ⟨3 * m, by omega⟩
        have hj1_x_pos : 0 < (gearVert R (j + 1)) 0 := by
          by_cases hj1_4K : j + 1 = 4 * K
          · have h4K_ev : Even (4 * K) := ⟨2 * K, by ring⟩
            rw [hj1_4K, gearVert, gearRadius, if_pos h4K_ev, gearDir,
              Nat.mul_div_cancel 4 hKpos, Nat.mul_mod_left, Nat.cast_zero, zero_div,
              cayleyUnit_zero, quarterTurn]
            simp; linarith
          · have hdiv : (j + 1) / K = 3 := by
              have h1 : j + 1 = K * 3 + (j + 1 - 3 * K) := by omega
              rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
            have hrem : 0 < (j + 1) % K := by
              have h1 : j + 1 = K * 3 + (j + 1 - 3 * K) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
            have hcy_pos : 0 < cayleyUnit ((((j + 1) % K : ℕ) : ℝ) / K) 1 := by
              simp only [cayleyUnit_one_coord]; positivity
            simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
            rw [show gearDir K (j + 1) 0 = cayleyUnit ((((j + 1) % K : ℕ) : ℝ) / K) 1 by
              simp [gearDir, hdiv, quarterTurn, perp]]
            exact mul_pos (hrad_pos (j + 1)) hcy_pos
        by_cases hj_3K : j = 3 * K
        · have hj_vert : gearVert R j = Plane.mk 0 (-(R : ℝ)) := by
            rw [hj_3K, gearVert, gearRadius, if_pos h3K_ev, gearDir,
              Nat.mul_div_cancel 3 hKpos, Nat.mul_mod_left, Nat.cast_zero, zero_div,
              cayleyUnit_zero, quarterTurn]
            ext i; fin_cases i <;> simp [perp]
          rw [hj_vert] at hx_left ⊢
          simp at hx_left
          have hs_eq0 : s = 0 := by nlinarith
          rw [hs_eq0]; simp [abs_of_pos (by linarith : (0 : ℝ) < (R : ℝ)), hwsR]
        · have hj_x_pos : 0 < (gearVert R j) 0 := by
            have hdiv : j / K = 3 := by
              have h1 : j = K * 3 + (j - 3 * K) := by omega
              rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
            have hrem : 0 < j % K := by
              have h1 : j = K * 3 + (j - 3 * K) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
            have hcy_pos : 0 < cayleyUnit (((j % K : ℕ) : ℝ) / K) 1 := by
              simp only [cayleyUnit_one_coord]; positivity
            simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
            rw [show gearDir K j 0 = cayleyUnit (((j % K : ℕ) : ℝ) / K) 1 by
              simp [gearDir, hdiv, quarterTurn, perp]]
            exact mul_pos (hrad_pos j) hcy_pos
          exact absurd hx_left (not_le.2 (hcomb_gt hj_x_pos hj1_x_pos))

end GearGeometry

end ConnLean
