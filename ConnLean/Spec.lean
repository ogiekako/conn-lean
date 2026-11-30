import ConnLean.Defs
import ConnLean.PolyTime
import ConnLean.PolygonTopology

/-!
# Minimal Trusted Specification of `CONN` and `PLL-ETR` (`ConnLean.Spec`)

This file defines the single, self-contained, elementary specification of `CONN`
(Definition 1.1 of *The Complexity of Connecting Polygons*) shared by BOTH the upper bound
(`CONN ≤_m PLL-ETR`) and the lower bound (`PLL-ETR ≤_m CONN`):

- `RatSimplePolygon`: a simple closed polygon in `ℝ²` (`Schoenflies.ClosedPolygon m`)
  whose `m + 3` vertices are given by explicit rational coordinates `verts : ZMod (m + 3) → ℚ × ℚ`.
- `ConnInstance`: a finite nonempty family of `n ≥ 1` rational simple polygons.
- `CONN.Accepted`: existence of proper planar rigid motions `M : Fin n → PlaneRigidMotion`
  such that the placed open interiors `(M i).apply '' (pieces i).interior` are pairwise disjoint
  and `interior (⋃ i, (M i).apply '' (pieces i).region)` is connected.

Every theorem in `Main.lean` — in particular `theorem_1_5 : PolyManyOneEquiv CONN.Accepted PLLETR.Accepted` —
is stated directly against this minimal specification.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Rational Simple Polygons and `CONN` -/

/-- Embed a rational point `(x, y) ∈ ℚ × ℚ` into `Schoenflies.Plane`. -/
noncomputable def ratPointToPlane (p : ℚ × ℚ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)]

@[simp] lemma ratPointToPlane_zero (p : ℚ × ℚ) : ratPointToPlane p 0 = (p.1 : ℝ) := rfl
@[simp] lemma ratPointToPlane_one (p : ℚ × ℚ) : ratPointToPlane p 1 = (p.2 : ℝ) := rfl

lemma ratPointToPlane_smul (c : ℚ) (p : ℚ × ℚ) :
    ratPointToPlane (c * p.1, c * p.2) = (c : ℝ) • ratPointToPlane p := by
  ext i
  fin_cases i <;> simp [ratPointToPlane]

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

/-- A simple closed polygon with `m + 3` rational vertices in cyclic order.
Its data consists solely of the vertex count `m` and explicit rational coordinates `verts`;
simplicity is carried as a `Prop` witness `isSimple` so constructions of `RatSimplePolygon`
are 100% computable. -/
structure RatSimplePolygon where
  m : ℕ
  verts : ZMod (m + 3) → ℚ × ℚ
  isSimple : ∃ poly : Schoenflies.ClosedPolygon m, ∀ i, poly.vertex i = ratPointToPlane (verts i)

namespace RatSimplePolygon

/-- Uniqueness of `Schoenflies.ClosedPolygon` from its vertex function. -/
lemma closedPolygon_ext {m : ℕ} {P Q : Schoenflies.ClosedPolygon m}
    (h : ∀ i, P.vertex i = Q.vertex i) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-- The underlying `Schoenflies.ClosedPolygon` in `ℝ²` (uniquely determined by `verts`). -/
noncomputable def poly (P : RatSimplePolygon) : Schoenflies.ClosedPolygon P.m :=
  P.isSimple.choose

/-- Every vertex of `P.poly` equals the real embedding of `P.verts`. -/
lemma verts_eq (P : RatSimplePolygon) (i : ZMod (P.m + 3)) :
    P.poly.vertex i = ratPointToPlane (P.verts i) :=
  P.isSimple.choose_spec i

/-- `P.poly` equals any `ClosedPolygon` with the same vertex coordinates. -/
lemma poly_eq (P : RatSimplePolygon) (Q : Schoenflies.ClosedPolygon P.m)
    (hQ : ∀ i, Q.vertex i = ratPointToPlane (P.verts i)) : P.poly = Q :=
  closedPolygon_ext fun i => (P.verts_eq i).trans (hQ i).symm

/-- Forget rationality to obtain the underlying `SimplePolygon`. -/
noncomputable def toSimplePolygon (P : RatSimplePolygon) : SimplePolygon :=
  ⟨P.m, P.poly⟩

/-- The open Jordan interior of `P`. -/
noncomputable def interior (P : RatSimplePolygon) : Set Plane :=
  P.toSimplePolygon.polyInt

/-- The closed polygonal region of `P` (closure of its Jordan interior). -/
noncomputable def region (P : RatSimplePolygon) : Set Plane :=
  P.toSimplePolygon.polyRegion

/-- Bit-size of a rational simple polygon: vertex count plus sum of coordinate bit-sizes. -/
def bitSize (P : RatSimplePolygon) : ℕ :=
  (P.m + 3) + ∑ i : Fin (P.m + 3),
    (ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).1 +
     ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).2)

instance : Sized RatSimplePolygon where
  bitSize := RatSimplePolygon.bitSize

/-- Positive rational uniform dilation of a `RatSimplePolygon` (computable). -/
def scale (c : ℚ) (hc : 0 < c) (P : RatSimplePolygon) : RatSimplePolygon where
  m := P.m
  verts i := (c * (P.verts i).1, c * (P.verts i).2)
  isSimple :=
    ⟨{ vertex := fun i => (c : ℝ) • P.poly.vertex i
       vertex_inj := fun i j hij => by
         have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
         exact P.poly.vertex_inj (smul_right_injective Plane hcR hij)
       edges_meet := fun i j hij => by
         have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
         have himg : ∀ k, segment ℝ ((c : ℝ) • P.poly.vertex k) ((c : ℝ) • P.poly.vertex (k + 1)) =
             (fun x : Plane => (c : ℝ) • x) '' P.poly.edge k := fun k => by
           rw [ClosedPolygon.edge]
           exact (image_smul_segment_plane (c : ℝ) (P.poly.vertex k) (P.poly.vertex (k + 1))).symm
         rw [himg i, himg j, ← Set.image_inter (smul_right_injective Plane hcR)]
         intro y hy
         rcases hy with ⟨x, hx, rfl⟩
         rcases P.poly.edges_meet i j hij hx with rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr rfl
       corner := fun i => by
         have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
         have hsub1 : (c : ℝ) • P.poly.vertex (i - 1) - (c : ℝ) • P.poly.vertex i =
             (c : ℝ) • (P.poly.vertex (i - 1) - P.poly.vertex i) := (smul_sub _ _ _).symm
         have hsub2 : (c : ℝ) • P.poly.vertex (i + 1) - (c : ℝ) • P.poly.vertex i =
             (c : ℝ) • (P.poly.vertex (i + 1) - P.poly.vertex i) := (smul_sub _ _ _).symm
         rw [hsub1, hsub2]
         have hdet : Plane.det ((c : ℝ) • (P.poly.vertex (i - 1) - P.poly.vertex i))
             ((c : ℝ) • (P.poly.vertex (i + 1) - P.poly.vertex i)) =
             (c : ℝ) * (c : ℝ) * Plane.det (P.poly.vertex (i - 1) - P.poly.vertex i)
               (P.poly.vertex (i + 1) - P.poly.vertex i) := by
           simp [Plane.det]; ring
         rw [hdet]
         exact mul_ne_zero (mul_ne_zero hcR hcR) (P.poly.corner i) },
     fun i => by simp [P.verts_eq i, ratPointToPlane_smul]⟩

@[simp] lemma scale_poly_vertex (c : ℚ) (hc : 0 < c) (P : RatSimplePolygon) (i : ZMod (P.m + 3)) :
    (P.scale c hc).poly.vertex i = (c : ℝ) • P.poly.vertex i := by
  rw [(P.scale c hc).verts_eq i, P.verts_eq i]
  exact ratPointToPlane_smul c (P.verts i)

lemma carrier_scale (c : ℚ) (hc : 0 < c) (P : RatSimplePolygon) :
    (P.scale c hc).toSimplePolygon.carrier = (fun x : Plane => (c : ℝ) • x) '' P.toSimplePolygon.carrier := by
  simp only [SimplePolygon.carrier, toSimplePolygon, ClosedPolygon.carrier, ClosedPolygon.edge,
    Set.image_iUnion]
  change (⋃ i : ZMod (P.m + 3), segment ℝ ((P.scale c hc).poly.vertex i)
    ((P.scale c hc).poly.vertex (i + (1 : ZMod (P.m + 3))))) = _
  congr 1; funext i
  rw [scale_poly_vertex, scale_poly_vertex]
  exact (image_smul_segment_plane (c : ℝ) (P.poly.vertex i) (P.poly.vertex (i + 1))).symm

lemma interior_scale (c : ℚ) (hc : 0 < c) (P : RatSimplePolygon) :
    (P.scale c hc).interior = (fun x : Plane => (c : ℝ) • x) '' P.interior := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  have himg_compl : (fun x : Plane => (c : ℝ) • x) '' P.poly.carrierᶜ =
      ((fun x : Plane => (c : ℝ) • x) '' P.poly.carrier)ᶜ := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hx ((smul_right_injective Plane hcR hyx) ▸ hy)
    · intro hz
      refine ⟨(c : ℝ)⁻¹ • z, fun hmem => hz ⟨(c : ℝ)⁻¹ • z, hmem, smul_inv_smul₀ hcR z⟩,
        smul_inv_smul₀ hcR z⟩
  have hbdd_iff : ∀ S : Set Plane, IsBounded ((fun x : Plane => (c : ℝ) • x) '' S) ↔ IsBounded S := by
    intro S
    constructor
    · intro h
      have hpre : (fun x : Plane => (c : ℝ)⁻¹ • x) '' ((fun x : Plane => (c : ℝ) • x) '' S) = S := by
        ext x; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [inv_smul_smul₀ hcR]
        · intro hx; exact ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hcR x⟩
      rw [← hpre]
      exact isBounded_image_smul_plane (c : ℝ)⁻¹ h
    · exact isBounded_image_smul_plane (c : ℝ)
  ext y
  have hy_eq : y = (c : ℝ) • ((c : ℝ)⁻¹ • y) := (smul_inv_smul₀ hcR y).symm
  rw [hy_eq]
  set x := (c : ℝ)⁻¹ • y
  have hcar : (P.scale c hc).poly.carrier = (fun z : Plane => (c : ℝ) • z) '' P.poly.carrier :=
    carrier_scale c hc P
  simp only [interior, SimplePolygon.polyInt, toSimplePolygon, hcar,
    Schoenflies.mem_inside_iff, Set.mem_image,
    (smul_right_injective Plane hcR).eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have hcomp : connectedComponentIn ((fun z : Plane => (c : ℝ) • z) '' P.poly.carrierᶜ) ((c : ℝ) • x) =
        (fun z : Plane => (c : ℝ) • z) '' connectedComponentIn P.poly.carrierᶜ x :=
      (f.image_connectedComponentIn hx).symm
    rw [← himg_compl, hcomp] at hb
    exact (hbdd_iff _).mp hb
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have hcomp : connectedComponentIn ((fun z : Plane => (c : ℝ) • z) '' P.poly.carrierᶜ) ((c : ℝ) • x) =
        (fun z : Plane => (c : ℝ) • z) '' connectedComponentIn P.poly.carrierᶜ x :=
      (f.image_connectedComponentIn hx).symm
    rw [← himg_compl, hcomp]
    exact (hbdd_iff _).mpr hb

lemma region_scale (c : ℚ) (hc : 0 < c) (P : RatSimplePolygon) :
    (P.scale c hc).region = (fun x : Plane => (c : ℝ) • x) '' P.region := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  change closure (P.scale c hc).interior = f '' closure P.interior
  rw [interior_scale c hc P]
  exact (f.image_closure P.interior).symm

end RatSimplePolygon

/-- **Definition 1.1 (`CONN` instance)**: A finite nonempty family of rational simple polygons. -/
structure ConnInstance where
  n : ℕ
  hn : 1 ≤ n
  pieces : Fin n → RatSimplePolygon

instance : Sized ConnInstance where
  bitSize inst := inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i)

/-- **Definition 1.1 (`CONN` acceptance)**:
There exist proper rigid motions `M : Fin inst.n → PlaneRigidMotion` such that
1. the placed open interiors are pairwise disjoint, and
2. the interior of the union of the placed closed regions is connected. -/
def CONN.Accepted (inst : ConnInstance) : Prop :=
  ∃ M : Fin inst.n → PlaneRigidMotion,
    (∀ i j : Fin inst.n, i ≠ j →
      Disjoint ((M i).apply '' (inst.pieces i).interior)
               ((M j).apply '' (inst.pieces j).interior)) ∧
    IsConnected (_root_.interior (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region))

/-- **Lemma 2.3 applied directly to `CONN.Accepted`**:
`CONN.Accepted inst` holds iff there exist rigid motions `M` yielding pairwise interior-disjoint
placed polygons whose positive-length segment-contact graph is connected. -/
theorem CONN.Accepted_iff_contactConnected (inst : ConnInstance) :
    CONN.Accepted inst ↔
      ∃ M : Fin inst.n → PlaneRigidMotion,
        (∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt) ∧
        contactConnected (fun i => (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon) := by
  unfold CONN.Accepted
  constructor <;> rintro ⟨M, hdisj, hconn⟩
  · have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt := by
      intro i j hij
      rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneRigidMotion.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    rw [← hreg] at hconn
    exact ⟨M, hdisj', (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj').mp hconn⟩
  · have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).apply '' (inst.pieces i).interior)
                 ((M j).apply '' (inst.pieces j).interior) := by
      intro i j hij
      change Disjoint ((M i).apply '' (inst.pieces i).toSimplePolygon.polyInt)
                      ((M j).apply '' (inst.pieces j).toSimplePolygon.polyInt)
      rw [← PlaneRigidMotion.polyInt_mapSimplePolygon, ← PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneRigidMotion.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    refine ⟨M, hdisj', ?_⟩
    rw [← hreg]
    exact (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj).mpr hconn

/-- Scaling all pieces of a `ConnInstance` by a positive rational `c > 0` (computable). -/
def ConnInstance.scale (c : ℚ) (hc : 0 < c) (inst : ConnInstance) : ConnInstance where
  n := inst.n
  hn := inst.hn
  pieces i := (inst.pieces i).scale c hc

/-- Uniform positive rational scaling preserves `CONN.Accepted`. -/
theorem CONN.Accepted_scale (c : ℚ) (hc : 0 < c) (inst : ConnInstance) :
    CONN.Accepted (inst.scale c hc) ↔ CONN.Accepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  have hcomm : ∀ (M : PlaneRigidMotion) (x : Plane),
      (⟨M.rot, M.rot_unit, (c : ℝ) • M.trans⟩ : PlaneRigidMotion).apply ((c : ℝ) • x) =
        (c : ℝ) • M.apply x := by
    intro M x
    ext k
    fin_cases k <;> simp [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply] <;> ring
  have hcomm_inv : ∀ (M : PlaneRigidMotion) (x : Plane),
      (⟨M.rot, M.rot_unit, (c : ℝ)⁻¹ • M.trans⟩ : PlaneRigidMotion).apply x =
        (c : ℝ)⁻¹ • M.apply ((c : ℝ) • x) := by
    intro M x
    ext k
    fin_cases k <;> simp [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply] <;>
      field_simp [hcR]
  constructor
  · rintro ⟨M, hdisj, hconn⟩
    let M' : Fin inst.n → PlaneRigidMotion :=
      fun i => ⟨(M i).rot, (M i).rot_unit, (c : ℝ)⁻¹ • (M i).trans⟩
    have himg_eq : ∀ (i : Fin inst.n) (S : Set Plane),
        (M' i).apply '' S = f.symm '' ((M i).apply '' (f '' S)) := by
      intro i S
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(M i).apply ((c : ℝ) • x), ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, rfl⟩, (hcomm_inv (M i) x).symm⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, hcomm_inv (M i) x⟩
    refine ⟨M', fun i j hij => ?_, ?_⟩
    · rw [himg_eq i, himg_eq j]
      have h1 := hdisj i j hij
      simp only [ConnInstance.scale, RatSimplePolygon.interior_scale] at h1
      exact Set.disjoint_image_of_injective f.symm.injective h1
    · have hunion : (⋃ i : Fin inst.n, (M' i).apply '' (inst.pieces i).region) =
          f.symm '' (⋃ i : Fin inst.n, (M i).apply '' ((inst.scale c hc).pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        simp only [ConnInstance.scale, RatSimplePolygon.region_scale]
        exact himg_eq i _
      rw [hunion, ← f.symm.image_interior]
      exact hconn.image _ f.symm.continuous.continuousOn
  · rintro ⟨M, hdisj, hconn⟩
    let M' : Fin inst.n → PlaneRigidMotion :=
      fun i => ⟨(M i).rot, (M i).rot_unit, (c : ℝ) • (M i).trans⟩
    have himg_eq : ∀ (i : Fin inst.n) (S : Set Plane),
        (M' i).apply '' (f '' S) = f '' ((M i).apply '' S) := by
      intro i S
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(M i).apply x, ⟨x, hx, rfl⟩, (hcomm (M i) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, hcomm (M i) x⟩
    refine ⟨M', fun i j hij => ?_, ?_⟩
    · dsimp only [ConnInstance.scale] at i j hij ⊢
      rw [RatSimplePolygon.interior_scale, RatSimplePolygon.interior_scale]
      change Disjoint ((M' i).apply '' (f '' (inst.pieces i).interior))
                      ((M' j).apply '' (f '' (inst.pieces j).interior))
      rw [himg_eq i, himg_eq j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · have hunion : (⋃ i : Fin (inst.scale c hc).n, (M' i).apply '' ((inst.scale c hc).pieces i).region) =
          f '' (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        dsimp only [ConnInstance.scale]
        rw [RatSimplePolygon.region_scale]
        exact himg_eq i _
      rw [hunion, ← f.image_interior]
      exact hconn.image _ f.continuous.continuousOn

end ConnLean
