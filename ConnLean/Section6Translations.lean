import ConnLean.Section6Spec
import ConnLean.TM2Triangulate
import ConnLean.TM2UpperParams
import ConnLean.TM2RowToPLLETR
import ConnLean.Consequences

/-!
# Theorem 21: Translations-Only `CONN` (`TM2ComputableInPolyTime`)

Formalizes Theorem 21 (`cor:translations`) at full `Turing.TM2ComputableInPolyTime` level:
- **Part A**: Strong `NP`-hardness of translations-only `CONN` via `3-Partition`:
  - `threePartitionFramePoly`, `threePartitionRectPoly`, `threePartitionToConn`
  - `threePartitionToConn_accepted_iff`
  - `threePartitionToConn_grid_bound`
  - `threePartition_le_conn_translations_tm`
- **Part B**: Membership in `NP` (`Turing.TM2ComputableInPolyTime`):
  - `theorem_21_translations_in_np_tm : InNP_TM encodeConn CONN.TranslationAccepted`
-/

open Bornology Metric Set Schoenflies

namespace ConnLean

/-! ## Part A.1: Plane ↔ `ℝ × ℝ` Homeomorphism and Polygon Interior Helper -/

/-- Standard homeomorphism `Schoenflies.Plane ≃ₜ ℝ × ℝ`. -/
noncomputable def planeToProdHomeo : Schoenflies.Plane ≃ₜ (ℝ × ℝ) where
  toFun p := (p 0, p 1)
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1, q.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv q := by cases q; rfl
  continuous_toFun :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous)
  continuous_invFun := by
    have h1 : Continuous (fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · simpa using continuous_fst
      · simpa using continuous_snd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h1

@[simp] lemma planeToProdHomeo_apply (p : Schoenflies.Plane) :
    planeToProdHomeo p = (p 0, p 1) := rfl

@[simp] lemma planeToProdHomeo_symm_zero (q : ℝ × ℝ) :
    planeToProdHomeo.symm q 0 = q.1 := rfl

@[simp] lemma planeToProdHomeo_symm_one (q : ℝ × ℝ) :
    planeToProdHomeo.symm q 1 = q.2 := rfl

lemma planeToProdHomeo_ratPointToPlane (q : ℚ × ℚ) :
    planeToProdHomeo (ratPointToPlane q) = ((q.1 : ℝ), (q.2 : ℝ)) := rfl

lemma planeToProdHomeo_planeTranslation (t p : Schoenflies.Plane) :
    planeToProdHomeo ((planeTranslation t).apply p) =
      (p 0 + t 0, p 1 + t 1) := by
  ext <;> simp [planeTranslation, PlaneRigidMotion.apply]

lemma planeToProdHomeo_image_translation (t : Schoenflies.Plane) (S : Set Schoenflies.Plane) :
    planeToProdHomeo '' ((planeTranslation t).apply '' S) =
      translateSet (planeToProdHomeo t) (planeToProdHomeo '' S) := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, translateSet, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    have htr := planeToProdHomeo_planeTranslation t p
    rw [htr, Prod.mk.injEq] at h
    exact ⟨planeToProdHomeo p, ⟨p, hp, rfl⟩, h.1, h.2⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h0, h1⟩
    refine ⟨(planeTranslation t).apply p, ⟨p, hp, rfl⟩, ?_⟩
    rw [planeToProdHomeo_planeTranslation, Prod.mk.injEq]
    exact ⟨h0, h1⟩

/-- General Jordan-interior identification: if `P.carrierᶜ` decomposes into two disjoint
open connected sets `U` (bounded) and `V` (unbounded), then `Schoenflies.inside P.carrier = U`. -/
private lemma inside_eq_of_decomp {m : ℕ} (P : Schoenflies.ClosedPolygon m)
    (U V : Set Schoenflies.Plane)
    (hU_open : IsOpen U) (hV_open : IsOpen V)
    (hU_conn : IsConnected U) (hV_conn : IsConnected V)
    (hU_bdd : IsBounded U) (hV_unbdd : ¬ IsBounded V)
    (hUV : Disjoint U V)
    (hU_car : Disjoint U P.carrier) (hV_car : Disjoint V P.carrier)
    (hcover : P.carrierᶜ ⊆ U ∪ V) :
    Schoenflies.inside P.carrier = U := by
  have hU_sub : U ⊆ P.carrierᶜ := hU_car.subset_compl_right
  have hV_sub : V ⊆ P.carrierᶜ := hV_car.subset_compl_right
  have hcompU : ∀ x ∈ U, connectedComponentIn P.carrierᶜ x = U := by
    intro x hx
    apply Set.Subset.antisymm
    · have hconn := isConnected_connectedComponentIn_iff.mpr (hU_sub hx)
      have hsub : connectedComponentIn P.carrierᶜ x ⊆ U ∪ V :=
        (connectedComponentIn_subset P.carrierᶜ x).trans hcover
      have hdisj_or := hconn.isPreconnected.subset_or_subset hU_open hV_open hUV hsub
      rcases hdisj_or with h | h
      · exact h
      · exfalso
        have hxmem : x ∈ connectedComponentIn P.carrierᶜ x := mem_connectedComponentIn (hU_sub hx)
        exact Set.disjoint_left.mp hUV hx (h hxmem)
    · exact hU_conn.isPreconnected.subset_connectedComponentIn hx hU_sub
  have hcompV : ∀ x ∈ V, connectedComponentIn P.carrierᶜ x = V := by
    intro x hx
    apply Set.Subset.antisymm
    · have hconn := isConnected_connectedComponentIn_iff.mpr (hV_sub hx)
      have hsub : connectedComponentIn P.carrierᶜ x ⊆ U ∪ V :=
        (connectedComponentIn_subset P.carrierᶜ x).trans hcover
      have hdisj_or := hconn.isPreconnected.subset_or_subset hU_open hV_open hUV hsub
      rcases hdisj_or with h | h
      · exfalso
        have hxmem : x ∈ connectedComponentIn P.carrierᶜ x := mem_connectedComponentIn (hV_sub hx)
        exact Set.disjoint_left.mp hUV (h hxmem) hx
      · exact h
    · exact hV_conn.isPreconnected.subset_connectedComponentIn hx hV_sub
  ext x
  rw [Schoenflies.mem_inside_iff]
  constructor
  · rintro ⟨hx_ncar, hbdd⟩
    rcases hcover hx_ncar with hxU | hxV
    · exact hxU
    · rw [hcompV x hxV] at hbdd
      exact absurd hbdd hV_unbdd
  · intro hxU
    refine ⟨hU_sub hxU, ?_⟩
    rw [hcompU x hxU]
    exact hU_bdd

/-- Helper: membership in a 2D segment from an explicit parameter `t ∈ [0, 1]`. -/
private lemma mem_segment_plane_of_param {a b p : Schoenflies.Plane} (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : (1 - t) * a 0 + t * b 0 = p 0)
    (h1 : (1 - t) * a 1 + t * b 1 = p 1) :
    p ∈ segment ℝ a b := by
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

/-- Helper: extract parameter `t ∈ [0, 1]` from `p ∈ segment ℝ a b`. -/
private lemma param_of_mem_segment_plane {a b p : Schoenflies.Plane}
    (hp : p ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p 0 = (1 - t) * a 0 + t * b 0 ∧
      p 1 = (1 - t) * a 1 + t * b 1 := by
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact ⟨t, ht0, ht1, by simp, by simp⟩

private lemma plane_ext_coords {p q : Schoenflies.Plane}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

private lemma isConnected_union_of_mem {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hS : IsConnected S) (hT : IsConnected T) {x : α} (hxS : x ∈ S) (hxT : x ∈ T) :
    IsConnected (S ∪ T) :=
  ⟨⟨x, Or.inl hxS⟩, hS.isPreconnected.union x hxS hxT hT.isPreconnected⟩

private lemma plane_smul_add_zero (a b : ℝ) (x y : Schoenflies.Plane) :
    (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl

private lemma plane_smul_add_one (a b : ℝ) (x y : Schoenflies.Plane) :
    (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl

private lemma convex_combo_gt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : c < u) (hv : c < v) : c < a * u + b * v := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha_pos
    have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private lemma convex_combo_lt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < c) (hv : v < c) : a * u + b * v < c := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha_pos
    have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

/-! ## Part A.2: Rectangle Piece `threePartitionRectPoly` -/

/-- Vertex coordinates of `P_i = [0, 4 a_i] × [0, 4]` indexed by `ZMod 4`. -/
def threePartitionRectVertsZMod (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) :
    ZMod 4 → ℚ × ℚ
  | 0 => (0, 0)
  | 1 => (4 * (inst.a i : ℚ), 0)
  | 2 => (4 * (inst.a i : ℚ), 4)
  | 3 => (0, 4)

/-- Linear edge predicate for the 4 edges of `[0, w] × [0, 4]`. -/
private def rectEdgePred (w : ℝ) (k : ZMod 4) (x y : ℝ) : Prop :=
  match k with
  | 0 => y = 0 ∧ 0 ≤ x ∧ x ≤ w
  | 1 => x = w ∧ 0 ≤ y ∧ y ≤ 4
  | 2 => y = 4 ∧ 0 ≤ x ∧ x ≤ w
  | 3 => x = 0 ∧ 0 ≤ y ∧ y ≤ 4

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  decide +revert

/-- The rectangle piece `P_i = [0, 4 a_i] × [0, 4]` as a `RatSimplePolygon`. -/
def threePartitionRectPoly (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) :
    RatSimplePolygon where
  m := 1
  verts := threePartitionRectVertsZMod inst i
  isSimple := by
    set w : ℝ := 4 * (inst.a i : ℝ)
    have hw : 4 ≤ w := by
      have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
      dsimp only [w]; linarith
    let v : ZMod 4 → Schoenflies.Plane := fun k =>
      ratPointToPlane (threePartitionRectVertsZMod inst i k)
    have hv0 : v 0 0 = 0 ∧ v 0 1 = 0 := by simp [v, threePartitionRectVertsZMod]
    have hv1 : v 1 0 = w ∧ v 1 1 = 0 := by simp [v, threePartitionRectVertsZMod, w]
    have hv2 : v 2 0 = w ∧ v 2 1 = 4 := by simp [v, threePartitionRectVertsZMod, w]
    have hv3 : v 3 0 = 0 ∧ v 3 1 = 4 := by simp [v, threePartitionRectVertsZMod]
    have hedge_pred : ∀ (k : ZMod 4) (p : Schoenflies.Plane),
        p ∈ segment ℝ (v k) (v (k + 1)) → rectEdgePred w k (p 0) (p 1) := by
      intro k p hp
      rcases param_of_mem_segment_plane hp with ⟨t, ht0, ht1, h0, h1⟩
      rcases zmod4_cases k with rfl | rfl | rfl | rfl
      · simp only [show (0 : ZMod 4) + 1 = 1 from rfl, hv0.1, hv0.2, hv1.1, hv1.2] at h0 h1
        exact ⟨by linarith, by nlinarith, by nlinarith⟩
      · simp only [show (1 : ZMod 4) + 1 = 2 from rfl, hv1.1, hv1.2, hv2.1, hv2.2] at h0 h1
        exact ⟨by linarith, by nlinarith, by nlinarith⟩
      · simp only [show (2 : ZMod 4) + 1 = 3 from rfl, hv2.1, hv2.2, hv3.1, hv3.2] at h0 h1
        exact ⟨by linarith, by nlinarith, by nlinarith⟩
      · simp only [show (3 : ZMod 4) + 1 = 0 from rfl, hv3.1, hv3.2, hv0.1, hv0.2] at h0 h1
        exact ⟨by linarith, by nlinarith, by nlinarith⟩
    refine ⟨{
      vertex := v
      vertex_inj := by
        intro j k hjk
        have h0 : v j 0 = v k 0 := congrArg (fun p : Schoenflies.Plane => p 0) hjk
        have h1 : v j 1 = v k 1 := congrArg (fun p : Schoenflies.Plane => p 1) hjk
        rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
          try rfl
        all_goals linarith [hv0.1, hv0.2, hv1.1, hv1.2, hv2.1, hv2.2, hv3.1, hv3.2]
      edges_meet := by
        intro j k hjk p ⟨hpj, hpk⟩
        have hj := hedge_pred j p hpj
        have hk := hedge_pred k p hpk
        rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
          rcases zmod4_cases k with rfl | rfl | rfl | rfl
        all_goals try exact absurd rfl hjk
        all_goals simp only [rectEdgePred] at hj hk
        all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          show (0 : ZMod 4) + 1 = 1 from rfl,
          show (1 : ZMod 4) + 1 = 2 from rfl,
          show (2 : ZMod 4) + 1 = 3 from rfl,
          show (3 : ZMod 4) + 1 = 0 from rfl]
        all_goals first
          | (left; exact plane_ext_coords (by linarith [hv0.1, hv1.1, hv2.1, hv3.1])
              (by linarith [hv0.2, hv1.2, hv2.2, hv3.2]))
          | (right; exact plane_ext_coords (by linarith [hv0.1, hv1.1, hv2.1, hv3.1])
              (by linarith [hv0.2, hv1.2, hv2.2, hv3.2]))
      corner := by
        intro k
        rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [Schoenflies.Plane.det,
            show (0 : ZMod 4) - 1 = 3 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
            show (1 : ZMod 4) - 1 = 0 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
            show (2 : ZMod 4) - 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
            show (3 : ZMod 4) - 1 = 2 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl,
            PiLp.sub_apply]
        · rw [hv0.1, hv0.2, hv1.1, hv1.2, hv3.1, hv3.2]; nlinarith
        · rw [hv0.1, hv0.2, hv1.1, hv1.2, hv2.1, hv2.2]; nlinarith
        · rw [hv1.1, hv1.2, hv2.1, hv2.2, hv3.1, hv3.2]; nlinarith
        · rw [hv0.1, hv0.2, hv2.1, hv2.2, hv3.1, hv3.2]; nlinarith
    }, fun _ => rfl⟩

/-- The open Jordan interior of `threePartitionRectPoly inst i` corresponds to `(0, 4 a_i) × (0, 4)`. -/
lemma threePartitionRectPoly_interior (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) :
    planeToProdHomeo '' (threePartitionRectPoly inst i).interior =
      openRectBox 0 (4 * (inst.a i : ℝ)) 0 4 := by
  set P : Schoenflies.ClosedPolygon 1 := (threePartitionRectPoly inst i).poly
  set w : ℝ := 4 * (inst.a i : ℝ)
  have hw : 4 ≤ w := by
    have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
    dsimp only [w]; linarith
  have hv_eq : ∀ k : ZMod 4, P.vertex k = ratPointToPlane (threePartitionRectVertsZMod inst i k) :=
    (threePartitionRectPoly inst i).verts_eq
  have hv0 : P.vertex 0 0 = 0 ∧ P.vertex 0 1 = 0 := by
    rw [hv_eq 0]; exact ⟨by simp [threePartitionRectVertsZMod], by simp [threePartitionRectVertsZMod]⟩
  have hv1 : P.vertex 1 0 = w ∧ P.vertex 1 1 = 0 := by
    rw [hv_eq 1]; exact ⟨by simp [threePartitionRectVertsZMod, w], by simp [threePartitionRectVertsZMod]⟩
  have hv2 : P.vertex 2 0 = w ∧ P.vertex 2 1 = 4 := by
    rw [hv_eq 2]; exact ⟨by simp [threePartitionRectVertsZMod, w], by simp [threePartitionRectVertsZMod]⟩
  have hv3 : P.vertex 3 0 = 0 ∧ P.vertex 3 1 = 4 := by
    rw [hv_eq 3]; exact ⟨by simp [threePartitionRectVertsZMod], by simp [threePartitionRectVertsZMod]⟩
  let U : Set Schoenflies.Plane := {p | 0 < p 0 ∧ p 0 < w ∧ 0 < p 1 ∧ p 1 < 4}
  let V : Set Schoenflies.Plane := {p | p 0 < 0 ∨ w < p 0 ∨ p 1 < 0 ∨ 4 < p 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
     (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hV_open : IsOpen V :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).union
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).union
    ((isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).union
     (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)))
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_setOf_eq] at hx hy ⊢
    rw [plane_smul_add_zero, plane_smul_add_one]
    exact ⟨convex_combo_gt ha hb hab hx.1 hy.1,
           convex_combo_lt ha hb hab hx.2.1 hy.2.1,
           convex_combo_gt ha hb hab hx.2.2.1 hy.2.2.1,
           convex_combo_lt ha hb hab hx.2.2.2 hy.2.2.2⟩
  have hU_conn : IsConnected U :=
    ⟨⟨planeToProdHomeo.symm (1, 1), (by
      simp only [U, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
      exact ⟨by norm_num, by linarith, by norm_num, by norm_num⟩)⟩,
     hU_conv.isPreconnected⟩
  have hV_conn : IsConnected V := by
    let H1 : Set Schoenflies.Plane := {p | p 0 < 0}
    let H2 : Set Schoenflies.Plane := {p | w < p 0}
    let H3 : Set Schoenflies.Plane := {p | p 1 < 0}
    let H4 : Set Schoenflies.Plane := {p | 4 < p 1}
    have h1c : Convex ℝ H1 := fun x hx y hy a b ha hb hab => by
      simp only [H1, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero]; exact convex_combo_lt ha hb hab hx hy
    have h2c : Convex ℝ H2 := fun x hx y hy a b ha hb hab => by
      simp only [H2, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero]; exact convex_combo_gt ha hb hab hx hy
    have h3c : Convex ℝ H3 := fun x hx y hy a b ha hb hab => by
      simp only [H3, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_one]; exact convex_combo_lt ha hb hab hx hy
    have h4c : Convex ℝ H4 := fun x hx y hy a b ha hb hab => by
      simp only [H4, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_one]; exact convex_combo_gt ha hb hab hx hy
    have h1 : IsConnected H1 := ⟨⟨planeToProdHomeo.symm (-1, 0), by simp [H1]⟩, h1c.isPreconnected⟩
    have h2 : IsConnected H2 := ⟨⟨planeToProdHomeo.symm (w + 1, 0), by simp [H2]⟩, h2c.isPreconnected⟩
    have h3 : IsConnected H3 := ⟨⟨planeToProdHomeo.symm (0, -1), by simp [H3]⟩, h3c.isPreconnected⟩
    have h4 : IsConnected H4 :=
      ⟨⟨planeToProdHomeo.symm (0, 5), (by simp only [H4, Set.mem_setOf_eq, planeToProdHomeo_symm_one]; norm_num)⟩,
       h4c.isPreconnected⟩
    have h13 := isConnected_union_of_mem h1 h3 (x := planeToProdHomeo.symm (-1, -1))
      (by simp [H1]) (by simp [H3])
    have h132 := isConnected_union_of_mem h13 h2 (x := planeToProdHomeo.symm (w + 1, -1))
      (Or.inr (by simp [H3])) (by simp [H2])
    have h1324 := isConnected_union_of_mem h132 h4 (x := planeToProdHomeo.symm (-1, 5))
      (Or.inl (Or.inl (by simp [H1])))
      (by simp only [H4, Set.mem_setOf_eq, planeToProdHomeo_symm_one]; norm_num)
    have hVeq : V = ((H1 ∪ H3) ∪ H2) ∪ H4 := by
      ext p; simp only [V, H1, H2, H3, H4, Set.mem_union, Set.mem_setOf_eq]; tauto
    rwa [hVeq]
  have hU_bdd : IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨w + 4, fun p hp => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hle : ‖p‖ ^ 2 ≤ (w + 4) ^ 2 := by
      rw [hnorm]; simp only [U, Set.mem_setOf_eq] at hp; nlinarith
    nlinarith [norm_nonneg p]
  have hV_unbdd : ¬ IsBounded V := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    rintro ⟨R, hR⟩
    let p := planeToProdHomeo.symm (-(|R| + 1), 0)
    have hpV : p ∈ V := Or.inl (by simp [p]; linarith [abs_nonneg R])
    have hpR := hR hpV
    simp only [Metric.mem_closedBall, dist_zero_right] at hpR
    have h0 : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
    have hp0 : |p 0| = |R| + 1 := by
      simp only [p, planeToProdHomeo_symm_zero, abs_neg]
      exact abs_of_pos (by linarith [abs_nonneg R])
    linarith [le_abs_self R]
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro p hpU hpV
    simp only [U, V, Set.mem_setOf_eq] at hpU hpV
    rcases hpV with h | h | h | h <;> linarith
  have hcar_sub : ∀ p ∈ P.carrier, (0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ 4) ∧
      (p 0 = 0 ∨ p 0 = w ∨ p 1 = 0 ∨ p 1 = 4) := by
    intro p hp
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hp
    rcases hp with ⟨k, hk⟩
    rcases param_of_mem_segment_plane hk with ⟨t, ht0, ht1, h0, h1⟩
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · simp only [show (0 : ZMod 4) + 1 = 1 from rfl, hv0.1, hv0.2, hv1.1, hv1.2] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl (by linarith)))⟩
    · simp only [show (1 : ZMod 4) + 1 = 2 from rfl, hv1.1, hv1.2, hv2.1, hv2.2] at h0 h1
      exact ⟨⟨by linarith, by linarith, by nlinarith, by nlinarith⟩, Or.inr (Or.inl (by linarith))⟩
    · simp only [show (2 : ZMod 4) + 1 = 3 from rfl, hv2.1, hv2.2, hv3.1, hv3.2] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr (by linarith)))⟩
    · simp only [show (3 : ZMod 4) + 1 = 0 from rfl, hv3.1, hv3.2, hv0.1, hv0.2] at h0 h1
      exact ⟨⟨by linarith, by linarith, by nlinarith, by nlinarith⟩, Or.inl (by linarith)⟩
  have hU_car : Disjoint U P.carrier := by
    rw [Set.disjoint_left]; intro p hpU hpC
    have hc := (hcar_sub p hpC).2
    simp only [U, Set.mem_setOf_eq] at hpU
    rcases hc with h | h | h | h <;> linarith
  have hV_car : Disjoint V P.carrier := by
    rw [Set.disjoint_left]; intro p hpV hpC
    have hc := (hcar_sub p hpC).1
    simp only [V, Set.mem_setOf_eq] at hpV
    rcases hpV with h | h | h | h <;> linarith
  have hcover : P.carrierᶜ ⊆ U ∪ V := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, not_or, U, V, Set.mem_setOf_eq, not_and, not_lt] at hnot
    have hbox : 0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 := by
      have := hnot.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hbdry : p 0 = 0 ∨ p 0 = w ∨ p 1 = 0 ∨ p 1 = 4 := by
      by_contra hne
      push Not at hne
      have h0pos : 0 < p 0 := lt_of_le_of_ne hbox.1 (Ne.symm hne.1)
      have h0lt : p 0 < w := lt_of_le_of_ne hbox.2.1 hne.2.1
      have h1pos : 0 < p 1 := lt_of_le_of_ne hbox.2.2.1 (Ne.symm hne.2.2.1)
      have h1lt : p 1 < 4 := lt_of_le_of_ne hbox.2.2.2 hne.2.2.2
      linarith [hnot.1 h0pos h0lt h1pos]
    apply hp
    rw [ClosedPolygon.carrier, Set.mem_iUnion]
    rcases hbdry with hx0 | hxw | hy0 | hy4
    · refine ⟨3, mem_segment_plane_of_param (1 - p 1 / 4) (by linarith) (by linarith) ?_ ?_⟩
      · rw [show (3 : ZMod 4) + 1 = 0 from rfl, hv3.1, hv0.1]; linarith
      · rw [show (3 : ZMod 4) + 1 = 0 from rfl, hv3.2, hv0.2]; linarith
    · refine ⟨1, mem_segment_plane_of_param (p 1 / 4) (by linarith) (by linarith) ?_ ?_⟩
      · rw [show (1 : ZMod 4) + 1 = 2 from rfl, hv1.1, hv2.1]; linarith
      · rw [show (1 : ZMod 4) + 1 = 2 from rfl, hv1.2, hv2.2]; linarith
    · refine ⟨0, mem_segment_plane_of_param (p 0 / w) (div_nonneg hbox.1 (by linarith))
        ((div_le_one (by linarith)).mpr hbox.2.1) ?_ ?_⟩
      · rw [show (0 : ZMod 4) + 1 = 1 from rfl, hv0.1, hv1.1]
        have hwne : w ≠ 0 := by linarith
        field_simp; ring
      · rw [show (0 : ZMod 4) + 1 = 1 from rfl, hv0.2, hv1.2]; linarith
    · refine ⟨2, mem_segment_plane_of_param (1 - p 0 / w)
        (by have := (div_le_one (by linarith : 0 < w)).mpr hbox.2.1; linarith)
        (by have := div_nonneg hbox.1 (by linarith : 0 ≤ w); linarith) ?_ ?_⟩
      · rw [show (2 : ZMod 4) + 1 = 3 from rfl, hv2.1, hv3.1]
        have hwne : w ≠ 0 := by linarith
        field_simp; ring
      · rw [show (2 : ZMod 4) + 1 = 3 from rfl, hv2.2, hv3.2]; linarith
  have hins : (threePartitionRectPoly inst i).interior = U :=
    inside_eq_of_decomp P U V hU_open hV_open hU_conn hV_conn hU_bdd hV_unbdd
      hUV hU_car hV_car hcover
  rw [hins]
  ext ⟨x, y⟩
  simp only [Set.mem_image, U, openRectBox, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    rw [planeToProdHomeo_apply, Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    exact hp
  · intro h
    exact ⟨planeToProdHomeo.symm (x, y), h, rfl⟩

/-- The closed polygonal region of `threePartitionRectPoly inst i` corresponds to `threePartitionRect inst i`. -/
lemma threePartitionRectPoly_region (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) :
    planeToProdHomeo '' (threePartitionRectPoly inst i).region =
      threePartitionRect inst i := by
  change planeToProdHomeo '' closure (threePartitionRectPoly inst i).interior = _
  rw [planeToProdHomeo.image_closure, threePartitionRectPoly_interior]
  unfold threePartitionRect rectBox openRectBox
  have h1 : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 4 * (inst.a i : ℝ) ∧ 0 < p.2 ∧ p.2 < 4} =
      Set.Ioo 0 (4 * (inst.a i : ℝ)) ×ˢ Set.Ioo 0 4 := by
    ext ⟨x, y⟩; simp [Set.mem_prod, Set.mem_Ioo]; tauto
  have h2 : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 4 * (inst.a i : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ 4} =
      Set.Icc 0 (4 * (inst.a i : ℝ)) ×ˢ Set.Icc 0 4 := by
    ext ⟨x, y⟩; simp [Set.mem_Icc]; tauto
  rw [h1, h2, closure_prod_eq, closure_Ioo, closure_Ioo]
  · norm_num
  · have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
    linarith

/-! ## Part A.3: 12-Vertex Frame Piece `threePartitionFramePoly` -/

/-- Exact 12 integer vertices of the 3-Partition frame polygon `P₀`, indexed by `ZMod 12`. -/
def threePartitionFrameVertsZMod (inst : ThreePartitionInstance) : ZMod 12 → ℚ × ℚ
  | 0  => (0, -(8 * (inst.B : ℚ) + 8 * (inst.k : ℚ) + 16))
  | 1  => (8 * (inst.B : ℚ) + 8 * (inst.k : ℚ) + 16, 0)
  | 2  => (4 * (inst.B : ℚ) + 2 * (inst.k : ℚ) + 10, 4 * (inst.B : ℚ) + 6 * (inst.k : ℚ) + 6)
  | 3  => (4, 4 * (inst.k : ℚ))
  | 4  => (4 * (inst.B : ℚ), 4 * (inst.k : ℚ))
  | 5  => (4 * (inst.B : ℚ), 0)
  | 6  => (0, 0)
  | 7  => (0, 4 * (inst.k : ℚ))
  | 8  => (2, 4 * (inst.k : ℚ))
  | 9  => (4 * (inst.B : ℚ) + 2 * (inst.k : ℚ) + 9, 4 * (inst.B : ℚ) + 6 * (inst.k : ℚ) + 7)
  | 10 => (0, 8 * (inst.B : ℚ) + 8 * (inst.k : ℚ) + 16)
  | 11 => (-(8 * (inst.B : ℚ) + 8 * (inst.k : ℚ) + 16), 0)

/-- Linear edge predicate for the 12 edges of the frame polygon (in terms of `B, k`). -/
private def frameEdgePred (B k : ℝ) (e : ZMod 12) (x y : ℝ) : Prop :=
  match e with
  | 0  => x - y = 8 * B + 8 * k + 16 ∧ 0 ≤ x ∧ y ≤ 0
  | 1  => x + y = 8 * B + 8 * k + 16 ∧ 4 * B + 2 * k + 10 ≤ x ∧ 0 ≤ y
  | 2  => x - y = 4 - 4 * k ∧ 4 ≤ x ∧ x ≤ 4 * B + 2 * k + 10
  | 3  => y = 4 * k ∧ 4 ≤ x ∧ x ≤ 4 * B
  | 4  => x = 4 * B ∧ 0 ≤ y ∧ y ≤ 4 * k
  | 5  => y = 0 ∧ 0 ≤ x ∧ x ≤ 4 * B
  | 6  => x = 0 ∧ 0 ≤ y ∧ y ≤ 4 * k
  | 7  => y = 4 * k ∧ 0 ≤ x ∧ x ≤ 2
  | 8  => x - y = 2 - 4 * k ∧ 2 ≤ x ∧ x ≤ 4 * B + 2 * k + 9
  | 9  => x + y = 8 * B + 8 * k + 16 ∧ 0 ≤ x ∧ x ≤ 4 * B + 2 * k + 9
  | 10 => y - x = 8 * B + 8 * k + 16 ∧ x ≤ 0 ∧ 0 ≤ y
  | 11 => x + y = -(8 * B + 8 * k + 16) ∧ x ≤ 0 ∧ y ≤ 0

private lemma zmod12_cases (e : ZMod 12) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨
    e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 := by
  decide +revert

/-- Real coordinates of the 12 frame vertices as a pair `(x, y)`. -/
private def frameVertXY (B k : ℝ) : ZMod 12 → ℝ × ℝ
  | 0  => (0, -(8 * B + 8 * k + 16))
  | 1  => (8 * B + 8 * k + 16, 0)
  | 2  => (4 * B + 2 * k + 10, 4 * B + 6 * k + 6)
  | 3  => (4, 4 * k)
  | 4  => (4 * B, 4 * k)
  | 5  => (4 * B, 0)
  | 6  => (0, 0)
  | 7  => (0, 4 * k)
  | 8  => (2, 4 * k)
  | 9  => (4 * B + 2 * k + 9, 4 * B + 6 * k + 7)
  | 10 => (0, 8 * B + 8 * k + 16)
  | 11 => (-(8 * B + 8 * k + 16), 0)

private lemma ratPointToPlane_frameVerts (inst : ThreePartitionInstance) (e : ZMod 12) :
    (ratPointToPlane (threePartitionFrameVertsZMod inst e) 0,
     ratPointToPlane (threePartitionFrameVertsZMod inst e) 1) =
    frameVertXY (inst.B : ℝ) (inst.k : ℝ) e := by
  rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Prod.ext (by simp [threePartitionFrameVertsZMod, frameVertXY])
      (by simp [threePartitionFrameVertsZMod, frameVertXY])

private lemma ratPointToPlane_frameVerts_zero (inst : ThreePartitionInstance) (e : ZMod 12) :
    ratPointToPlane (threePartitionFrameVertsZMod inst e) 0 =
    (frameVertXY (inst.B : ℝ) (inst.k : ℝ) e).1 :=
  congr_arg Prod.fst (ratPointToPlane_frameVerts inst e)

private lemma ratPointToPlane_frameVerts_one (inst : ThreePartitionInstance) (e : ZMod 12) :
    ratPointToPlane (threePartitionFrameVertsZMod inst e) 1 =
    (frameVertXY (inst.B : ℝ) (inst.k : ℝ) e).2 :=
  congr_arg Prod.snd (ratPointToPlane_frameVerts inst e)

private lemma frameVertXY_inj (B k : ℝ) (hB : 3 ≤ B) (hk : 1 ≤ k) :
    Function.Injective (frameVertXY B k) := by
  intro i j hij
  rcases zmod12_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals simp only [frameVertXY, Prod.mk.injEq] at hij
  all_goals linarith

private lemma frameEdgePred_inter (B k : ℝ) (hB : 3 ≤ B) (hk : 1 ≤ k)
    (i j : ZMod 12) (hij : i ≠ j) (x y : ℝ)
    (hi : frameEdgePred B k i x y) (hj : frameEdgePred B k j x y) :
    (x, y) = frameVertXY B k i ∨ (x, y) = frameVertXY B k (i + 1) := by
  rcases zmod12_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (0 : ZMod 12) + 1 = 1 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (1 : ZMod 12) + 1 = 2 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (2 : ZMod 12) + 1 = 3 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (3 : ZMod 12) + 1 = 4 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (4 : ZMod 12) + 1 = 5 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (5 : ZMod 12) + 1 = 6 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (6 : ZMod 12) + 1 = 7 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (7 : ZMod 12) + 1 = 8 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (8 : ZMod 12) + 1 = 9 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (9 : ZMod 12) + 1 = 10 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (10 : ZMod 12) + 1 = 11 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)
  · rcases zmod12_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [frameEdgePred] at hi hj
    all_goals first | linarith | (left; simp only [frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩) | (right; simp only [show (11 : ZMod 12) + 1 = 0 from rfl, frameVertXY, Prod.mk.injEq]; exact ⟨by linarith, by linarith⟩)

private lemma frameEdge_imp_pred (inst : ThreePartitionInstance) (e : ZMod 12) (p : Schoenflies.Plane)
    (hp : p ∈ segment ℝ (ratPointToPlane (threePartitionFrameVertsZMod inst e))
      (ratPointToPlane (threePartitionFrameVertsZMod inst (e + 1)))) :
    frameEdgePred (inst.B : ℝ) (inst.k : ℝ) e (p 0) (p 1) := by
  have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
  have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
  rcases param_of_mem_segment_plane hp with ⟨t, ht0, ht1, h0, h1⟩
  rw [ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero] at h0
  rw [ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one] at h1
  rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (0 : ZMod 12) + 1 = 1 from rfl, show (1 : ZMod 12) + 1 = 2 from rfl,
      show (2 : ZMod 12) + 1 = 3 from rfl, show (3 : ZMod 12) + 1 = 4 from rfl,
      show (4 : ZMod 12) + 1 = 5 from rfl, show (5 : ZMod 12) + 1 = 6 from rfl,
      show (6 : ZMod 12) + 1 = 7 from rfl, show (7 : ZMod 12) + 1 = 8 from rfl,
      show (8 : ZMod 12) + 1 = 9 from rfl, show (9 : ZMod 12) + 1 = 10 from rfl,
      show (10 : ZMod 12) + 1 = 11 from rfl, show (11 : ZMod 12) + 1 = 0 from rfl,
      frameVertXY, frameEdgePred] at h0 h1 ⊢;
     exact ⟨by linarith, by nlinarith, by nlinarith⟩)

/-- Helper for linear edge-intersection check of the 12-gon. -/
private lemma frameEdge_meet_aux (inst : ThreePartitionInstance) (i j : ZMod 12) (hij : i ≠ j)
    (p : Schoenflies.Plane)
    (hi : frameEdgePred (inst.B : ℝ) (inst.k : ℝ) i (p 0) (p 1))
    (hj : frameEdgePred (inst.B : ℝ) (inst.k : ℝ) j (p 0) (p 1)) :
    p ∈ ({ratPointToPlane (threePartitionFrameVertsZMod inst i),
          ratPointToPlane (threePartitionFrameVertsZMod inst (i + 1))} : Set Schoenflies.Plane) := by
  have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
  have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
  rcases frameEdgePred_inter (inst.B : ℝ) (inst.k : ℝ) hB hk i j hij (p 0) (p 1) hi hj with h | h
  · left
    rw [← ratPointToPlane_frameVerts inst i, Prod.mk.injEq] at h
    exact plane_ext_coords h.1 h.2
  · right
    rw [← ratPointToPlane_frameVerts inst (i + 1), Prod.mk.injEq] at h
    exact plane_ext_coords h.1 h.2

/-- The 12-vertex frame polygon `P₀` of the 3-Partition reduction as a `RatSimplePolygon`. -/
def threePartitionFramePoly (inst : ThreePartitionInstance) : RatSimplePolygon where
  m := 9
  verts := threePartitionFrameVertsZMod inst
  isSimple := by
    have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
    have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
    refine ⟨{
      vertex := fun e => ratPointToPlane (threePartitionFrameVertsZMod inst e)
      vertex_inj := by
        intro i j hij
        apply frameVertXY_inj (inst.B : ℝ) (inst.k : ℝ) hB hk
        rw [← ratPointToPlane_frameVerts inst i, ← ratPointToPlane_frameVerts inst j]
        exact congrArg (fun p : Schoenflies.Plane => (p 0, p 1)) hij
      edges_meet := fun i j hij p ⟨hpi, hpj⟩ =>
        frameEdge_meet_aux inst i j hij p (frameEdge_imp_pred inst i p hpi)
          (frameEdge_imp_pred inst j p hpj)
      corner := by
        intro e
        simp only [Schoenflies.Plane.det, PiLp.sub_apply,
          ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_one]
        rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [show (0 : ZMod 12) - 1 = 11 from rfl, show (0 : ZMod 12) + 1 = 1 from rfl,
            show (1 : ZMod 12) - 1 = 0 from rfl, show (1 : ZMod 12) + 1 = 2 from rfl,
            show (2 : ZMod 12) - 1 = 1 from rfl, show (2 : ZMod 12) + 1 = 3 from rfl,
            show (3 : ZMod 12) - 1 = 2 from rfl, show (3 : ZMod 12) + 1 = 4 from rfl,
            show (4 : ZMod 12) - 1 = 3 from rfl, show (4 : ZMod 12) + 1 = 5 from rfl,
            show (5 : ZMod 12) - 1 = 4 from rfl, show (5 : ZMod 12) + 1 = 6 from rfl,
            show (6 : ZMod 12) - 1 = 5 from rfl, show (6 : ZMod 12) + 1 = 7 from rfl,
            show (7 : ZMod 12) - 1 = 6 from rfl, show (7 : ZMod 12) + 1 = 8 from rfl,
            show (8 : ZMod 12) - 1 = 7 from rfl, show (8 : ZMod 12) + 1 = 9 from rfl,
            show (9 : ZMod 12) - 1 = 8 from rfl, show (9 : ZMod 12) + 1 = 10 from rfl,
            show (10 : ZMod 12) - 1 = 9 from rfl, show (10 : ZMod 12) + 1 = 11 from rfl,
            show (11 : ZMod 12) - 1 = 10 from rfl, show (11 : ZMod 12) + 1 = 0 from rfl,
            frameVertXY]; nlinarith)
    }, fun _ => rfl⟩

/-- Converse of `frameEdge_imp_pred`: any point satisfying `frameEdgePred` lies on that edge. -/
private lemma mem_frame_edge_of_pred (inst : ThreePartitionInstance) (e : ZMod 12)
    (p : Schoenflies.Plane) (hpred : frameEdgePred (inst.B : ℝ) (inst.k : ℝ) e (p 0) (p 1)) :
    p ∈ (threePartitionFramePoly inst).poly.edge e := by
  have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
  have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
  set P : Schoenflies.ClosedPolygon 9 := (threePartitionFramePoly inst).poly
  have hv_eq : ∀ idx : ZMod 12, P.vertex idx =
      ratPointToPlane (threePartitionFrameVertsZMod inst idx) :=
    (threePartitionFramePoly inst).verts_eq
  change p ∈ segment ℝ (P.vertex e) (P.vertex (e + 1))
  erw [hv_eq e, hv_eq (e + 1)]
  rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [frameEdgePred] at hpred
  · set D : ℝ := 8 * (inst.B : ℝ) + 8 * (inst.k : ℝ) + 16
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (p 0 / D) (div_nonneg hpred.2.1 hD.le)
      ((div_le_one hD).mpr (by linarith)) ?_ ?_
    · rw [show (0 : ZMod 12) + 1 = 1 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; ring
    · rw [show (0 : ZMod 12) + 1 = 1 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
  · set D : ℝ := 4 * (inst.B : ℝ) + 6 * (inst.k : ℝ) + 6
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (p 1 / D) (div_nonneg hpred.2.2 hD.le)
      ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (1 : ZMod 12) + 1 = 2 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
    · rw [show (1 : ZMod 12) + 1 = 2 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; ring
  · set D : ℝ := 4 * (inst.B : ℝ) + 2 * (inst.k : ℝ) + 6
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param ((4 * (inst.B : ℝ) + 2 * (inst.k : ℝ) + 10 - p 0) / D)
      (div_nonneg (by linarith) hD.le) ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (2 : ZMod 12) + 1 = 3 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
    · rw [show (2 : ZMod 12) + 1 = 3 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
  · set D : ℝ := 4 * (inst.B : ℝ) - 4
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param ((p 0 - 4) / D)
      (div_nonneg (by linarith) hD.le) ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (3 : ZMod 12) + 1 = 4 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
    · rw [show (3 : ZMod 12) + 1 = 4 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; nlinarith
  · set D : ℝ := 4 * (inst.k : ℝ)
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (1 - p 1 / D)
      (by have := (div_le_one hD).mpr hpred.2.2; linarith)
      (by have := div_nonneg hpred.2.1 hD.le; linarith) ?_ ?_
    · rw [show (4 : ZMod 12) + 1 = 5 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; nlinarith
    · rw [show (4 : ZMod 12) + 1 = 5 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring
  · set D : ℝ := 4 * (inst.B : ℝ)
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (1 - p 0 / D)
      (by have := (div_le_one hD).mpr hpred.2.2; linarith)
      (by have := div_nonneg hpred.2.1 hD.le; linarith) ?_ ?_
    · rw [show (5 : ZMod 12) + 1 = 6 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring
    · rw [show (5 : ZMod 12) + 1 = 6 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; nlinarith
  · set D : ℝ := 4 * (inst.k : ℝ)
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (p 1 / D) (div_nonneg hpred.2.1 hD.le)
      ((div_le_one hD).mpr hpred.2.2) ?_ ?_
    · rw [show (6 : ZMod 12) + 1 = 7 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; nlinarith
    · rw [show (6 : ZMod 12) + 1 = 7 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring
  · refine mem_segment_plane_of_param (p 0 / 2) (by linarith) (by linarith) ?_ ?_
    · rw [show (7 : ZMod 12) + 1 = 8 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; linarith
    · rw [show (7 : ZMod 12) + 1 = 8 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; linarith
  · set D : ℝ := 4 * (inst.B : ℝ) + 2 * (inst.k : ℝ) + 7
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param ((p 0 - 2) / D)
      (div_nonneg (by linarith) hD.le) ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (8 : ZMod 12) + 1 = 9 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
    · rw [show (8 : ZMod 12) + 1 = 9 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
  · set D : ℝ := 4 * (inst.B : ℝ) + 2 * (inst.k : ℝ) + 9
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (1 - p 0 / D)
      (by have := (div_le_one hD).mpr hpred.2.2; linarith)
      (by have := div_nonneg hpred.2.1 hD.le; linarith) ?_ ?_
    · rw [show (9 : ZMod 12) + 1 = 10 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring
    · rw [show (9 : ZMod 12) + 1 = 10 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
  · set D : ℝ := 8 * (inst.B : ℝ) + 8 * (inst.k : ℝ) + 16
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (-p 0 / D)
      (div_nonneg (by linarith) hD.le) ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (10 : ZMod 12) + 1 = 11 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring
    · rw [show (10 : ZMod 12) + 1 = 11 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
  · set D : ℝ := 8 * (inst.B : ℝ) + 8 * (inst.k : ℝ) + 16
    have hD : 0 < D := by dsimp [D]; linarith
    refine mem_segment_plane_of_param (-p 1 / D)
      (div_nonneg (by linarith) hD.le) ((div_le_one hD).mpr (by dsimp [D]; linarith)) ?_ ?_
    · rw [show (11 : ZMod 12) + 1 = 0 from rfl, ratPointToPlane_frameVerts_zero, ratPointToPlane_frameVerts_zero]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; nlinarith
    · rw [show (11 : ZMod 12) + 1 = 0 from rfl, ratPointToPlane_frameVerts_one, ratPointToPlane_frameVerts_one]; simp only [frameVertXY]; field_simp [ne_of_gt hD]; dsimp [D]; ring

set_option maxHeartbeats 800000 in
/-- The open Jordan interior of `threePartitionFramePoly inst` corresponds to
`threePartitionOpenDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst)`. -/
lemma threePartitionFramePoly_interior (inst : ThreePartitionInstance) :
    planeToProdHomeo '' (threePartitionFramePoly inst).interior =
      threePartitionOpenDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst) := by
  set P := (threePartitionFramePoly inst).poly
  set B : ℝ := (inst.B : ℝ)
  set k : ℝ := (inst.k : ℝ)
  have hB : (3 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast inst.hB
  have hk : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast inst.hk
  have hW : threePartitionW inst = 4 * B := rfl
  have hH : threePartitionH inst = 4 * k := rfl
  have h2L : 2 * threePartitionL inst = 8 * B + 8 * k + 16 := by
    unfold threePartitionL threePartitionW threePartitionH; ring
  let U : Set Schoenflies.Plane :=
    planeToProdHomeo ⁻¹' (threePartitionOpenDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst))
  let V_out : Set Schoenflies.Plane := {p | 8 * B + 8 * k + 16 < |p 0| + |p 1|}
  let V_slit : Set Schoenflies.Plane := {p | 4 * k < p 1 ∧ 2 < p 0 - (p 1 - 4 * k) ∧ p 0 - (p 1 - 4 * k) < 4}
  let V_neck : Set Schoenflies.Plane := {p | 4 * k - 1 < p 1 ∧ p 1 < 4 * k + 1 ∧ 2 < p 0 - (p 1 - 4 * k) ∧ p 0 - (p 1 - 4 * k) < 4}
  let V_cav : Set Schoenflies.Plane := {p | 0 < p 0 ∧ p 0 < 4 * B ∧ 0 < p 1 ∧ p 1 < 4 * k}
  let V : Set Schoenflies.Plane := V_out ∪ V_slit ∪ V_neck ∪ V_cav
  have hproj0 : Continuous (fun p : Schoenflies.Plane => p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hproj1 : Continuous (fun p : Schoenflies.Plane => p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU_open : IsOpen U := by
    have hOpenD : IsOpen (threePartitionOpenDelta inst) := by
      unfold threePartitionOpenDelta
      exact isOpen_lt ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
        continuous_const
    have hClosedC : IsClosed (threePartitionC inst) := by
      unfold threePartitionC rectBox
      have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ threePartitionW inst ∧ 0 ≤ p.2 ∧ p.2 ≤ threePartitionH inst} =
          Set.Icc 0 (threePartitionW inst) ×ˢ Set.Icc 0 (threePartitionH inst) := by
        ext ⟨x, y⟩; simp [Set.mem_Icc]; tauto
      rw [heq]; exact isClosed_Icc.prod isClosed_Icc
    have hClosedS : IsClosed (threePartitionSlit inst) := by
      unfold threePartitionSlit threePartitionDelta
      refine ((isClosed_le ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
        continuous_const).inter ?_)
      refine (isClosed_le continuous_const continuous_snd).inter ?_
      exact (isClosed_le continuous_const (continuous_fst.sub (continuous_snd.sub continuous_const))).inter
        (isClosed_le (continuous_fst.sub (continuous_snd.sub continuous_const)) continuous_const)
    exact (hOpenD.sdiff (hClosedC.union hClosedS)).preimage planeToProdHomeo.continuous
  have hV_open : IsOpen V := by
    have h1 : IsOpen V_out :=
      isOpen_lt continuous_const ((continuous_abs.comp hproj0).add (continuous_abs.comp hproj1))
    have h2 : IsOpen V_slit :=
      (isOpen_lt continuous_const hproj1).inter
      ((isOpen_lt continuous_const (hproj0.sub (hproj1.sub continuous_const))).inter
       (isOpen_lt (hproj0.sub (hproj1.sub continuous_const)) continuous_const))
    have h3 : IsOpen V_neck :=
      (isOpen_lt continuous_const hproj1).inter
      ((isOpen_lt hproj1 continuous_const).inter
      ((isOpen_lt continuous_const (hproj0.sub (hproj1.sub continuous_const))).inter
       (isOpen_lt (hproj0.sub (hproj1.sub continuous_const)) continuous_const)))
    have h4 : IsOpen V_cav :=
      (isOpen_lt continuous_const hproj0).inter
      ((isOpen_lt hproj0 continuous_const).inter
      ((isOpen_lt continuous_const hproj1).inter
       (isOpen_lt hproj1 continuous_const)))
    exact ((h1.union h2).union h3).union h4
  -- Open diamond in `Plane` is convex
  have hD_conv : Convex ℝ {p : Schoenflies.Plane | |p 0| + |p 1| < 8 * B + 8 * k + 16} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [plane_smul_add_zero, plane_smul_add_one]
    have h1 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
      calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
      calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h3 := convex_combo_lt ha hb hab hx hy
    linarith
  -- Decompose U into 5 overlapping convex sets
  have hU_conn : IsConnected U := by
    let D : Set Schoenflies.Plane := {p | |p 0| + |p 1| < 8 * B + 8 * k + 16}
    let U_bot : Set Schoenflies.Plane := D ∩ {p | p 1 < 0}
    let U_left : Set Schoenflies.Plane := D ∩ {p | p 0 < 0}
    let U_right : Set Schoenflies.Plane := D ∩ {p | 4 * B < p 0 ∧ p 1 < 4 * k + 1}
    let U_tl : Set Schoenflies.Plane := D ∩ {p | 4 * k < p 1 ∧ p 0 - (p 1 - 4 * k) < 2}
    let U_tr : Set Schoenflies.Plane := D ∩ {p | 4 * k < p 1 ∧ 4 < p 0 - (p 1 - 4 * k)}
    have hbot : IsConnected U_bot :=
      ⟨⟨planeToProdHomeo.symm (0, -1), (by
        simp only [U_bot, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_zero, abs_neg, abs_one]
        exact ⟨by linarith, by norm_num⟩)⟩,
       (hD_conv.inter (fun x hx y hy a b ha hb hab => by
         simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [plane_smul_add_one]
         exact convex_combo_lt ha hb hab hx hy)).isPreconnected⟩
    have hleft : IsConnected U_left :=
      ⟨⟨planeToProdHomeo.symm (-1, -1), (by
        simp only [U_left, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        exact ⟨by linarith, by norm_num⟩)⟩,
       (hD_conv.inter (fun x hx y hy a b ha hb hab => by
         simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [plane_smul_add_zero]
         exact convex_combo_lt ha hb hab hx hy)).isPreconnected⟩
    have hright : IsConnected U_right :=
      ⟨⟨planeToProdHomeo.symm (4 * B + 1, -1), (by
        simp only [U_right, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1)]
        exact ⟨by linarith, by linarith, by linarith⟩)⟩,
       (hD_conv.inter (fun x hx y hy a b ha hb hab => by
         simp only [Set.mem_setOf_eq] at hx hy ⊢
         rw [plane_smul_add_zero, plane_smul_add_one]
         exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2 hy.2⟩)).isPreconnected⟩
    have htl : IsConnected U_tl :=
      ⟨⟨planeToProdHomeo.symm (-1, 4 * k + 1), (by
        simp only [U_tl, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * k + 1)]
        exact ⟨by linarith, by linarith, by linarith⟩)⟩,
       (hD_conv.inter (fun x hx y hy a b ha hb hab => by
         simp only [Set.mem_setOf_eq] at hx hy ⊢
         rw [plane_smul_add_zero, plane_smul_add_one]
         have h2 := convex_combo_lt ha hb hab hx.2 hy.2
         exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, by nlinarith⟩)).isPreconnected⟩
    have htr : IsConnected U_tr :=
      ⟨⟨planeToProdHomeo.symm (4 * B + 1, 4 * k + 1 / 2), (by
        simp only [U_tr, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1), abs_of_pos (by linarith : 0 < 4 * k + 1 / 2)]
        exact ⟨by linarith, by linarith, by linarith⟩)⟩,
       (hD_conv.inter (fun x hx y hy a b ha hb hab => by
         simp only [Set.mem_setOf_eq] at hx hy ⊢
         rw [plane_smul_add_zero, plane_smul_add_one]
         have h2 := convex_combo_gt ha hb hab hx.2 hy.2
         exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, by nlinarith⟩)).isPreconnected⟩
    have h1 := isConnected_union_of_mem hbot hleft (x := planeToProdHomeo.symm (-1, -1))
      (by simp only [U_bot, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]; exact ⟨by linarith, by norm_num⟩)
      (by simp only [U_left, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]; exact ⟨by linarith, by norm_num⟩)
    have h2 := isConnected_union_of_mem h1 hright (x := planeToProdHomeo.symm (4 * B + 1, -1))
      (Or.inl (by
        simp only [U_bot, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1)]
        exact ⟨by linarith, by norm_num⟩))
      (by
        simp only [U_right, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1)]
        exact ⟨by linarith, by linarith, by linarith⟩)
    have h3 := isConnected_union_of_mem h2 htl (x := planeToProdHomeo.symm (-1, 4 * k + 1))
      (Or.inl (Or.inr (by
        simp only [U_left, D, Set.mem_inter_iff, Set.mem_setOf_eq,
          planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * k + 1)]
        exact ⟨by linarith, by norm_num⟩)))
      (by
        simp only [U_tl, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one, abs_neg, abs_one]
        rw [abs_of_pos (by linarith : 0 < 4 * k + 1)]
        exact ⟨by linarith, by linarith, by linarith⟩)
    have h4 := isConnected_union_of_mem h3 htr (x := planeToProdHomeo.symm (4 * B + 1, 4 * k + 1 / 2))
      (Or.inl (Or.inr (by
        simp only [U_right, D, Set.mem_inter_iff, Set.mem_setOf_eq,
          planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1), abs_of_pos (by linarith : 0 < 4 * k + 1 / 2)]
        exact ⟨by linarith, by linarith, by linarith⟩)))
      (by
        simp only [U_tr, D, Set.mem_inter_iff, Set.mem_setOf_eq, planeToProdHomeo_symm_zero,
          planeToProdHomeo_symm_one]
        rw [abs_of_pos (by linarith : 0 < 4 * B + 1), abs_of_pos (by linarith : 0 < 4 * k + 1 / 2)]
        exact ⟨by linarith, by linarith, by linarith⟩)
    have hUeq : U = (((U_bot ∪ U_left) ∪ U_right) ∪ U_tl) ∪ U_tr := by
      ext p
      simp only [U, Set.mem_preimage, Set.mem_sdiff, Set.mem_union, threePartitionOpenDelta,
        threePartitionC, threePartitionSlit, threePartitionDelta, rectBox, hW, hH, h2L,
        Set.mem_setOf_eq, planeToProdHomeo_apply, U_bot, U_left, U_right, U_tl, U_tr, D,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hD, hnot⟩
        push Not at hnot
        rcases hnot with ⟨hnotC, hnotS⟩
        by_cases hy0 : p 1 < 0
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hD, hy0⟩)))
        · by_cases hx0 : p 0 < 0
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hD, hx0⟩)))
          · by_cases hyH : 4 * k < p 1
            · have hs := hnotS hD.le hyH.le
              by_cases hlt2 : p 0 - (p 1 - 4 * k) < 2
              · exact Or.inl (Or.inr ⟨hD, hyH, hlt2⟩)
              · exact Or.inr ⟨hD, hyH, hs (by linarith)⟩
            · have hxW : 4 * B < p 0 := by
                by_contra hle; push Not at hle
                exact absurd (hnotC (by linarith) hle (by linarith)) (by linarith)
              exact Or.inl (Or.inl (Or.inr ⟨hD, hxW, by linarith⟩))
      · rintro ((((⟨hD, hy⟩ | ⟨hD, hx⟩) | ⟨hD, hx, hy⟩) | ⟨hD, hy, hlt⟩) | ⟨hD, hy, hgt⟩)
        · refine ⟨hD, ?_⟩; rintro (hC | hS) <;> linarith
        · refine ⟨hD, ?_⟩; rintro (hC | hS) <;> linarith
        · refine ⟨hD, ?_⟩; rintro (hC | hS) <;> linarith
        · refine ⟨hD, ?_⟩; rintro (hC | hS) <;> linarith
        · refine ⟨hD, ?_⟩; rintro (hC | hS) <;> linarith
    rwa [hUeq]
  -- V is connected: V_out — V_slit — V_neck — V_cav
  have hV_conn : IsConnected V := by
    let Q1 : Set Schoenflies.Plane := {p | 8 * B + 8 * k + 16 < p 0 + p 1}
    let Q2 : Set Schoenflies.Plane := {p | 8 * B + 8 * k + 16 < p 0 - p 1}
    let Q3 : Set Schoenflies.Plane := {p | 8 * B + 8 * k + 16 < -p 0 - p 1}
    let Q4 : Set Schoenflies.Plane := {p | 8 * B + 8 * k + 16 < -p 0 + p 1}
    have hQ1c : Convex ℝ Q1 := fun x hx y hy a b ha hb hab => by
      simp only [Q1, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h := convex_combo_gt ha hb hab hx hy; linarith
    have hQ2c : Convex ℝ Q2 := fun x hx y hy a b ha hb hab => by
      simp only [Q2, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h := convex_combo_gt ha hb hab hx hy; linarith
    have hQ3c : Convex ℝ Q3 := fun x hx y hy a b ha hb hab => by
      simp only [Q3, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h := convex_combo_gt ha hb hab hx hy; linarith
    have hQ4c : Convex ℝ Q4 := fun x hx y hy a b ha hb hab => by
      simp only [Q4, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h := convex_combo_gt ha hb hab hx hy; linarith
    have hQ1 : IsConnected Q1 :=
      ⟨⟨planeToProdHomeo.symm (8 * B + 8 * k + 17, 0), (by simp [Q1]; linarith)⟩, hQ1c.isPreconnected⟩
    have hQ2 : IsConnected Q2 :=
      ⟨⟨planeToProdHomeo.symm (8 * B + 8 * k + 17, 0), (by simp [Q2]; linarith)⟩, hQ2c.isPreconnected⟩
    have hQ3 : IsConnected Q3 :=
      ⟨⟨planeToProdHomeo.symm (0, -(8 * B + 8 * k + 17)), (by simp [Q3]; linarith)⟩, hQ3c.isPreconnected⟩
    have hQ4 : IsConnected Q4 :=
      ⟨⟨planeToProdHomeo.symm (-(8 * B + 8 * k + 17), 0), (by simp [Q4]; linarith)⟩, hQ4c.isPreconnected⟩
    have h12 := isConnected_union_of_mem hQ1 hQ2 (x := planeToProdHomeo.symm (8 * B + 8 * k + 17, 0))
      (by simp [Q1]; linarith) (by simp [Q2]; linarith)
    have h123 := isConnected_union_of_mem h12 hQ3 (x := planeToProdHomeo.symm (0, -(8 * B + 8 * k + 17)))
      (Or.inr (by simp [Q2]; linarith)) (by simp [Q3]; linarith)
    have h1234 := isConnected_union_of_mem h123 hQ4 (x := planeToProdHomeo.symm (-(8 * B + 8 * k + 17), 0))
      (Or.inr (by simp [Q3]; linarith)) (by simp [Q4]; linarith)
    have hVout_eq : V_out = ((Q1 ∪ Q2) ∪ Q3) ∪ Q4 := by
      ext p
      simp only [V_out, Q1, Q2, Q3, Q4, Set.mem_union, Set.mem_setOf_eq]
      rcases le_or_gt 0 (p 0) with hx | hx <;> rcases le_or_gt 0 (p 1) with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]; constructor <;> intro h
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases h with ((h | h) | h) | h <;> linarith
      · rw [abs_of_nonneg hx, abs_of_neg hy]; constructor <;> intro h
        · exact Or.inl (Or.inl (Or.inr (by linarith)))
        · rcases h with ((h | h) | h) | h <;> linarith
      · rw [abs_of_neg hx, abs_of_nonneg hy]; constructor <;> intro h
        · exact Or.inr (by linarith)
        · rcases h with ((h | h) | h) | h <;> linarith
      · rw [abs_of_neg hx, abs_of_neg hy]; constructor <;> intro h
        · exact Or.inl (Or.inr (by linarith))
        · rcases h with ((h | h) | h) | h <;> linarith
    have hVout : IsConnected V_out := hVout_eq ▸ h1234
    have hVslit_c : Convex ℝ V_slit := fun x hx y hy a b ha hb hab => by
      simp only [V_slit, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h2 := convex_combo_gt ha hb hab hx.2.1 hy.2.1
      have h3 := convex_combo_lt ha hb hab hx.2.2 hy.2.2
      exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, by nlinarith, by nlinarith⟩
    have hVneck_c : Convex ℝ V_neck := fun x hx y hy a b ha hb hab => by
      simp only [V_neck, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      have h3 := convex_combo_gt ha hb hab hx.2.2.1 hy.2.2.1
      have h4 := convex_combo_lt ha hb hab hx.2.2.2 hy.2.2.2
      exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2.1 hy.2.1,
        by nlinarith, by nlinarith⟩
    have hVcav_c : Convex ℝ V_cav := fun x hx y hy a b ha hb hab => by
      simp only [V_cav, Set.mem_setOf_eq] at hx hy ⊢
      rw [plane_smul_add_zero, plane_smul_add_one]
      exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2.1 hy.2.1,
        convex_combo_gt ha hb hab hx.2.2.1 hy.2.2.1, convex_combo_lt ha hb hab hx.2.2.2 hy.2.2.2⟩
    have hVslit : IsConnected V_slit :=
      ⟨⟨planeToProdHomeo.symm (3 + 1, 4 * k + 1), (by simp [V_slit]; constructor <;> linarith)⟩, hVslit_c.isPreconnected⟩
    have hVneck : IsConnected V_neck :=
      ⟨⟨planeToProdHomeo.symm (3, 4 * k), (by simp [V_neck]; constructor <;> linarith)⟩, hVneck_c.isPreconnected⟩
    have hVcav : IsConnected V_cav :=
      ⟨⟨planeToProdHomeo.symm (3, 4 * k - 1 / 2), (by simp [V_cav]; constructor <;> linarith)⟩, hVcav_c.isPreconnected⟩
    have hVS := isConnected_union_of_mem hVout hVslit
      (x := planeToProdHomeo.symm (8 * B + 8 * k + 20, 8 * B + 12 * k + 17))
      (by simp only [V_out, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
      (by simp only [V_slit, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
          exact ⟨by linarith, by linarith, by linarith⟩)
    have hVSN := isConnected_union_of_mem hVS hVneck
      (x := planeToProdHomeo.symm (7 / 2, 4 * k + 1 / 2))
      (Or.inr (by simp only [V_slit, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
                  exact ⟨by linarith, by linarith, by linarith⟩))
      (by simp only [V_neck, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    exact isConnected_union_of_mem hVSN hVcav
      (x := planeToProdHomeo.symm (5 / 2, 4 * k - 1 / 2))
      (Or.inr (by simp only [V_neck, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩))
      (by simp only [V_cav, Set.mem_setOf_eq, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have hU_bdd : IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨8 * B + 8 * k + 16, fun p hp => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hD : |p 0| + |p 1| < 8 * B + 8 * k + 16 := by
      have := hp.1
      simp only [threePartitionOpenDelta, h2L, Set.mem_setOf_eq, planeToProdHomeo_apply] at this
      exact this
    have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hsq : (p 0) ^ 2 + (p 1) ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      have h0 : (p 0) ^ 2 = |p 0| ^ 2 := (sq_abs _).symm
      have h1 : (p 1) ^ 2 = |p 1| ^ 2 := (sq_abs _).symm
      rw [h0, h1]; nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    have hle : ‖p‖ ^ 2 ≤ (8 * B + 8 * k + 16) ^ 2 := by
      rw [hnorm]; nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    nlinarith [norm_nonneg p]
  have hV_unbdd : ¬ IsBounded V := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    rintro ⟨R, hR⟩
    let p := planeToProdHomeo.symm (|R| + 8 * B + 8 * k + 17, 0)
    have hpV : p ∈ V := Or.inl (Or.inl (Or.inl (by
      simp only [V_out, Set.mem_setOf_eq, p, planeToProdHomeo_symm_zero, planeToProdHomeo_symm_one,
        abs_zero, add_zero]
      rw [abs_of_pos (by linarith [abs_nonneg R])]; linarith [abs_nonneg R])))
    have hpR := hR hpV
    simp only [Metric.mem_closedBall, dist_zero_right] at hpR
    have h0 : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
    have hp0 : |p 0| = |R| + 8 * B + 8 * k + 17 := by
      simp only [p, planeToProdHomeo_symm_zero]
      exact abs_of_pos (by linarith [abs_nonneg R])
    linarith [le_abs_self R]
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro p hpU hpV
    simp only [U, Set.mem_preimage, Set.mem_sdiff, Set.mem_union, threePartitionOpenDelta,
      threePartitionC, threePartitionSlit, threePartitionDelta, rectBox, hW, hH, h2L,
      Set.mem_setOf_eq, planeToProdHomeo_apply] at hpU
    rcases hpU with ⟨hD, hnot⟩
    rcases hpV with ((h | h) | h) | h
    · simp only [V_out, Set.mem_setOf_eq] at h; linarith
    · simp only [V_slit, Set.mem_setOf_eq] at h
      exact hnot (Or.inr ⟨hD.le, h.1.le, h.2.1.le, h.2.2.le⟩)
    · simp only [V_neck, Set.mem_setOf_eq] at h
      by_cases hy : p 1 ≤ 4 * k
      · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, hy⟩)
      · exact hnot (Or.inr ⟨hD.le, by linarith, h.2.2.1.le, h.2.2.2.le⟩)
    · simp only [V_cav, Set.mem_setOf_eq] at h
      exact hnot (Or.inl ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
  -- Helper: every point of P.carrier satisfies `frameEdgePred` for some `e`
  have hcar_pred : ∀ p ∈ P.carrier, ∃ e : ZMod 12, frameEdgePred B k e (p 0) (p 1) := by
    intro p hp
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hp
    rcases hp with ⟨e, he⟩
    have hv_eq : ∀ idx : ZMod 12, P.vertex idx = ratPointToPlane (threePartitionFrameVertsZMod inst idx) :=
      (threePartitionFramePoly inst).verts_eq
    rw [ClosedPolygon.edge, hv_eq, hv_eq] at he
    exact ⟨e, frameEdge_imp_pred inst e p he⟩
  have hU_car : Disjoint U P.carrier := by
    rw [Set.disjoint_left]
    intro p hpU hpC
    rcases hcar_pred p hpC with ⟨e, he⟩
    simp only [U, Set.mem_preimage, Set.mem_sdiff, Set.mem_union, threePartitionOpenDelta,
      threePartitionC, threePartitionSlit, threePartitionDelta, rectBox, hW, hH, h2L,
      Set.mem_setOf_eq, planeToProdHomeo_apply] at hpU
    rcases hpU with ⟨hD, hnot⟩
    rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [frameEdgePred] at he
    · rw [abs_of_nonneg he.2.1, abs_of_nonpos he.2.2] at hD; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg he.2.2] at hD; linarith
    · exact hnot (Or.inr ⟨hD.le, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact hnot (Or.inr ⟨hD.le, by linarith, by linarith, by linarith⟩)
    · rw [abs_of_nonneg he.2.1, abs_of_nonneg (by linarith)] at hD; linarith
    · rw [abs_of_nonpos he.2.1, abs_of_nonneg he.2.2] at hD; linarith
    · rw [abs_of_nonpos he.2.1, abs_of_nonpos he.2.2] at hD; linarith
  have hV_car : Disjoint V P.carrier := by
    rw [Set.disjoint_left]
    intro p hpV hpC
    rcases hcar_pred p hpC with ⟨e, he⟩
    have hDle : |p 0| + |p 1| ≤ 8 * B + 8 * k + 16 := by
      rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEdgePred] at he
      · rw [abs_of_nonneg he.2.1, abs_of_nonpos he.2.2]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg he.2.2]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg he.2.1]; linarith
      · rw [abs_of_nonneg he.2.1, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg he.2.1]; linarith
      · rw [abs_of_nonneg he.2.1, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg he.2.1, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos he.2.1, abs_of_nonneg he.2.2]; linarith
      · rw [abs_of_nonpos he.2.1, abs_of_nonpos he.2.2]; linarith
    rcases hpV with ((h | h) | h) | h
    · simp only [V_out, Set.mem_setOf_eq] at h; linarith
    · simp only [V_slit, Set.mem_setOf_eq] at h
      rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEdgePred] at he <;> linarith
    · simp only [V_neck, Set.mem_setOf_eq] at h
      rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEdgePred] at he <;> linarith
    · simp only [V_cav, Set.mem_setOf_eq] at h
      rcases zmod12_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEdgePred] at he <;> linarith
  have hcover : P.carrierᶜ ⊆ U ∪ V := by
    intro p hp
    by_contra hnot
    have hnotU : p ∉ U := fun h => hnot (Or.inl h)
    have hnotV : p ∉ V := fun h => hnot (Or.inr h)
    have hDle : |p 0| + |p 1| ≤ 8 * B + 8 * k + 16 := by
      by_contra hlt; push Not at hlt
      exact hnotV (Or.inl (Or.inl (Or.inl hlt)))
    have hmem_car : ∃ e : ZMod 12, frameEdgePred B k e (p 0) (p 1) := by
      by_cases hDeq : |p 0| + |p 1| = 8 * B + 8 * k + 16
      · rcases le_or_gt 0 (p 0) with hx | hx <;> rcases le_or_gt 0 (p 1) with hy | hy
        · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hDeq
          by_cases hx2 : 4 * B + 2 * k + 10 ≤ p 0
          · exact ⟨1, hDeq, hx2, hy⟩
          · by_cases hx9 : p 0 ≤ 4 * B + 2 * k + 9
            · exact ⟨9, hDeq, hx, hx9⟩
            · exfalso; exact hnotV (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)))
        · rw [abs_of_nonneg hx, abs_of_neg hy] at hDeq
          exact ⟨0, by linarith, hx, hy.le⟩
        · rw [abs_of_neg hx, abs_of_nonneg hy] at hDeq
          exact ⟨10, by linarith, hx.le, hy⟩
        · rw [abs_of_neg hx, abs_of_neg hy] at hDeq
          exact ⟨11, by linarith, hx.le, hy.le⟩
      · have hDlt : |p 0| + |p 1| < 8 * B + 8 * k + 16 := lt_of_le_of_ne hDle hDeq
        have hCS : (0 ≤ p 0 ∧ p 0 ≤ 4 * B ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 * k) ∨
            (4 * k ≤ p 1 ∧ 2 ≤ p 0 - (p 1 - 4 * k) ∧ p 0 - (p 1 - 4 * k) ≤ 4) := by
          by_contra hneither
          apply hnotU
          simp only [U, Set.mem_preimage, Set.mem_sdiff, Set.mem_union, threePartitionOpenDelta,
            threePartitionC, threePartitionSlit, threePartitionDelta, rectBox, hW, hH, h2L,
            Set.mem_setOf_eq, planeToProdHomeo_apply]
          refine ⟨hDlt, ?_⟩
          rintro (hC | hS)
          · exact hneither (Or.inl hC)
          · exact hneither (Or.inr hS.2)
        rcases hCS with hC | hS
        · by_cases hx0 : p 0 = 0
          · exact ⟨6, hx0, hC.2.2.1, hC.2.2.2⟩
          · by_cases hxW : p 0 = 4 * B
            · exact ⟨4, hxW, hC.2.2.1, hC.2.2.2⟩
            · by_cases hy0 : p 1 = 0
              · exact ⟨5, hy0, hC.1, hC.2.1⟩
              · by_cases hyH : p 1 = 4 * k
                · by_cases hx2 : p 0 ≤ 2
                  · exact ⟨7, hyH, hC.1, hx2⟩
                  · by_cases hx4 : 4 ≤ p 0
                    · exact ⟨3, hyH, hx4, hC.2.1⟩
                    · exfalso
                      exact hnotV (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
                · exfalso
                  exact hnotV (Or.inr ⟨lt_of_le_of_ne hC.1 (Ne.symm hx0),
                    lt_of_le_of_ne hC.2.1 hxW,
                    lt_of_le_of_ne hC.2.2.1 (Ne.symm hy0),
                    lt_of_le_of_ne hC.2.2.2 hyH⟩)
        · by_cases hyH : p 1 = 4 * k
          · by_cases hx2 : p 0 = 2
            · exact ⟨7, hyH, by linarith, by linarith⟩
            · by_cases hx4 : p 0 = 4
              · exact ⟨3, hyH, by linarith, by linarith⟩
              · exfalso
                have hgt2 : 2 < p 0 := lt_of_le_of_ne (by linarith) (Ne.symm hx2)
                have hlt4 : p 0 < 4 := lt_of_le_of_ne (by linarith) hx4
                exact hnotV (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
          · have hyGt : 4 * k < p 1 := lt_of_le_of_ne hS.1 (Ne.symm hyH)
            have hxPos : 0 ≤ p 0 := by linarith
            have hyPos : 0 ≤ p 1 := by linarith
            rw [abs_of_nonneg hxPos, abs_of_nonneg hyPos] at hDlt
            by_cases hl : p 0 - (p 1 - 4 * k) = 2
            · exact ⟨8, by linarith, by linarith, by linarith⟩
            · by_cases hr : p 0 - (p 1 - 4 * k) = 4
              · exact ⟨2, by linarith, by linarith, by linarith⟩
              · exfalso
                exact hnotV (Or.inl (Or.inl (Or.inr ⟨hyGt,
                  lt_of_le_of_ne hS.2.1 (Ne.symm hl),
                  lt_of_le_of_ne hS.2.2 hr⟩)))
    rcases hmem_car with ⟨e, he⟩
    apply hp
    rw [ClosedPolygon.carrier, Set.mem_iUnion]
    exact ⟨e, mem_frame_edge_of_pred inst e p he⟩
  have hins : (threePartitionFramePoly inst).interior = U :=
    inside_eq_of_decomp P U V hU_open hV_open hU_conn hV_conn hU_bdd hV_unbdd
      hUV hU_car hV_car hcover
  rw [hins]
  exact Set.image_preimage_eq _ planeToProdHomeo.surjective

/-- The closed polygonal region of `threePartitionFramePoly inst` corresponds to `threePartitionFrame inst`. -/
lemma threePartitionFramePoly_region (inst : ThreePartitionInstance) :
    planeToProdHomeo '' (threePartitionFramePoly inst).region =
      threePartitionFrame inst := by
  change planeToProdHomeo '' closure (threePartitionFramePoly inst).interior = _
  rw [planeToProdHomeo.image_closure, threePartitionFramePoly_interior]
  unfold threePartitionFrame
  apply Set.Subset.antisymm
  · apply closure_mono
    intro p ⟨hD, hnot⟩
    change |p.1| + |p.2| < 2 * threePartitionL inst at hD
    exact ⟨le_of_lt hD, hnot⟩
  · apply closure_minimal _ isClosed_closure
    intro p ⟨hD, hnot⟩
    by_cases hlt : |p.1| + |p.2| < 2 * threePartitionL inst
    · exact subset_closure ⟨hlt, hnot⟩
    · -- `p` is on the outer diamond boundary and outside the closed set `C ∪ Slit`;
      -- shrink `p` radially toward `(0, 0)`!
      have hClosedCS : IsClosed (threePartitionC inst ∪ threePartitionSlit inst) := by
        refine IsClosed.union ?_ ?_
        · unfold threePartitionC rectBox
          have heq : {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ threePartitionW inst ∧ 0 ≤ q.2 ∧ q.2 ≤ threePartitionH inst} =
              Set.Icc 0 (threePartitionW inst) ×ˢ Set.Icc 0 (threePartitionH inst) := by
            ext ⟨x, y⟩; simp [Set.mem_Icc]; tauto
          rw [heq]; exact isClosed_Icc.prod isClosed_Icc
        · unfold threePartitionSlit threePartitionDelta
          exact ((isClosed_le ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
            continuous_const).inter
            ((isClosed_le continuous_const continuous_snd).inter
            ((isClosed_le continuous_const (continuous_fst.sub (continuous_snd.sub continuous_const))).inter
             (isClosed_le (continuous_fst.sub (continuous_snd.sub continuous_const)) continuous_const))))
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hopen : IsOpen (threePartitionC inst ∪ threePartitionSlit inst)ᶜ := hClosedCS.isOpen_compl
      rcases Metric.isOpen_iff.mp hopen p hnot with ⟨δ, hδ, hball⟩
      have h2Lpos : 0 < 2 * threePartitionL inst := by
        unfold threePartitionL threePartitionW threePartitionH
        have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
        have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
        linarith
      have hpeq : |p.1| + |p.2| = 2 * threePartitionL inst := le_antisymm hD (not_lt.mp hlt)
      have h4L : 0 < 4 * threePartitionL inst + 1 := by linarith
      set r : ℝ := min (1 / 2) (min (ε / (4 * threePartitionL inst + 1)) (δ / (4 * threePartitionL inst + 1)))
      have hr0 : 0 < r := lt_min (by norm_num) (lt_min (div_pos hε h4L) (div_pos hδ h4L))
      have hr1 : r < 1 := by
        have : r ≤ 1 / 2 := min_le_left _ _
        linarith
      let q : ℝ × ℝ := ((1 - r) * p.1, (1 - r) * p.2)
      have hdist_le : dist p q ≤ r * (|p.1| + |p.2|) := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |p.1 - (1 - r) * p.1| = r * |p.1| := by
          rw [show p.1 - (1 - r) * p.1 = r * p.1 by ring, abs_mul, abs_of_pos hr0]
        have h2 : |p.2 - (1 - r) * p.2| = r * |p.2| := by
          rw [show p.2 - (1 - r) * p.2 = r * p.2 by ring, abs_mul, abs_of_pos hr0]
        rw [h1, h2]
        exact max_le (by nlinarith [abs_nonneg p.2]) (by nlinarith [abs_nonneg p.1])
      rw [hpeq] at hdist_le
      have hdist_lt_eps : dist p q < ε := by
        have hre : r ≤ ε / (4 * threePartitionL inst + 1) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hmul : r * (2 * threePartitionL inst) ≤ ε / (4 * threePartitionL inst + 1) * (2 * threePartitionL inst) :=
          mul_le_mul_of_nonneg_right hre h2Lpos.le
        have hlt' : ε / (4 * threePartitionL inst + 1) * (2 * threePartitionL inst) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      have hdist_lt_del : dist q p < δ := by
        rw [dist_comm]
        have hrd : r ≤ δ / (4 * threePartitionL inst + 1) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul : r * (2 * threePartitionL inst) ≤ δ / (4 * threePartitionL inst + 1) * (2 * threePartitionL inst) :=
          mul_le_mul_of_nonneg_right hrd h2Lpos.le
        have hlt' : δ / (4 * threePartitionL inst + 1) * (2 * threePartitionL inst) < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      refine ⟨q, ⟨?_, hball hdist_lt_del⟩, hdist_lt_eps⟩
      change |(1 - r) * p.1| + |(1 - r) * p.2| < 2 * threePartitionL inst
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - r)]
      nlinarith

/-! ## Part A.4: `threePartitionToConn`, Acceptance Equivalence, and Grid Bounds -/

/-- The `CONN` instance constructed from a `3-Partition` instance:
piece `0` is the 12-vertex frame `threePartitionFramePoly inst`,
and piece `i + 1` is the rectangle `threePartitionRectPoly inst i`. -/
def threePartitionToConn (inst : ThreePartitionInstance) : ConnInstance where
  n := 3 * inst.k + 1
  hn := by omega
  pieces i :=
    if h : i.1 = 0 then threePartitionFramePoly inst
    else threePartitionRectPoly inst ⟨i.1 - 1, by omega⟩

/-- Exact equivalence between translations-only `CONN` acceptance of `threePartitionToConn inst`
and `3-Partition` acceptance of `inst`. -/
theorem threePartitionToConn_accepted_iff (inst : ThreePartitionInstance) :
    CONN.TranslationAccepted (threePartitionToConn inst) ↔ ThreePartition.Accepted inst := by
  rw [← thm_translations_three_partition inst]
  -- Helper: `interior` of `threePartitionFramePoly` and `threePartitionRectPoly` equals `interior` of `region`
  have hF_int : planeToProdHomeo '' (threePartitionFramePoly inst).interior =
      _root_.interior (threePartitionFrame inst) := by
    have h1 := SimplePolygon.interior_polyRegion_eq (threePartitionFramePoly inst).toSimplePolygon
    change _root_.interior (threePartitionFramePoly inst).region = (threePartitionFramePoly inst).interior at h1
    rw [← h1, planeToProdHomeo.image_interior, threePartitionFramePoly_region]
  have hR_int : ∀ i : Fin (3 * inst.k),
      planeToProdHomeo '' (threePartitionRectPoly inst i).interior =
      _root_.interior (threePartitionRect inst i) := fun i => by
    have h1 := SimplePolygon.interior_polyRegion_eq (threePartitionRectPoly inst i).toSimplePolygon
    change _root_.interior (threePartitionRectPoly inst i).region = (threePartitionRectPoly inst i).interior at h1
    rw [← h1, planeToProdHomeo.image_interior, threePartitionRectPoly_region]
  -- Helper: image of translated interior under `planeToProdHomeo`
  have htr_int : ∀ (t : Schoenflies.Plane) (P : RatSimplePolygon) (S : Set (ℝ × ℝ)),
      planeToProdHomeo '' P.region = S →
      planeToProdHomeo '' ((planeTranslation t).apply '' P.interior) =
        _root_.interior (translateSet (planeToProdHomeo t) S) := fun t P S hreg => by
    have h1 := SimplePolygon.interior_polyRegion_eq P.toSimplePolygon
    change _root_.interior P.region = P.interior at h1
    have h2 : (planeTranslation t).apply '' P.interior =
        _root_.interior ((planeTranslation t).apply '' P.region) := by
      rw [← h1]
      exact ((planeTranslation t).toHomeomorph).image_interior P.region
    rw [h2, planeToProdHomeo.image_interior, planeToProdHomeo_image_translation, hreg]
  constructor
  · rintro ⟨t, hdisj, hconn⟩
    have hn_eq : (threePartitionToConn inst).n = 3 * inst.k + 1 := rfl
    refine ⟨planeToProdHomeo (t ⟨0, by rw [hn_eq]; omega⟩),
            fun i => planeToProdHomeo (t ⟨i.1 + 1, by rw [hn_eq]; omega⟩), ?_, ?_, ?_⟩
    · intro i
      have hd := hdisj ⟨0, by rw [hn_eq]; omega⟩ ⟨i.1 + 1, by rw [hn_eq]; omega⟩ (by simp [Fin.ext_iff])
      have hd' := Set.disjoint_image_of_injective planeToProdHomeo.injective hd
      have h0 : (threePartitionToConn inst).pieces ⟨0, by rw [hn_eq]; omega⟩ = threePartitionFramePoly inst := by
        simp [threePartitionToConn]
      have hi : (threePartitionToConn inst).pieces ⟨i.1 + 1, by rw [hn_eq]; omega⟩ = threePartitionRectPoly inst i := by
        simp [threePartitionToConn]
      rw [h0, hi, htr_int _ _ _ (threePartitionFramePoly_region inst),
        htr_int _ _ _ (threePartitionRectPoly_region inst i)] at hd'
      exact hd'
    · intro i j hij
      have hne : (⟨i.1 + 1, by rw [hn_eq]; omega⟩ : Fin (threePartitionToConn inst).n) ≠
          ⟨j.1 + 1, by rw [hn_eq]; omega⟩ := by
        intro h; exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
      have hd := hdisj ⟨i.1 + 1, by rw [hn_eq]; omega⟩ ⟨j.1 + 1, by rw [hn_eq]; omega⟩ hne
      have hd' := Set.disjoint_image_of_injective planeToProdHomeo.injective hd
      have hi : (threePartitionToConn inst).pieces ⟨i.1 + 1, by rw [hn_eq]; omega⟩ = threePartitionRectPoly inst i := by
        simp [threePartitionToConn]
      have hj : (threePartitionToConn inst).pieces ⟨j.1 + 1, by rw [hn_eq]; omega⟩ = threePartitionRectPoly inst j := by
        simp [threePartitionToConn]
      rw [hi, hj, htr_int _ _ _ (threePartitionRectPoly_region inst i),
        htr_int _ _ _ (threePartitionRectPoly_region inst j)] at hd'
      exact hd'
    · have hunion : planeToProdHomeo '' (⋃ idx : Fin (threePartitionToConn inst).n,
          (planeTranslation (t idx)).apply '' ((threePartitionToConn inst).pieces idx).region) =
        translateSet (planeToProdHomeo (t ⟨0, by rw [hn_eq]; omega⟩)) (threePartitionFrame inst) ∪
          ⋃ i : Fin (3 * inst.k), translateSet (planeToProdHomeo (t ⟨i.1 + 1, by rw [hn_eq]; omega⟩))
            (threePartitionRect inst i) := by
        rw [Set.image_iUnion]
        ext q
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨⟨idx, hidx_lt⟩, hq⟩
          dsimp only [threePartitionToConn] at hidx_lt
          by_cases h0 : idx = 0
          · subst h0
            left
            simp only [threePartitionToConn, ↓reduceDIte] at hq
            rwa [planeToProdHomeo_image_translation, threePartitionFramePoly_region] at hq
          · right
            refine ⟨⟨idx - 1, by omega⟩, ?_⟩
            simp only [threePartitionToConn, h0, ↓reduceDIte] at hq
            rw [planeToProdHomeo_image_translation, threePartitionRectPoly_region] at hq
            convert hq using 3
            exact congrArg t (Fin.ext (by dsimp; omega))
        · rintro (hq | ⟨i, hq⟩)
          · refine ⟨⟨0, by rw [hn_eq]; omega⟩, ?_⟩
            simp only [threePartitionToConn, ↓reduceDIte]
            rwa [planeToProdHomeo_image_translation, threePartitionFramePoly_region]
          · refine ⟨⟨i.1 + 1, by rw [hn_eq]; omega⟩, ?_⟩
            simp only [threePartitionToConn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel]
            rwa [planeToProdHomeo_image_translation, threePartitionRectPoly_region]
      rw [← hunion, ← planeToProdHomeo.image_interior]
      exact hconn.image _ planeToProdHomeo.continuous.continuousOn
  · rintro ⟨t₀, t, hdisj0, hdisjR, hconn⟩
    let tf : Fin (threePartitionToConn inst).n → Schoenflies.Plane := fun idx =>
      if h : idx.1 = 0 then planeToProdHomeo.symm t₀
      else planeToProdHomeo.symm (t ⟨idx.1 - 1, by have := idx.2; dsimp [threePartitionToConn] at this; omega⟩)
    refine ⟨tf, ?_, ?_⟩
    · intro i j hij
      apply Set.disjoint_of_subset_left (Set.subset_preimage_image planeToProdHomeo _)
      apply Set.disjoint_of_subset_right (Set.subset_preimage_image planeToProdHomeo _)
      apply Disjoint.preimage planeToProdHomeo
      have hi_lt : i.1 < 3 * inst.k + 1 := i.2
      have hj_lt : j.1 < 3 * inst.k + 1 := j.2
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun hj0 => hij (Fin.ext (hi0.trans hj0.symm))
        simp only [threePartitionToConn, tf, hi0, hj0, ↓reduceDIte]
        rw [htr_int _ _ _ (threePartitionFramePoly_region inst),
            htr_int _ _ _ (threePartitionRectPoly_region inst ⟨j.1 - 1, by omega⟩),
            planeToProdHomeo.apply_symm_apply, planeToProdHomeo.apply_symm_apply]
        exact hdisj0 ⟨j.1 - 1, by omega⟩
      · by_cases hj0 : j.1 = 0
        · simp only [threePartitionToConn, tf, hi0, hj0, ↓reduceDIte]
          rw [htr_int _ _ _ (threePartitionRectPoly_region inst ⟨i.1 - 1, by omega⟩),
              htr_int _ _ _ (threePartitionFramePoly_region inst),
              planeToProdHomeo.apply_symm_apply, planeToProdHomeo.apply_symm_apply]
          exact (hdisj0 ⟨i.1 - 1, by omega⟩).symm
        · simp only [threePartitionToConn, tf, hi0, hj0, ↓reduceDIte]
          rw [htr_int _ _ _ (threePartitionRectPoly_region inst ⟨i.1 - 1, by omega⟩),
              htr_int _ _ _ (threePartitionRectPoly_region inst ⟨j.1 - 1, by omega⟩),
              planeToProdHomeo.apply_symm_apply, planeToProdHomeo.apply_symm_apply]
          exact hdisjR ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
            (fun h => hij (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)))
    · have hunion : (⋃ idx : Fin (threePartitionToConn inst).n,
          (planeTranslation (tf idx)).apply '' ((threePartitionToConn inst).pieces idx).region) =
        planeToProdHomeo.symm '' (translateSet t₀ (threePartitionFrame inst) ∪
          ⋃ i : Fin (3 * inst.k), translateSet (t i) (threePartitionRect inst i)) := by
        apply planeToProdHomeo.injective.image_injective
        rw [Set.image_image]
        simp only [Homeomorph.apply_symm_apply, Set.image_id']
        rw [Set.image_iUnion]
        ext q
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨idx, hq⟩
          have hidx_lt : idx.1 < 3 * inst.k + 1 := idx.2
          by_cases h0 : idx.1 = 0
          · left
            simp only [threePartitionToConn, tf, h0, ↓reduceDIte] at hq
            rwa [planeToProdHomeo_image_translation, planeToProdHomeo.apply_symm_apply,
              threePartitionFramePoly_region] at hq
          · right
            refine ⟨⟨idx.1 - 1, by omega⟩, ?_⟩
            simp only [threePartitionToConn, tf, h0, ↓reduceDIte] at hq
            rwa [planeToProdHomeo_image_translation, planeToProdHomeo.apply_symm_apply,
              threePartitionRectPoly_region] at hq
        · rintro (hq | ⟨i, hq⟩)
          · refine ⟨⟨0, by dsimp [threePartitionToConn]; omega⟩, ?_⟩
            simp only [threePartitionToConn, tf, ↓reduceDIte]
            rwa [planeToProdHomeo_image_translation, planeToProdHomeo.apply_symm_apply,
              threePartitionFramePoly_region]
          · refine ⟨⟨i.1 + 1, by dsimp [threePartitionToConn]; omega⟩, ?_⟩
            simp only [threePartitionToConn, tf, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel]
            rwa [planeToProdHomeo_image_translation, planeToProdHomeo.apply_symm_apply,
              threePartitionRectPoly_region]
      rw [hunion, ← planeToProdHomeo.symm.image_interior]
      exact hconn.image _ planeToProdHomeo.symm.continuous.continuousOn

/-- Every vertex of every piece of `threePartitionToConn inst` lies on the integer grid
with polynomial coordinate bounds (`≤ 8B + 8k + 16` for the frame, `≤ 4kB` for rectangles,
and `≤ 8B + 8k + 16` for all pieces whenever `∀ i, inst.a i ≤ 2 * inst.B`). -/
theorem threePartitionToConn_grid_bound (inst : ThreePartitionInstance) :
    (∀ (idx : Fin (threePartitionToConn inst).n)
       (v : ZMod (((threePartitionToConn inst).pieces idx).m + 3)),
      (((threePartitionToConn inst).pieces idx).verts v).1.den = 1 ∧
      (((threePartitionToConn inst).pieces idx).verts v).2.den = 1) ∧
    (∀ v : ZMod 12,
      ((threePartitionFramePoly inst).verts v).1.num.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 ∧
      ((threePartitionFramePoly inst).verts v).2.num.natAbs ≤ 8 * inst.B + 8 * inst.k + 16) ∧
    (∀ (i : Fin (3 * inst.k)) (v : ZMod 4),
      ((threePartitionRectPoly inst i).verts v).1.num.natAbs ≤ 4 * inst.k * inst.B ∧
      ((threePartitionRectPoly inst i).verts v).2.num.natAbs ≤ 4) ∧
    ((∀ i, inst.a i ≤ 2 * inst.B) →
      ∀ (i : Fin (3 * inst.k)) (v : ZMod 4),
        ((threePartitionRectPoly inst i).verts v).1.num.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 ∧
        ((threePartitionRectPoly inst i).verts v).2.num.natAbs ≤ 8 * inst.B + 8 * inst.k + 16) := by
  have ha_le : ∀ i : Fin (3 * inst.k), inst.a i ≤ inst.k * inst.B := fun i => by
    rw [← inst.hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hcast_den : ∀ z : ℤ, (z : ℚ).den = 1 := fun z => Rat.den_intCast z
  have hcast_num : ∀ z : ℤ, (z : ℚ).num = z := fun z => Rat.num_intCast z
  have hframe_eq : ∀ v : ZMod 12,
      ∃ x y : ℤ, (threePartitionFramePoly inst).verts v = ((x : ℚ), (y : ℚ)) ∧
        x.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 ∧
        y.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 := by
    intro v
    rcases zmod12_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, -(8 * inst.B + 8 * inst.k + 16), by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨8 * inst.B + 8 * inst.k + 16, 0, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨4 * inst.B + 2 * inst.k + 10, 4 * inst.B + 6 * inst.k + 6, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨4, 4 * inst.k, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨4 * inst.B, 4 * inst.k, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨4 * inst.B, 0, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨0, 0, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨0, 4 * inst.k, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨2, 4 * inst.k, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨4 * inst.B + 2 * inst.k + 9, 4 * inst.B + 6 * inst.k + 7, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨0, 8 * inst.B + 8 * inst.k + 16, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
    · exact ⟨-(8 * inst.B + 8 * inst.k + 16), 0, by simp [threePartitionFramePoly, threePartitionFrameVertsZMod], by omega, by omega⟩
  have hrect_eq : ∀ (i : Fin (3 * inst.k)) (v : ZMod 4),
      ∃ x y : ℤ, (threePartitionRectPoly inst i).verts v = ((x : ℚ), (y : ℚ)) ∧
        (x = 0 ∨ x = 4 * (inst.a i : ℤ)) ∧ (y = 0 ∨ y = 4) := by
    intro i v
    rcases zmod4_cases v with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp [threePartitionRectPoly, threePartitionRectVertsZMod], Or.inl rfl, Or.inl rfl⟩
    · exact ⟨4 * (inst.a i : ℤ), 0, by simp [threePartitionRectPoly, threePartitionRectVertsZMod], Or.inr rfl, Or.inl rfl⟩
    · exact ⟨4 * (inst.a i : ℤ), 4, by simp [threePartitionRectPoly, threePartitionRectVertsZMod], Or.inr rfl, Or.inr rfl⟩
    · exact ⟨0, 4, by simp [threePartitionRectPoly, threePartitionRectVertsZMod], Or.inl rfl, Or.inr rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨idx, hidx_lt⟩ v
    dsimp only [threePartitionToConn] at hidx_lt v ⊢
    cases idx with
    | zero =>
      change ((threePartitionFramePoly inst).verts v).1.den = 1 ∧
        ((threePartitionFramePoly inst).verts v).2.den = 1
      rcases hframe_eq v with ⟨x, y, hxy, _, _⟩
      rw [hxy]; exact ⟨hcast_den x, hcast_den y⟩
    | succ j =>
      change ((threePartitionRectPoly inst ⟨j, by omega⟩).verts v).1.den = 1 ∧
        ((threePartitionRectPoly inst ⟨j, by omega⟩).verts v).2.den = 1
      rcases hrect_eq ⟨j, by omega⟩ v with ⟨x, y, hxy, _, _⟩
      rw [hxy]; exact ⟨hcast_den x, hcast_den y⟩
  · intro v
    rcases hframe_eq v with ⟨x, y, hxy, hx, hy⟩
    rw [hxy, hcast_num, hcast_num]
    exact ⟨hx, hy⟩
  · intro i v
    rcases hrect_eq i v with ⟨x, y, hxy, hx, hy⟩
    rw [hxy, hcast_num, hcast_num]
    have hi := ha_le i
    constructor
    · rcases hx with rfl | rfl
      · simp
      · have : (4 * (inst.a i : ℤ)).natAbs = 4 * inst.a i := by omega
        rw [this]; nlinarith
    · rcases hy with rfl | rfl <;> omega
  · intro hbound i v
    rcases hrect_eq i v with ⟨x, y, hxy, hx, hy⟩
    rw [hxy, hcast_num, hcast_num]
    have hi := hbound i
    constructor
    · rcases hx with rfl | rfl <;> omega
    · rcases hy with rfl | rfl <;> omega

/-! ## Part A.5: `threePartition_le_conn_translations_tm` (`PolyTimeTMReduction`) -/

/-- Raw representation of a `ThreePartitionInstance` matching `encodeThreePartitionUnary`:
`(k, B, a_list)` with unary-encoded entries. -/
private abbrev RawThreePart := (ℕ × ℕ) × List ℕ

private def encRawThreePart (r : RawThreePart) : List Bool :=
  (encUnary r.1.1 ++ encUnary r.1.2) ++ encList encUnary r.2

private def threePartToRaw (inst : ThreePartitionInstance) : RawThreePart :=
  ((inst.k, inst.B), List.ofFn inst.a)

private lemma encodeThreePartitionUnary_eq_raw (inst : ThreePartitionInstance) :
    encodeThreePartitionUnary inst = encRawThreePart (threePartToRaw inst) := by
  simp [encodeThreePartitionUnary, encRawThreePart, threePartToRaw, encFinFun]

/-- Raw construction of the 12-vertex frame polygon from `(k, B)`. -/
private def rawThreePartFrame (k B : ℕ) : RawRatPoly :=
  let L2 : ℕ := 8 * B + 8 * k + 16
  let x2 : ℕ := 4 * B + 2 * k + 10
  let y2 : ℕ := 4 * B + 6 * k + 6
  let x9 : ℕ := 4 * B + 2 * k + 9
  let y9 : ℕ := 4 * B + 6 * k + 7
  let W : ℕ := 4 * B
  let H : ℕ := 4 * k
  (9, [
    (0, -((L2 : ℤ) : ℚ)),
    (((L2 : ℤ) : ℚ), 0),
    (((x2 : ℤ) : ℚ), ((y2 : ℤ) : ℚ)),
    (4, ((H : ℤ) : ℚ)),
    (((W : ℤ) : ℚ), ((H : ℤ) : ℚ)),
    (((W : ℤ) : ℚ), 0),
    (0, 0),
    (0, ((H : ℤ) : ℚ)),
    (2, ((H : ℤ) : ℚ)),
    (((x9 : ℤ) : ℚ), ((y9 : ℤ) : ℚ)),
    (0, ((L2 : ℤ) : ℚ)),
    (-((L2 : ℤ) : ℚ), 0)
  ])

/-- Raw construction of a rectangle piece from `a_i`. -/
private def rawThreePartRect (ai : ℕ) : RawRatPoly :=
  let w : ℕ := 4 * ai
  (1, [(0, 0), (((w : ℤ) : ℚ), 0), (((w : ℤ) : ℚ), 4), (0, 4)])

/-- Raw construction of `threePartitionToConn` from `(k, B, a_list)`. -/
private def rawThreePartToConn (r : RawThreePart) : RawConn :=
  (3 * r.1.1 + 1, rawThreePartFrame r.1.1 r.1.2 :: r.2.map rawThreePartRect)

private lemma encRatSimplePolygon_frame (inst : ThreePartitionInstance) :
    encRatSimplePolygon (threePartitionFramePoly inst) =
      encRawRatPoly (rawThreePartFrame inst.k inst.B) := by
  unfold encRatSimplePolygon encRawRatPoly rawThreePartFrame threePartitionFramePoly
  dsimp only
  congr 1
  have hfin : List.finRange 12 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
       ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩] := by decide
  rw [hfin]
  simp only [encList, encRawRatPt, threePartitionFrameVertsZMod]
  have hcast : ∀ (n : ℕ), ((n : ℤ) : ℚ) = (n : ℚ) := fun n => by norm_cast
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, hcast]
  rfl

private lemma encRatSimplePolygon_rect (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) :
    encRatSimplePolygon (threePartitionRectPoly inst i) =
      encRawRatPoly (rawThreePartRect (inst.a i)) := by
  unfold encRatSimplePolygon encRawRatPoly rawThreePartRect threePartitionRectPoly
  dsimp only
  congr 1
  have hfin : List.finRange 4 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by decide
  rw [hfin]
  simp only [encList, encRawRatPt, threePartitionRectVertsZMod]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  rfl

private lemma encodeConn_threePartitionToConn_eq_raw (inst : ThreePartitionInstance) :
    encodeConn (threePartitionToConn inst) =
      encRawConn (rawThreePartToConn (threePartToRaw inst)) := by
  unfold encodeConn encRawConn rawThreePartToConn threePartToRaw encFinFun
  dsimp only [threePartitionToConn]
  congr 1
  have hlist : List.ofFn (fun i : Fin (3 * inst.k + 1) =>
      if h : i.1 = 0 then threePartitionFramePoly inst
      else threePartitionRectPoly inst ⟨i.1 - 1, by omega⟩) =
    threePartitionFramePoly inst ::
      List.ofFn (fun i : Fin (3 * inst.k) => threePartitionRectPoly inst i) := by
    rw [List.ofFn_succ]
    simp
  rw [hlist]
  simp only [encList, encRatSimplePolygon_frame]
  congr 1
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
  congr 1
  exact encList_map_congr encRatSimplePolygon encRawRatPoly
    (fun i => threePartitionRectPoly inst i)
    (fun i => rawThreePartRect (inst.a i))
    (fun i => encRatSimplePolygon_rect inst i)
    (List.finRange (3 * inst.k))

private lemma polyTM_natToRat : PolyTM encNat encRat (fun n : ℕ => ((n : ℤ) : ℚ)) :=
  PolyTM.comp PolyTM.intOfNat PolyTM.ratOfInt

private lemma polyTM_negNatToRat : PolyTM encNat encRat (fun n : ℕ => -((n : ℤ) : ℚ)) :=
  PolyTM.comp polyTM_natToRat PolyTM.ratNeg

private lemma polyTM_rawRatPt {α : Type} {ea : α → List Bool} {f g : α → ℚ}
    (hf : PolyTM ea encRat f) (hg : PolyTM ea encRat g) :
    PolyTM ea encRawRatPt (fun x => (f x, g x)) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hf hg)

private lemma polyTM_listOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {fs : List (α → β)} (hfs : ∀ f ∈ fs, PolyTM ea eb f) :
    PolyTM ea (encList eb) (fun x => fs.map (fun f => f x)) := by
  induction fs with
  | nil =>
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.const ea (encList eb) [])
  | cons f rest ih =>
    have hf := hfs f List.mem_cons_self
    have hr := ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hf hr) (PolyTM.listCons eb))

private lemma polyTM_natScale {α : Type} {ea : α → List Bool} (c : ℕ) {f : α → ℕ}
    (hf : PolyTM ea encNat f) : PolyTM ea encNat (fun x => c * f x) := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.const ea encNat c) hf) PolyTM.natMul
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma polyTM_natAddC {α : Type} {ea : α → List Bool} {f : α → ℕ} (c : ℕ)
    (hf : PolyTM ea encNat f) : PolyTM ea encNat (fun x => f x + c) := by
  have h := PolyTM.comp (PolyTM.pair hf (PolyTM.const ea encNat c)) PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma polyTM_natAdd2 {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x + g x) := by
  have h := PolyTM.comp (PolyTM.pair hf hg) PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma polyTM_rawThreePartFrame :
    PolyTM (encProd encNat encNat) encRawRatPoly (fun p => rawThreePartFrame p.1 p.2) := by
  have hk : PolyTM (encProd encNat encNat) encNat Prod.fst := PolyTM.fst
  have hB : PolyTM (encProd encNat encNat) encNat Prod.snd := PolyTM.snd
  have hL2 : PolyTM (encProd encNat encNat) encNat (fun p => 8 * p.2 + 8 * p.1 + 16) :=
    polyTM_natAddC 16 (polyTM_natAdd2 (polyTM_natScale 8 hB) (polyTM_natScale 8 hk))
  have hx2 : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.2 + 2 * p.1 + 10) :=
    polyTM_natAddC 10 (polyTM_natAdd2 (polyTM_natScale 4 hB) (polyTM_natScale 2 hk))
  have hy2 : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.2 + 6 * p.1 + 6) :=
    polyTM_natAddC 6 (polyTM_natAdd2 (polyTM_natScale 4 hB) (polyTM_natScale 6 hk))
  have hx9 : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.2 + 2 * p.1 + 9) :=
    polyTM_natAddC 9 (polyTM_natAdd2 (polyTM_natScale 4 hB) (polyTM_natScale 2 hk))
  have hy9 : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.2 + 6 * p.1 + 7) :=
    polyTM_natAddC 7 (polyTM_natAdd2 (polyTM_natScale 4 hB) (polyTM_natScale 6 hk))
  have hW : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.2) := polyTM_natScale 4 hB
  have hH : PolyTM (encProd encNat encNat) encNat (fun p => 4 * p.1) := polyTM_natScale 4 hk
  have h0 : PolyTM (encProd encNat encNat) encRat (fun _ => (0 : ℚ)) := PolyTM.const _ encRat 0
  have h2 : PolyTM (encProd encNat encNat) encRat (fun _ => (2 : ℚ)) := PolyTM.const _ encRat 2
  have h4 : PolyTM (encProd encNat encNat) encRat (fun _ => (4 : ℚ)) := PolyTM.const _ encRat 4
  have hL2q := PolyTM.comp hL2 polyTM_natToRat
  have hL2n := PolyTM.comp hL2 polyTM_negNatToRat
  have hx2q := PolyTM.comp hx2 polyTM_natToRat
  have hy2q := PolyTM.comp hy2 polyTM_natToRat
  have hx9q := PolyTM.comp hx9 polyTM_natToRat
  have hy9q := PolyTM.comp hy9 polyTM_natToRat
  have hWq := PolyTM.comp hW polyTM_natToRat
  have hHq := PolyTM.comp hH polyTM_natToRat
  have hpts : PolyTM (encProd encNat encNat) (encList encRawRatPt)
      (fun p => (rawThreePartFrame p.1 p.2).2) := by
    let fs : List ((ℕ × ℕ) → RawRatPt) := [
      fun p => (0, -(((8 * p.2 + 8 * p.1 + 16 : ℕ) : ℤ) : ℚ)),
      fun p => ((((8 * p.2 + 8 * p.1 + 16 : ℕ) : ℤ) : ℚ), 0),
      fun p => ((((4 * p.2 + 2 * p.1 + 10 : ℕ) : ℤ) : ℚ), (((4 * p.2 + 6 * p.1 + 6 : ℕ) : ℤ) : ℚ)),
      fun p => (4, (((4 * p.1 : ℕ) : ℤ) : ℚ)),
      fun p => ((((4 * p.2 : ℕ) : ℤ) : ℚ), (((4 * p.1 : ℕ) : ℤ) : ℚ)),
      fun p => ((((4 * p.2 : ℕ) : ℤ) : ℚ), 0),
      fun _ => (0, 0),
      fun p => (0, (((4 * p.1 : ℕ) : ℤ) : ℚ)),
      fun p => (2, (((4 * p.1 : ℕ) : ℤ) : ℚ)),
      fun p => ((((4 * p.2 + 2 * p.1 + 9 : ℕ) : ℤ) : ℚ), (((4 * p.2 + 6 * p.1 + 7 : ℕ) : ℤ) : ℚ)),
      fun p => (0, (((8 * p.2 + 8 * p.1 + 16 : ℕ) : ℤ) : ℚ)),
      fun p => (-(((8 * p.2 + 8 * p.1 + 16 : ℕ) : ℤ) : ℚ), 0)
    ]
    have hfs : ∀ f ∈ fs, PolyTM (encProd encNat encNat) encRawRatPt f := by
      intro f hf
      simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact polyTM_rawRatPt h0 hL2n
      · exact polyTM_rawRatPt hL2q h0
      · exact polyTM_rawRatPt hx2q hy2q
      · exact polyTM_rawRatPt h4 hHq
      · exact polyTM_rawRatPt hWq hHq
      · exact polyTM_rawRatPt hWq h0
      · exact polyTM_rawRatPt h0 h0
      · exact polyTM_rawRatPt h0 hHq
      · exact polyTM_rawRatPt h2 hHq
      · exact polyTM_rawRatPt hx9q hy9q
      · exact polyTM_rawRatPt h0 hL2q
      · exact polyTM_rawRatPt hL2n h0
    exact PolyTM.of_eq (fun _ => rfl) (polyTM_listOf hfs)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.const _ encNat 9) hpts)

private lemma polyTM_rawThreePartRect :
    PolyTM encUnary encRawRatPoly rawThreePartRect := by
  have ha : PolyTM encUnary encNat _root_.id := PolyTM.unaryToNat
  have hw : PolyTM encUnary encNat (fun a => 4 * a) := polyTM_natScale 4 ha
  have hwq := PolyTM.comp hw polyTM_natToRat
  have h0 : PolyTM encUnary encRat (fun _ => (0 : ℚ)) := PolyTM.const _ encRat 0
  have h4 : PolyTM encUnary encRat (fun _ => (4 : ℚ)) := PolyTM.const _ encRat 4
  have hpts : PolyTM encUnary (encList encRawRatPt) (fun a => (rawThreePartRect a).2) := by
    let fs : List (ℕ → RawRatPt) := [
      fun _ => (0, 0),
      fun a => ((((4 * a : ℕ) : ℤ) : ℚ), 0),
      fun a => ((((4 * a : ℕ) : ℤ) : ℚ), 4),
      fun _ => (0, 4)
    ]
    have hfs : ∀ f ∈ fs, PolyTM encUnary encRawRatPt f := by
      intro f hf
      simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact polyTM_rawRatPt h0 h0
      · exact polyTM_rawRatPt hwq h0
      · exact polyTM_rawRatPt hwq h4
      · exact polyTM_rawRatPt h0 h4
    exact PolyTM.of_eq (fun _ => rfl) (polyTM_listOf hfs)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.const _ encNat 1) hpts)

private lemma polyTM_rawThreePartToConn :
    PolyTM encRawThreePart encRawConn rawThreePartToConn := by
  have hsplit_kb : HasPolySplitter (fun p : ℕ × ℕ => encUnary p.1 ++ encUnary p.2) :=
    splitEncUnary.append splitEncUnary
  have hkb : PolyTM encRawThreePart (fun p : ℕ × ℕ => encUnary p.1 ++ encUnary p.2) Prod.fst :=
    hsplit_kb.fst_concat
  have has : PolyTM encRawThreePart (encList encUnary) Prod.snd :=
    hsplit_kb.snd_concat
  have hk_u : PolyTM (fun p : ℕ × ℕ => encUnary p.1 ++ encUnary p.2) encUnary Prod.fst :=
    splitEncUnary.fst_concat
  have hB_u : PolyTM (fun p : ℕ × ℕ => encUnary p.1 ++ encUnary p.2) encUnary Prod.snd :=
    splitEncUnary.snd_concat
  have hk : PolyTM encRawThreePart encNat (fun r => r.1.1) := by
    have h := PolyTM.comp (PolyTM.comp hkb hk_u) PolyTM.unaryToNat
    exact PolyTM.of_eq (fun _ => rfl) h
  have hB : PolyTM encRawThreePart encNat (fun r => r.1.2) := by
    have h := PolyTM.comp (PolyTM.comp hkb hB_u) PolyTM.unaryToNat
    exact PolyTM.of_eq (fun _ => rfl) h
  have hn : PolyTM encRawThreePart encNat (fun r => 3 * r.1.1 + 1) :=
    polyTM_natAddC 1 (polyTM_natScale 3 hk)
  have hframe : PolyTM encRawThreePart encRawRatPoly (fun r => rawThreePartFrame r.1.1 r.1.2) := by
    have h := PolyTM.comp (PolyTM.pair hk hB) polyTM_rawThreePartFrame
    exact PolyTM.of_eq (fun _ => rfl) h
  have hrects : PolyTM encRawThreePart (encList encRawRatPoly) (fun r => r.2.map rawThreePartRect) := by
    have hf := PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encUnary))
      polyTM_rawThreePartRect
    have hmap := PolyTM.listMap (ea := fun _ : Unit => ([] : List Bool))
      (encA := encUnary) (encB := encRawRatPoly)
      (f := fun _ a => rawThreePartRect a) splitEncUnary
      (PolyTM.of_eq (fun _ => rfl) hf)
    have hp : PolyTM encRawThreePart
        (encProd (fun _ : Unit => ([] : List Bool)) (encList encUnary))
        (fun r => ((), r.2)) :=
      PolyTM.pair (PolyTM.const encRawThreePart (fun _ : Unit => ([] : List Bool)) ()) has
    have hc := PolyTM.comp hp hmap
    exact PolyTM.of_eq (fun _ => rfl) hc
  have hpieces : PolyTM encRawThreePart (encList encRawRatPoly)
      (fun r => rawThreePartFrame r.1.1 r.1.2 :: r.2.map rawThreePartRect) :=
    PolyTM.comp (PolyTM.pair hframe hrects) (PolyTM.listCons encRawRatPoly)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hn hpieces)

/-- **Theorem 21 (Part 2 — Strong `NP`-hardness in `TM2ComputableInPolyTime`)**:
Polynomial-time Turing-machine reduction from unary `3-Partition` to translations-only `CONN`. -/
noncomputable def threePartition_le_conn_translations_tm :
    PolyTimeTMReduction encodeThreePartitionUnary encodeConn
      ThreePartition.Accepted CONN.TranslationAccepted where
  map := threePartitionToConn
  correct inst := (threePartitionToConn_accepted_iff inst).symm
  polyTime :=
    let m := Classical.choice polyTM_rawThreePartToConn
    { toTM2ComputableAux := m.toTM2ComputableAux
      time := m.time
      outputsFun := fun inst => by
        rw [encodeThreePartitionUnary_eq_raw, encodeConn_threePartitionToConn_eq_raw]
        exact m.outputsFun (threePartToRaw inst) }


end ConnLean
