import ConnLean.Variants.Spec

/-!
# Elementary Boundary Subdivision and Polygon-Union Characterization

For a finite nonempty family `P : Fin n → SimplePolygon` (`1 ≤ n`) with pairwise disjoint
open interiors, write `U := ⋃ i : Fin n, (P i).polyRegion`. This file establishes:

1. `simplePolygon_of_frontier_eq_carrier`: if `frontier U = S.carrier` for a `SimplePolygon S`,
   then `U = S.polyRegion` and `interior U = S.polyInt`.
2. Elementary boundary subdivision (`OnSomeEdge`, `ElemCount`): partitioning polygon edges at
   `Vset P := ⋃ i, (P i).vertices`, showing `ElemCount P a b ≤ 2`, classifying `ElemCount = 2`
   (open segment in `interior U`) and `ElemCount = 1` (segment in `frontier U`), and proving
   `frontier U = {x | ∃ a b, ElemCount P a b = 1 ∧ x ∈ segment ℝ a b}` (no isolated vertices).
3. `exists_simplePolygon_iff_exposed_cycle`: `U` is a `SimplePolygon`'s closed region iff the
   exposed elementary segments form a single simple cycle `IsExposedCycle`.
4. `exists_simplePolygon_iff_holeFree`, `connHoleFree_iff_connSimple`,
   `connHoleFreeRefl_iff_connSimpleRefl`: topological hole-free equivalence.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## 1. Identifying a Simple Polygon from its Frontier -/

section UnionTopology

lemma isClosed_iUnion_polyRegion {n : ℕ} (P : Fin n → SimplePolygon) :
    IsClosed (⋃ i : Fin n, (P i).polyRegion) :=
  isClosed_iUnion_of_finite fun i => (P i).isClosed_polyRegion

lemma isBounded_iUnion_polyRegion {n : ℕ} (P : Fin n → SimplePolygon) :
    IsBounded (⋃ i : Fin n, (P i).polyRegion) :=
  isBounded_iUnion.2 fun i => (P i).isBounded_polyRegion

lemma iUnion_polyRegion_eq_closure_interior {n : ℕ} (P : Fin n → SimplePolygon) :
    (⋃ i : Fin n, (P i).polyRegion) = closure (interior (⋃ i : Fin n, (P i).polyRegion)) := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  apply Set.Subset.antisymm
  · rw [Set.iUnion_subset_iff]
    intro i
    have hsub : (P i).polyInt ⊆ interior U :=
      interior_maximal ((P i).polyInt_subset_polyRegion.trans (Set.subset_iUnion (fun k => (P k).polyRegion) i))
        (P i).isOpen_polyInt
    exact closure_mono hsub
  · exact closure_minimal interior_subset (isClosed_iUnion_polyRegion P)

lemma nonempty_interior_iUnion_polyRegion {n : ℕ} (hn : 1 ≤ n) (P : Fin n → SimplePolygon) :
    (interior (⋃ i : Fin n, (P i).polyRegion)).Nonempty := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  exact (P i₀).nonempty_polyInt.mono
    (interior_maximal ((P i₀).polyInt_subset_polyRegion.trans (Set.subset_iUnion (fun k => (P k).polyRegion) i₀))
      (P i₀).isOpen_polyInt)

lemma not_isBounded_univ_plane : ¬ IsBounded (Set.univ : Set Plane) := by
  intro h
  rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)] at h
  obtain ⟨R, hR⟩ := h
  have hp : Plane.mk (max R 0 + 1) 0 ∈ closedBall (0 : Plane) R := hR (Set.mem_univ _)
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hp
  have hsum : ∑ i : Fin 2, ‖Plane.mk (max R 0 + 1) 0 i‖ ^ 2 = (max R 0 + 1) ^ 2 := by
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_sq (by linarith [le_max_right R 0])] at hp
  linarith [le_max_left R 0]

lemma not_isBounded_compl_of_isBounded {S : Set Plane} (hS : IsBounded S) : ¬ IsBounded Sᶜ := by
  intro hSc
  have huniv : (Set.univ : Set Plane) = S ∪ Sᶜ := (Set.union_compl_self S).symm
  exact not_isBounded_univ_plane (huniv ▸ hS.union hSc)

/-- If the frontier of `U := ⋃ i, (P i).polyRegion` equals the carrier of a `SimplePolygon S`,
then `U = S.polyRegion` and `interior U = S.polyInt`. -/
theorem simplePolygon_of_frontier_eq_carrier {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SimplePolygon) (S : SimplePolygon)
    (hfr : frontier (⋃ i : Fin n, (P i).polyRegion) = S.carrier) :
    (⋃ i : Fin n, (P i).polyRegion) = S.polyRegion ∧
    interior (⋃ i : Fin n, (P i).polyRegion) = S.polyInt := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  have hU_closed : IsClosed U := isClosed_iUnion_polyRegion P
  have hU_bdd : IsBounded U := isBounded_iUnion_polyRegion P
  have hU_ne : (interior U).Nonempty := nonempty_interior_iUnion_polyRegion hn P
  have hfr_eq : frontier U = U \ interior U := hU_closed.frontier_eq
  -- `outside S.carrier` is open, connected, unbounded, and disjoint from `frontier U = S.carrier`.
  have hout_sub : Schoenflies.outside S.carrier ⊆ interior U ∪ Uᶜ := by
    intro x hxout
    have hx_ncar : x ∉ S.carrier := by
      have hmem : x ∈ Schoenflies.inside S.carrier ∪ Schoenflies.outside S.carrier := Or.inr hxout
      rwa [Schoenflies.inside_union_outside] at hmem
    rw [← hfr, hfr_eq] at hx_ncar
    by_cases hxU : x ∈ U
    · exact Or.inl (by_contra fun hnot => hx_ncar ⟨hxU, hnot⟩)
    · exact Or.inr hxU
  have hout_disj_int : ¬ (Schoenflies.outside S.carrier ∩ interior U).Nonempty := by
    intro hmeet_int
    have hmeet_compl : (Schoenflies.outside S.carrier ∩ Uᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_U : Schoenflies.outside S.carrier ⊆ U := fun x hx => by
        by_contra hnx
        have : x ∈ Schoenflies.outside S.carrier ∩ Uᶜ := ⟨hx, hnx⟩
        rw [hempty] at this
        exact this
      exact S.poly.isSeparating_carrier.not_isBounded_outside (hU_bdd.subset hsub_U)
    obtain ⟨z, _, hzint, hznU⟩ :=
      S.poly.isSeparating_carrier.isConnected_outside.isPreconnected
        (interior U) Uᶜ isOpen_interior hU_closed.isOpen_compl hout_sub hmeet_int hmeet_compl
    exact hznU (interior_subset hzint)
  have hU_sub_S : U ⊆ S.polyRegion := by
    rw [← compl_compl S.polyRegion, S.compl_polyRegion_eq_outside]
    intro x hxU hxout
    have hx_ncar : x ∉ S.carrier := by
      have hmem : x ∈ Schoenflies.inside S.carrier ∪ Schoenflies.outside S.carrier := Or.inr hxout
      rwa [Schoenflies.inside_union_outside] at hmem
    rw [← hfr, hfr_eq] at hx_ncar
    have hxint : x ∈ interior U := by_contra fun hnot => hx_ncar ⟨hxU, hnot⟩
    exact hout_disj_int ⟨x, hxout, hxint⟩
  -- Next, `S.polyInt` is open, connected, and disjoint from `frontier U = S.carrier`.
  have hin_sub : S.polyInt ⊆ interior U ∪ Uᶜ := by
    intro x hxin
    have hx_ncar : x ∉ S.carrier := Set.disjoint_left.1 S.disjoint_polyInt_carrier hxin
    rw [← hfr, hfr_eq] at hx_ncar
    by_cases hxU : x ∈ U
    · exact Or.inl (by_contra fun hnot => hx_ncar ⟨hxU, hnot⟩)
    · exact Or.inr hxU
  have hin_meet_int : (S.polyInt ∩ interior U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hx₀_car : x₀ ∈ S.carrier := by
      have hx₀_reg : x₀ ∈ S.polyRegion := hU_sub_S (interior_subset hx₀)
      rw [S.polyRegion_eq_union] at hx₀_reg
      refine hx₀_reg.resolve_left fun h => ?_
      have : x₀ ∈ S.polyInt ∩ interior U := ⟨h, hx₀⟩
      rw [hempty] at this
      exact this
    have hint_sub_car : interior U ⊆ S.carrier := fun y hy => by
      have hy_reg : y ∈ S.polyRegion := hU_sub_S (interior_subset hy)
      rw [S.polyRegion_eq_union] at hy_reg
      refine hy_reg.resolve_left fun h => ?_
      have : y ∈ S.polyInt ∩ interior U := ⟨h, hy⟩
      rw [hempty] at this
      exact this
    have hx₀_cl : x₀ ∈ closure S.polyInt := by
      rw [← S.frontier_polyInt] at hx₀_car
      exact hx₀_car.1
    obtain ⟨y, hy_int, hy_polyInt⟩ := _root_.mem_closure_iff.1 hx₀_cl (interior U) isOpen_interior hx₀
    exact Set.disjoint_left.1 S.disjoint_polyInt_carrier hy_polyInt (hint_sub_car hy_int)
  have hS_sub_U : S.polyInt ⊆ U := by
    intro x hxin
    by_contra hnxU
    obtain ⟨z, _, hzint, hznU⟩ :=
      S.isConnected_polyInt.isPreconnected (interior U) Uᶜ isOpen_interior hU_closed.isOpen_compl
        hin_sub hin_meet_int ⟨x, hxin, hnxU⟩
    exact hznU (interior_subset hzint)
  have hU_eq : U = S.polyRegion := by
    apply Set.Subset.antisymm hU_sub_S
    change closure S.polyInt ⊆ U
    exact closure_minimal hS_sub_U hU_closed
  exact ⟨hU_eq, hU_eq ▸ S.interior_polyRegion_eq⟩

end UnionTopology

/-! ## 2. Elementary Boundary Subdivision -/

section ElemSubdivision

/-- The finite set of all vertices of polygons in `P`. -/
def Vset {n : ℕ} (P : Fin n → SimplePolygon) : Set Plane :=
  ⋃ i : Fin n, (P i).vertices

lemma finite_Vset {n : ℕ} (P : Fin n → SimplePolygon) : (Vset P).Finite :=
  Set.finite_iUnion fun i => (P i).finite_vertices

/-- `(a, b)` is an elementary sub-segment of edge `e` of `P i`: `a ≠ b`, both endpoints are
vertices of `P`, `segment ℝ a b ⊆ (P i).poly.edge e`, and `openSegment ℝ a b` contains no
vertex of `P`. -/
def OnSomeEdge {n : ℕ} (P : Fin n → SimplePolygon) (i : Fin n)
    (e : ZMod ((P i).m + 3)) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ Vset P ∧ b ∈ Vset P ∧
    segment ℝ a b ⊆ (P i).poly.edge e ∧ Disjoint (openSegment ℝ a b) (Vset P)

/-- `(a, b)` is an elementary boundary segment of `P` on some edge of some polygon in `P`. -/
def IsElemSeg {n : ℕ} (P : Fin n → SimplePolygon) (a b : Plane) : Prop :=
  ∃ (i : Fin n) (e : ZMod ((P i).m + 3)), OnSomeEdge P i e a b

lemma onSomeEdge_symm {n : ℕ} {P : Fin n → SimplePolygon} {i : Fin n}
    {e : ZMod ((P i).m + 3)} {a b : Plane}
    (h : OnSomeEdge P i e a b) : OnSomeEdge P i e b a :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [segment_symm]; exact h.2.2.2.1,
    by rw [openSegment_symm]; exact h.2.2.2.2⟩

lemma onSomeEdge_edge_unique {n : ℕ} {P : Fin n → SimplePolygon} {i : Fin n}
    {e₁ e₂ : ZMod ((P i).m + 3)} {a b : Plane}
    (h₁ : OnSomeEdge P i e₁ a b) (h₂ : OnSomeEdge P i e₂ a b) : e₁ = e₂ := by
  by_contra hne
  have hinf : (segment ℝ a b).Infinite := infinite_segment_of_ne h₁.1
  have hinter : segment ℝ a b ⊆ {(P i).poly.vertex e₁, (P i).poly.vertex (e₁ + 1)} := by
    intro x hx
    exact (P i).poly.edges_meet e₁ e₂ hne ⟨h₁.2.2.2.1 hx, h₂.2.2.2.1 hx⟩
  exact hinf (((Set.toFinite _).subset hinter))

/-- The finite set of polygon indices `i` containing `(a, b)` as an elementary sub-segment. -/
noncomputable def elemFinset {n : ℕ} (P : Fin n → SimplePolygon) (a b : Plane) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n => ∃ e : ZMod ((P i).m + 3), OnSomeEdge P i e a b)

lemma mem_elemFinset {n : ℕ} {P : Fin n → SimplePolygon} {a b : Plane} {i : Fin n} :
    i ∈ elemFinset P a b ↔ ∃ e : ZMod ((P i).m + 3), OnSomeEdge P i e a b := by
  classical
  simp [elemFinset]

/-- Number of polygons `P i` containing `(a, b)` as an elementary sub-segment on some edge. -/
noncomputable def ElemCount {n : ℕ} (P : Fin n → SimplePolygon) (a b : Plane) : ℕ :=
  (elemFinset P a b).card

lemma elemCount_symm {n : ℕ} (P : Fin n → SimplePolygon) (a b : Plane) :
    ElemCount P a b = ElemCount P b a := by
  simp only [ElemCount]
  congr 1
  ext i
  simp only [mem_elemFinset]
  exact ⟨fun ⟨e, he⟩ => ⟨e, onSomeEdge_symm he⟩, fun ⟨e, he⟩ => ⟨e, onSomeEdge_symm he⟩⟩

lemma onSomeEdge_param {n : ℕ} {P : Fin n → SimplePolygon} {i : Fin n}
    {e : ZMod ((P i).m + 3)} {a b : Plane} (h : OnSomeEdge P i e a b) :
    ∃ ca cb : ℝ, 0 ≤ ca ∧ ca ≤ (P i).poly.len e ∧ 0 ≤ cb ∧ cb ≤ (P i).poly.len e ∧
      ca ≠ cb ∧ a = (P i).poly.pt e ca ∧ b = (P i).poly.pt e cb := by
  obtain ⟨ca, hca, ha⟩ := ClosedPolygon.mem_edge_iff.1 (h.2.2.2.1 (left_mem_segment ℝ a b))
  obtain ⟨cb, hcb, hb⟩ := ClosedPolygon.mem_edge_iff.1 (h.2.2.2.1 (right_mem_segment ℝ a b))
  exact ⟨ca, cb, hca.1, hca.2, hcb.1, hcb.2, fun heq => h.1 (by rw [ha, hb, heq]), ha, hb⟩

/-- Every edge `(P i).poly.edge e` is covered by elementary segments `segment ℝ a b` satisfying
`OnSomeEdge P i e a b`. -/
theorem edge_eq_union_onSomeEdge {n : ℕ} (P : Fin n → SimplePolygon) (i : Fin n)
    (e : ZMod ((P i).m + 3)) :
    (P i).poly.edge e = {x | ∃ a b, OnSomeEdge P i e a b ∧ x ∈ segment ℝ a b} := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    rw [ClosedPolygon.mem_edge_iff] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    classical
    let S_t : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ (P i).poly.len e ∧ (P i).poly.pt e s ∈ Vset P}
    have hS_fin : S_t.Finite := by
      refine ((finite_Vset P).preimage ?_).subset (fun s hs => hs.2.2)
      intro x₁ _ x₂ _ h
      exact pt_injective (P i).poly e h
    let T : Finset ℝ := hS_fin.toFinset
    have h0_mem : (0 : ℝ) ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨le_rfl, ClosedPolygon.len_pos.le, Set.mem_iUnion.2 ⟨i, e, ?_⟩⟩
      exact ClosedPolygon.pt_zero.symm
    have hlen_mem : (P i).poly.len e ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨ClosedPolygon.len_pos.le, le_rfl, Set.mem_iUnion.2 ⟨i, e + 1, ?_⟩⟩
      exact ClosedPolygon.pt_len.symm
    have hlen_pos : 0 < (P i).poly.len e := ClosedPolygon.len_pos
    have hpair : ∃ ta tb : ℝ, ta ∈ T ∧ tb ∈ T ∧ ta < tb ∧ ta ≤ t ∧ t ≤ tb ∧
        ∀ s ∈ T, ¬ (ta < s ∧ s < tb) := by
      by_cases ht_lt : t < (P i).poly.len e
      · let T_le := T.filter (· ≤ t)
        let T_gt := T.filter (t < ·)
        have hTle_ne : T_le.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0_mem, ht0⟩⟩
        have hTgt_ne : T_gt.Nonempty := ⟨(P i).poly.len e, Finset.mem_filter.2 ⟨hlen_mem, ht_lt⟩⟩
        set ta := T_le.max' hTle_ne
        set tb := T_gt.min' hTgt_ne
        have hta_mem := Finset.mem_filter.1 (T_le.max'_mem hTle_ne)
        have htb_mem := Finset.mem_filter.1 (T_gt.min'_mem hTgt_ne)
        refine ⟨ta, tb, hta_mem.1, htb_mem.1, lt_of_le_of_lt hta_mem.2 htb_mem.2,
          hta_mem.2, htb_mem.2.le, fun s hs hbtw => ?_⟩
        rcases le_or_gt s t with hst | hst
        · have hle : s ≤ ta := T_le.le_max' s (Finset.mem_filter.2 ⟨hs, hst⟩)
          linarith [hbtw.1]
        · have hge : tb ≤ s := T_gt.min'_le s (Finset.mem_filter.2 ⟨hs, hst⟩)
          linarith [hbtw.2]
      · have ht_eq : t = (P i).poly.len e := le_antisymm ht1 (not_lt.1 ht_lt)
        let T_lt := T.filter (· < t)
        let T_ge := T.filter (t ≤ ·)
        have hTlt_ne : T_lt.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0_mem, ht_eq ▸ hlen_pos⟩⟩
        have hTge_ne : T_ge.Nonempty := ⟨(P i).poly.len e, Finset.mem_filter.2 ⟨hlen_mem, ht1⟩⟩
        set ta := T_lt.max' hTlt_ne
        set tb := T_ge.min' hTge_ne
        have hta_mem := Finset.mem_filter.1 (T_lt.max'_mem hTlt_ne)
        have htb_mem := Finset.mem_filter.1 (T_ge.min'_mem hTge_ne)
        refine ⟨ta, tb, hta_mem.1, htb_mem.1, lt_of_lt_of_le hta_mem.2 htb_mem.2,
          hta_mem.2.le, htb_mem.2, fun s hs hbtw => ?_⟩
        rcases lt_or_ge s t with hst | hst
        · have hle : s ≤ ta := T_lt.le_max' s (Finset.mem_filter.2 ⟨hs, hst⟩)
          linarith [hbtw.1]
        · have hge : tb ≤ s := T_ge.min'_le s (Finset.mem_filter.2 ⟨hs, hst⟩)
          linarith [hbtw.2]
    obtain ⟨ta, tb, htaT, htbT, htab, htat, httb, hgap⟩ := hpair
    rw [Set.Finite.mem_toFinset] at htaT htbT
    refine ⟨(P i).poly.pt e ta, (P i).poly.pt e tb, ?_, ?_⟩
    · refine ⟨fun heq => htab.ne (pt_injective (P i).poly e heq), htaT.2.2, htbT.2.2, ?_, ?_⟩
      · intro y hy
        rw [mem_segment_pt_iff (P i).poly e htab.le] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        exact ClosedPolygon.pt_mem_edge ⟨le_trans htaT.1 hs.1, le_trans hs.2 htbT.2.1⟩
      · rw [Set.disjoint_left]
        intro y hy hyV
        rw [mem_openSegment_pt_iff (P i).poly e htab] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        have hsT : s ∈ T := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨le_trans htaT.1 hs.1.le, le_trans hs.2.le htbT.2.1, hyV⟩
        exact hgap s hsT hs
    · rw [mem_segment_pt_iff (P i).poly e htab.le]
      exact ⟨t, ⟨htat, httb⟩, rfl⟩
  · rintro ⟨a, b, h, hx⟩
    exact h.2.2.2.1 hx

/-- Standardized local two-sided half-balls at an interior point `x ∈ openSegment ℝ a b` of an
elementary edge segment `OnSomeEdge P i e a b`, expressed with `u := Plane.dir (b - a)`. -/
lemma local_half_balls_of_onSomeEdge {n : ℕ} {P : Fin n → SimplePolygon} {i : Fin n}
    {e : ZMod ((P i).m + 3)} {a b : Plane} (h : OnSomeEdge P i e a b)
    {x : Plane} (hx : x ∈ openSegment ℝ a b) :
    ∃ r > 0,
      let u := Plane.dir (b - a)
      let Hpos := ball x r ∩ {y | 0 < det u (y - x)}
      let Hneg := ball x r ∩ {y | det u (y - x) < 0}
      (ball x r ∩ (P i).carrier ⊆ (P i).poly.edge e) ∧
      (∀ y ∈ ball x r, det u (y - x) = 0 → y ∈ (P i).poly.edge e) ∧
      ((Hpos ⊆ (P i).polyInt ∧ Hneg ⊆ Schoenflies.outside (P i).carrier) ∨
       (Hneg ⊆ (P i).polyInt ∧ Hpos ⊆ Schoenflies.outside (P i).carrier)) := by
  obtain ⟨ca, cb, hca0, hca1, hcb0, hcb1, hcab_ne, ha, hb⟩ := onSomeEdge_param h
  have hx_param : ∃ c : ℝ, 0 < c ∧ c < (P i).poly.len e ∧ x = (P i).poly.pt e c := by
    rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
    · rw [ha, hb, mem_openSegment_pt_iff (P i).poly e hlt] at hx
      obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := hx
      exact ⟨c, lt_of_le_of_lt hca0 hc1, lt_of_lt_of_le hc2 hcb1, rfl⟩
    · rw [openSegment_symm, ha, hb, mem_openSegment_pt_iff (P i).poly e hgt] at hx
      obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := hx
      exact ⟨c, lt_of_le_of_lt hcb0 hc1, lt_of_lt_of_le hc2 hca1, rfl⟩
  obtain ⟨c, hc0, hc1, rfl⟩ := hx_param
  obtain ⟨r, hr, hcar_sub, hzero, hside⟩ := ClosedPolygon.local_half_balls (P i).poly e hc0 hc1
  set u := Plane.dir (b - a)
  set tang := (P i).poly.tang e
  have hba_ne : b - a ≠ 0 := sub_ne_zero.2 h.1.symm
  have hu_dir : Plane.IsDirection u := isDirection_dir hba_ne
  have htang_dir : Plane.IsDirection tang := ClosedPolygon.isDirection_tang
  have hba_eq : b - a = (cb - ca) • tang := by
    rw [ha, hb]
    simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero, tang]
    module
  have hu_rel : u = tang ∨ u = -tang := by
    have hu_eq : u = (‖b - a‖⁻¹ * (cb - ca)) • tang := by
      simp only [u, dir, hba_eq, smul_smul]
    have hnorm : |‖b - a‖⁻¹ * (cb - ca)| = 1 := by
      have := hu_dir.norm
      rwa [hu_eq, norm_smul, Real.norm_eq_abs, htang_dir.norm, mul_one] at this
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hnorm with hs | hs
    · left; rw [hu_eq, hs, one_smul]
    · right; rw [hu_eq, hs]; module
  have hca_eq : ∀ y : Plane,
      coordAcross ((P i).poly.vertex e) tang y = det tang (y - (P i).poly.pt e c) := by
    intro y
    have hsub : (P i).poly.pt e c - (P i).poly.vertex e = c • tang := ClosedPolygon.pt_sub_vertex
    rw [coordAcross, show y - (P i).poly.vertex e = (y - (P i).poly.pt e c) + c • tang by
      rw [← hsub]; abel, det_add_right, det_smul_right, det_self, mul_zero, add_zero]
  refine ⟨r, hr, hcar_sub, ?_, ?_⟩
  · intro y hyb hdet0
    apply hzero y hyb
    rw [hca_eq]
    rcases hu_rel with hu_eq | hu_neg
    · rwa [← hu_eq]
    · have h1 : tang = -u := by rw [hu_neg]; simp
      rw [h1, show det (-u) (y - (P i).poly.pt e c) = -det u (y - (P i).poly.pt e c) by
        simp [det]; ring, hdet0, neg_zero]
  · set Hpos := ball ((P i).poly.pt e c) r ∩ {y | 0 < det u (y - (P i).poly.pt e c)}
    set Hneg := ball ((P i).poly.pt e c) r ∩ {y | det u (y - (P i).poly.pt e c) < 0}
    rcases hu_rel with hu_eq | hu_neg
    · rcases hside with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · left; refine ⟨fun y hy => hp ⟨hy.1, ?_⟩, fun y hy => hn ⟨hy.1, ?_⟩⟩
        · rw [mem_setOf_eq, hca_eq, ← hu_eq]; exact hy.2
        · rw [mem_setOf_eq, hca_eq, ← hu_eq]; exact hy.2
      · right; refine ⟨fun y hy => hn ⟨hy.1, ?_⟩, fun y hy => hp ⟨hy.1, ?_⟩⟩
        · rw [mem_setOf_eq, hca_eq, ← hu_eq]; exact hy.2
        · rw [mem_setOf_eq, hca_eq, ← hu_eq]; exact hy.2
    · have hdet_flip : ∀ y : Plane,
          det tang (y - (P i).poly.pt e c) = -det u (y - (P i).poly.pt e c) := by
        intro y
        have h1 : tang = -u := by rw [hu_neg]; simp
        rw [h1]; simp [det]; ring
      rcases hside with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · right; refine ⟨fun y hy => hp ⟨hy.1, ?_⟩, fun y hy => hn ⟨hy.1, ?_⟩⟩
        · rw [mem_setOf_eq, hca_eq, hdet_flip]; linarith [show det u (y - (P i).poly.pt e c) < 0 from hy.2]
        · rw [mem_setOf_eq, hca_eq, hdet_flip]; linarith [show 0 < det u (y - (P i).poly.pt e c) from hy.2]
      · left; refine ⟨fun y hy => hn ⟨hy.1, ?_⟩, fun y hy => hp ⟨hy.1, ?_⟩⟩
        · rw [mem_setOf_eq, hca_eq, hdet_flip]; linarith [show 0 < det u (y - (P i).poly.pt e c) from hy.2]
        · rw [mem_setOf_eq, hca_eq, hdet_flip]; linarith [show det u (y - (P i).poly.pt e c) < 0 from hy.2]

/-- Two elementary sub-segments either coincide (up to swapping endpoints) or have disjoint
open segments. -/
theorem openSegment_eq_or_disjoint_of_onSomeEdge {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {i₁ i₂ : Fin n} {e₁ : ZMod ((P i₁).m + 3)} {e₂ : ZMod ((P i₂).m + 3)}
    {a b c d : Plane} (h₁ : OnSomeEdge P i₁ e₁ a b) (h₂ : OnSomeEdge P i₂ e₂ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  by_cases hdisj_seg : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)
  · exact Or.inr (Or.inr hdisj_seg)
  rw [Set.not_disjoint_iff] at hdisj_seg
  obtain ⟨x, hx₁, hx₂⟩ := hdisj_seg
  by_cases hdet : det (b - a) (d - c) = 0
  · -- Collinear case: parameterize both segments along `b - a`.
    have hba_ne : b - a ≠ 0 := sub_ne_zero.2 h₁.1.symm
    obtain ⟨k, hk⟩ := (det_eq_zero_iff_smul (b - a) (d - c) hba_ne).1 hdet
    rw [openSegment_eq_image' ℝ] at hx₁ hx₂
    obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, hx_eq₁⟩ := hx₁
    obtain ⟨s₀, ⟨hs₀0, hs₀1⟩, hx_eq₂⟩ := hx₂
    -- Since `x = c + s₀ • (d - c)` and `c = x - s₀ • (d - c)`, `c` and `d` lie on `a + ℝ • (b - a)`.
    have hc_line : ∃ tc : ℝ, c = a + tc • (b - a) := by
      refine ⟨t₀ - s₀ * k, ?_⟩
      have hx1 : x = a + t₀ • (b - a) := hx_eq₁.symm
      have hx2 : x = c + s₀ • (d - c) := hx_eq₂.symm
      have h1 : c = x - s₀ • (d - c) := by rw [hx2]; module
      rw [h1, hx1, hk]; module
    have hd_line : ∃ td : ℝ, d = a + td • (b - a) := by
      obtain ⟨tc, htc⟩ := hc_line
      refine ⟨tc + k, ?_⟩
      calc d = c + (d - c) := by abel
        _ = (a + tc • (b - a)) + k • (b - a) := by rw [hk, htc]
        _ = a + (tc + k) • (b - a) := by module
    obtain ⟨tc, htc⟩ := hc_line
    obtain ⟨td, htd⟩ := hd_line
    have hline_inj : ∀ r₁ r₂ : ℝ, a + r₁ • (b - a) = a + r₂ • (b - a) → r₁ = r₂ := by
      intro r₁ r₂ heq
      have hsub : (r₁ - r₂) • (b - a) = 0 := by
        have := congrArg (· - a) heq
        simp only [add_sub_cancel_left] at this
        rw [sub_smul, this, sub_self]
      rcases smul_eq_zero.1 hsub with h | h
      · linarith
      · exact absurd h hba_ne
    have htd_eq : td = tc + k := by
      apply hline_inj
      calc a + td • (b - a) = d := htd.symm
        _ = c + (d - c) := by abel
        _ = (a + tc • (b - a)) + k • (b - a) := by rw [hk, htc]
        _ = a + (tc + k) • (b - a) := by module
    have hts : t₀ = tc + s₀ * k := by
      apply hline_inj
      have hx1 : a + t₀ • (b - a) = x := hx_eq₁
      have hx2 : c + s₀ • (d - c) = x := hx_eq₂
      calc a + t₀ • (b - a) = x := hx1
        _ = c + s₀ • (d - c) := hx2.symm
        _ = (a + tc • (b - a)) + s₀ • (k • (b - a)) := by rw [hk, htc]
        _ = a + (tc + s₀ * k) • (b - a) := by module
    have htc_not : ¬ (0 < tc ∧ tc < 1) := by
      intro htc_in
      have hc_open : c ∈ openSegment ℝ a b := by
        rw [openSegment_eq_image' ℝ]; exact ⟨tc, htc_in, htc.symm⟩
      exact Set.disjoint_left.1 h₁.2.2.2.2 hc_open h₂.2.1
    have htd_not : ¬ (0 < td ∧ td < 1) := by
      intro htd_in
      have hd_open : d ∈ openSegment ℝ a b := by
        rw [openSegment_eq_image' ℝ]; exact ⟨td, htd_in, htd.symm⟩
      exact Set.disjoint_left.1 h₁.2.2.2.2 hd_open h₂.2.2.1
    have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      exact h₂.1 (sub_eq_zero.1 hk).symm
    have hdc_line : d - c = k • (b - a) := hk
    have h0_not : ¬ (min tc td < 0 ∧ 0 < max tc td) := by
      intro ⟨hmin, hmax⟩
      have ha_open : a ∈ openSegment ℝ c d := by
        rw [openSegment_eq_image' ℝ]
        rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
        · have h1 : td < 0 := by rw [min_eq_right (by linarith)] at hmin; exact hmin
          have h2 : 0 < tc := by rw [max_eq_left (by linarith)] at hmax; exact hmax
          refine ⟨tc / (-k), ⟨div_pos h2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          dsimp only
          have hmul : tc / (-k) * k = -tc := by field_simp [hk_ne]
          calc c + (tc / (-k)) • (d - c)
            _ = (a + tc • (b - a)) + (tc / (-k)) • (k • (b - a)) := by rw [hdc_line, htc]
            _ = a + (tc + tc / (-k) * k) • (b - a) := by module
            _ = a := by rw [hmul, add_neg_cancel, zero_smul, add_zero]
        · have h1 : tc < 0 := by rw [min_eq_left (by linarith)] at hmin; exact hmin
          have h2 : 0 < td := by rw [max_eq_right (by linarith)] at hmax; exact hmax
          refine ⟨-tc / k, ⟨div_pos (by linarith) hk_pos, (div_lt_one hk_pos).2 (by linarith)⟩, ?_⟩
          dsimp only
          have hmul : (-tc / k) * k = -tc := by field_simp [hk_pos.ne']
          calc c + (-tc / k) • (d - c)
            _ = (a + tc • (b - a)) + (-tc / k) • (k • (b - a)) := by rw [hdc_line, htc]
            _ = a + (tc + (-tc / k) * k) • (b - a) := by module
            _ = a := by rw [hmul, add_neg_cancel, zero_smul, add_zero]
      exact Set.disjoint_left.1 h₂.2.2.2.2 ha_open h₁.2.1
    have h1_not : ¬ (min tc td < 1 ∧ 1 < max tc td) := by
      intro ⟨hmin, hmax⟩
      have hb_open : b ∈ openSegment ℝ c d := by
        rw [openSegment_eq_image' ℝ]
        rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
        · have h1 : td < 1 := by rw [min_eq_right (by linarith)] at hmin; exact hmin
          have h2 : 1 < tc := by rw [max_eq_left (by linarith)] at hmax; exact hmax
          refine ⟨(tc - 1) / (-k),
            ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          dsimp only
          have hmul : (tc - 1) / (-k) * k = 1 - tc := by field_simp [hk_ne]; ring
          calc c + ((tc - 1) / (-k)) • (d - c)
            _ = (a + tc • (b - a)) + ((tc - 1) / (-k)) • (k • (b - a)) := by rw [hdc_line, htc]
            _ = a + (tc + (tc - 1) / (-k) * k) • (b - a) := by module
            _ = b := by rw [hmul]; module
        · have h1 : tc < 1 := by rw [min_eq_left (by linarith)] at hmin; exact hmin
          have h2 : 1 < td := by rw [max_eq_right (by linarith)] at hmax; exact hmax
          refine ⟨(1 - tc) / k, ⟨div_pos (by linarith) hk_pos, (div_lt_one hk_pos).2 (by linarith)⟩, ?_⟩
          dsimp only
          have hmul : (1 - tc) / k * k = 1 - tc := by field_simp [hk_pos.ne']
          calc c + ((1 - tc) / k) • (d - c)
            _ = (a + tc • (b - a)) + ((1 - tc) / k) • (k • (b - a)) := by rw [hdc_line, htc]
            _ = a + (tc + (1 - tc) / k * k) • (b - a) := by module
            _ = b := by rw [hmul]; module
      exact Set.disjoint_left.1 h₂.2.2.2.2 hb_open h₁.2.2.1
    have ht₀_btw : min tc td < t₀ ∧ t₀ < max tc td := by
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by nlinarith, by nlinarith⟩
    have hmin_eq : min tc td = 0 := by
      rcases lt_trichotomy (min tc td) 0 with h | h | h
      · exfalso; exact h0_not ⟨h, lt_trans ht₀0 ht₀_btw.2⟩
      · exact h
      · exfalso
        rcases min_cases tc td with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact htc_not ⟨hm ▸ h, hm ▸ lt_trans ht₀_btw.1 ht₀1⟩
        · exact htd_not ⟨hm ▸ h, hm ▸ lt_trans ht₀_btw.1 ht₀1⟩
    have hmax_eq : max tc td = 1 := by
      rcases lt_trichotomy (max tc td) 1 with h | h | h
      · exfalso
        rcases max_cases tc td with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact htc_not ⟨hm ▸ lt_trans ht₀0 ht₀_btw.2, hm ▸ h⟩
        · exact htd_not ⟨hm ▸ lt_trans ht₀0 ht₀_btw.2, hm ▸ h⟩
      · exact h
      · exfalso; exact h1_not ⟨lt_trans ht₀_btw.1 ht₀1, h⟩
    rcases le_or_gt tc td with hle | hgt
    · rw [min_eq_left hle] at hmin_eq
      rw [max_eq_right hle] at hmax_eq
      left; exact ⟨by rw [htc, hmin_eq, zero_smul, add_zero],
        by rw [htd, hmax_eq, one_smul, add_sub_cancel]⟩
    · rw [min_eq_right hgt.le] at hmin_eq
      rw [max_eq_left hgt.le] at hmax_eq
      right; left
      exact ⟨by rw [htd, hmin_eq, zero_smul, add_zero],
        by rw [htc, hmax_eq, one_smul, add_sub_cancel]⟩
  · -- Non-collinear case: two transverse half-balls at `x` intersect, contradicting `hdisj`.
    exfalso
    set u₁ := Plane.dir (b - a)
    set u₂ := Plane.dir (d - c)
    have hdet_u : det u₁ u₂ ≠ 0 := by
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := dir_eq_smul (sub_ne_zero.2 h₁.1.symm)
      obtain ⟨c₂, hc₂, hc₂_eq⟩ := dir_eq_smul (sub_ne_zero.2 h₂.1.symm)
      rw [show u₁ = c₁ • (b - a) from hc₁_eq, show u₂ = c₂ • (d - c) from hc₂_eq,
        det_smul_left, det_smul_right]
      exact mul_ne_zero hc₁.ne' (mul_ne_zero hc₂.ne' hdet)
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      have hx_e₁ : x ∈ (P i₁).poly.edge e₁ := h₁.2.2.2.1 (openSegment_subset_segment ℝ _ _ hx₁)
      have hx_e₂ : x ∈ (P i₁).poly.edge e₂ := h₂.2.2.2.1 (openSegment_subset_segment ℝ _ _ hx₂)
      by_cases he : e₁ = e₂
      · subst he
        obtain ⟨ca, cb, _, _, _, _, _, ha, hb⟩ := onSomeEdge_param h₁
        obtain ⟨cc, cd, _, _, _, _, _, hc, hd⟩ := onSomeEdge_param h₂
        have h1 : b - a = (cb - ca) • (P i₁).poly.tang e₁ := by
          rw [ha, hb]; simp [ClosedPolygon.pt, ClosedPolygon.off]; module
        have h2 : d - c = (cd - cc) • (P i₁).poly.tang e₁ := by
          rw [hc, hd]; simp [ClosedPolygon.pt, ClosedPolygon.off]; module
        apply hdet
        rw [h1, h2, det_smul_left, det_smul_right, det_self, mul_zero, mul_zero]
      · obtain ⟨r₁, hr₁, hcar₁, _, _⟩ := local_half_balls_of_onSomeEdge h₁ hx₁
        have hxe₂' : x ∈ (P i₁).carrier := ClosedPolygon.edge_subset_carrier hx_e₂
        -- Any edge `e₂ ≠ e₁` containing `x` forces `x` to be an endpoint of `e₁`, contradicting `ball x r₁ ∩ carrier ⊆ edge e₁`?
        -- Actually directly from `edges_meet`: `x` is a vertex of `P i₁`, contradicting `Disjoint (openSegment a b) (Vset P)`!
        have hm := (P i₁).poly.edges_meet e₁ e₂ he ⟨hx_e₁, hx_e₂⟩
        have hxV : x ∈ Vset P := by
          rcases hm with h | h <;> rw [h]
          · exact Set.mem_iUnion.2 ⟨i₁, e₁, rfl⟩
          · exact Set.mem_iUnion.2 ⟨i₁, e₁ + 1, rfl⟩
        exact Set.disjoint_left.1 h₁.2.2.2.2 hx₁ hxV
    obtain ⟨r₁, hr₁, _, _, hside₁⟩ := local_half_balls_of_onSomeEdge h₁ hx₁
    obtain ⟨r₂, hr₂, _, _, hside₂⟩ := local_half_balls_of_onSomeEdge h₂ hx₂
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsign₁ : ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
        (ball x r ∩ {y | 0 < s₁ * det u₁ (y - x)} ⊆ (P i₁).polyInt) := by
      rcases hside₁ with ⟨hp, _⟩ | ⟨hn, _⟩
      · exact ⟨1, Or.inl rfl, fun y ⟨hyb, hy⟩ => hp ⟨ball_subset_ball (min_le_left _ _) hyb, by simpa using hy⟩⟩
      · exact ⟨-1, Or.inr rfl, fun y ⟨hyb, hy⟩ => hn ⟨ball_subset_ball (min_le_left _ _) hyb, by
          dsimp only [mem_setOf_eq] at hy ⊢; linarith⟩⟩
    have hsign₂ : ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧
        (ball x r ∩ {y | 0 < s₂ * det u₂ (y - x)} ⊆ (P i₂).polyInt) := by
      rcases hside₂ with ⟨hp, _⟩ | ⟨hn, _⟩
      · exact ⟨1, Or.inl rfl, fun y ⟨hyb, hy⟩ => hp ⟨ball_subset_ball (min_le_right _ _) hyb, by simpa using hy⟩⟩
      · exact ⟨-1, Or.inr rfl, fun y ⟨hyb, hy⟩ => hn ⟨ball_subset_ball (min_le_right _ _) hyb, by
          dsimp only [mem_setOf_eq] at hy ⊢; linarith⟩⟩
    obtain ⟨s₁, hs₁, hsub₁⟩ := hsign₁
    obtain ⟨s₂, hs₂, hsub₂⟩ := hsign₂
    let w : Plane := (-(s₂ * det u₁ u₂)) • u₁ + (s₁ * det u₁ u₂) • u₂
    have hw₁ : s₁ * det u₁ w = (det u₁ u₂) ^ 2 := by
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      simp only [w, det_add_right, det_smul_right, det_self, mul_zero, zero_add]
      calc s₁ * (s₁ * det u₁ u₂ * det u₁ u₂) = (s₁ * s₁) * (det u₁ u₂) ^ 2 := by ring
        _ = (det u₁ u₂) ^ 2 := by rw [hs₁_sq, one_mul]
    have hw₂ : s₂ * det u₂ w = (det u₁ u₂) ^ 2 := by
      have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      simp only [w, det_add_right, det_smul_right, det_self, mul_zero, add_zero]
      rw [det_comm u₂ u₁]
      calc s₂ * (-(s₂ * det u₁ u₂) * -det u₁ u₂) = (s₂ * s₂) * (det u₁ u₂) ^ 2 := by ring
        _ = (det u₁ u₂) ^ 2 := by rw [hs₂_sq, one_mul]
    have hw_ne : w ≠ 0 := by
      intro h0
      have hsq : (det u₁ u₂) ^ 2 = 0 := by rw [← hw₁, h0]; simp [det]
      exact hdet_u (sq_eq_zero_iff.1 hsq)
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    set t := r / (2 * ‖w‖)
    have ht_pos : 0 < t := by positivity
    set y := x + t • w
    have hy_ball : y ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, show y - x = t • w by simp [y], norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos]
      have : t * ‖w‖ = r / 2 := by dsimp [t]; field_simp [hw_norm_pos.ne']
      linarith
    have hdet_pos : 0 < (det u₁ u₂) ^ 2 := sq_pos_iff.2 hdet_u
    have hy₁ : y ∈ (P i₁).polyInt := by
      refine hsub₁ ⟨hy_ball, ?_⟩
      rw [mem_setOf_eq, show y - x = t • w by simp [y], det_smul_right,
        show s₁ * (t * det u₁ w) = t * (s₁ * det u₁ w) by ring, hw₁]
      exact mul_pos ht_pos hdet_pos
    have hy₂ : y ∈ (P i₂).polyInt := by
      refine hsub₂ ⟨hy_ball, ?_⟩
      rw [mem_setOf_eq, show y - x = t • w by simp [y], det_smul_right,
        show s₂ * (t * det u₂ w) = t * (s₂ * det u₂ w) by ring, hw₂]
      exact mul_pos ht_pos hdet_pos
    exact Set.disjoint_left.1 (hdisj i₁ i₂ hi_ne) hy₁ hy₂

/-- At most 2 polygons in an interior-disjoint family can share an elementary segment. -/
theorem elemCount_le_two {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    (a b : Plane) : ElemCount P a b ≤ 2 := by
  set F := elemFinset P a b
  change F.card ≤ 2
  by_contra hgt
  have hF_gt : 2 < F.card := Nat.lt_of_not_le hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :
      ∃ i₁ ∈ F, ∃ i₂ ∈ F, ∃ i₃ ∈ F, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
    have hF1 : 2 ≤ (F.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
    obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.1 (by omega : 0 < (F.erase i₁).card)
    have hi₂ := (Finset.mem_erase.1 hi₂').2
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.1 hi₂').1.symm
    have hF2 : 1 ≤ ((F.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem hi₂']; omega
    obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.1 (by omega : 0 < ((F.erase i₁).erase i₂).card)
    rw [Finset.mem_erase, Finset.mem_erase] at hi₃'
    exact ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃'.2.2, h12, hi₃'.2.1.symm, hi₃'.1.symm⟩
  obtain ⟨e₁, he₁⟩ := mem_elemFinset.1 hi₁
  obtain ⟨e₂, he₂⟩ := mem_elemFinset.1 hi₂
  obtain ⟨e₃, he₃⟩ := mem_elemFinset.1 hi₃
  set x : Plane := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hx_open : x ∈ openSegment ℝ a b := by
    rw [openSegment_eq_image ℝ]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [x]; norm_num⟩
  obtain ⟨r₁, hr₁, _, _, hside₁⟩ := local_half_balls_of_onSomeEdge he₁ hx_open
  obtain ⟨r₂, hr₂, _, _, hside₂⟩ := local_half_balls_of_onSomeEdge he₂ hx_open
  obtain ⟨r₃, hr₃, _, _, hside₃⟩ := local_half_balls_of_onSomeEdge he₃ hx_open
  set u := Plane.dir (b - a)
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hHpos_ne : (ball x r ∩ {y | 0 < det u (y - x)}).Nonempty := by
    have hu_dir : Plane.IsDirection u := isDirection_dir (sub_ne_zero.2 he₁.1.symm)
    refine ⟨x + (r / 2) • perp u, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show x + (r / 2) • perp u - x = (r / 2) • perp u by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
      linarith
    · rw [mem_setOf_eq, show x + (r / 2) • perp u - x = (r / 2) • perp u by abel,
        det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
      linarith
  have hHneg_ne : (ball x r ∩ {y | det u (y - x) < 0}).Nonempty := by
    have hu_dir : Plane.IsDirection u := isDirection_dir (sub_ne_zero.2 he₁.1.symm)
    refine ⟨x + (-(r / 2)) • perp u, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show x + (-(r / 2)) • perp u - x = (-(r / 2)) • perp u by abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
      linarith
    · rw [mem_setOf_eq, show x + (-(r / 2)) • perp u - x = (-(r / 2)) • perp u by abel,
        det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
      linarith
  have hpigeon : ∀ {k l : Fin n} {rk rl : ℝ},
      k ≠ l → r ≤ rk → r ≤ rl →
      ((ball x rk ∩ {y | 0 < det u (y - x)} ⊆ (P k).polyInt ∧
          ball x rk ∩ {y | det u (y - x) < 0} ⊆ Schoenflies.outside (P k).carrier) ∨
        (ball x rk ∩ {y | det u (y - x) < 0} ⊆ (P k).polyInt ∧
          ball x rk ∩ {y | 0 < det u (y - x)} ⊆ Schoenflies.outside (P k).carrier)) →
      ((ball x rl ∩ {y | 0 < det u (y - x)} ⊆ (P l).polyInt ∧
          ball x rl ∩ {y | det u (y - x) < 0} ⊆ Schoenflies.outside (P l).carrier) ∨
        (ball x rl ∩ {y | det u (y - x) < 0} ⊆ (P l).polyInt ∧
          ball x rl ∩ {y | 0 < det u (y - x)} ⊆ Schoenflies.outside (P l).carrier)) →
      -- Returns false iff they share the same side; we just check all 4 combinations!
      ((ball x rk ∩ {y | 0 < det u (y - x)} ⊆ (P k).polyInt ∧
          ball x rl ∩ {y | det u (y - x) < 0} ⊆ (P l).polyInt) ∨
       (ball x rk ∩ {y | det u (y - x) < 0} ⊆ (P k).polyInt ∧
          ball x rl ∩ {y | 0 < det u (y - x)} ⊆ (P l).polyInt)) := by
    intro k l rk rl hkl hrk hrl hk hl
    rcases hk with ⟨hk1, _⟩ | ⟨hk1, _⟩ <;> rcases hl with ⟨hl1, _⟩ | ⟨hl1, _⟩
    · exfalso; obtain ⟨z, hzb, hzp⟩ := hHpos_ne
      exact Set.disjoint_left.1 (hdisj k l hkl)
        (hk1 ⟨ball_subset_ball hrk hzb, hzp⟩) (hl1 ⟨ball_subset_ball hrl hzb, hzp⟩)
    · exact Or.inl ⟨hk1, hl1⟩
    · exact Or.inr ⟨hk1, hl1⟩
    · exfalso; obtain ⟨z, hzb, hzn⟩ := hHneg_ne
      exact Set.disjoint_left.1 (hdisj k l hkl)
        (hk1 ⟨ball_subset_ball hrk hzb, hzn⟩) (hl1 ⟨ball_subset_ball hrl hzb, hzn⟩)
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr2 : r ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr3 : r ≤ r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases hpigeon h12 hr1 hr2 hside₁ hside₂ with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
  · rcases hside₃ with ⟨hp3, _⟩ | ⟨hn3, _⟩
    · obtain ⟨z, hzb, hzp⟩ := hHpos_ne
      exact Set.disjoint_left.1 (hdisj i₁ i₃ h13)
        (hp1 ⟨ball_subset_ball hr1 hzb, hzp⟩) (hp3 ⟨ball_subset_ball hr3 hzb, hzp⟩)
    · obtain ⟨z, hzb, hzn⟩ := hHneg_ne
      exact Set.disjoint_left.1 (hdisj i₂ i₃ h23)
        (hn2 ⟨ball_subset_ball hr2 hzb, hzn⟩) (hn3 ⟨ball_subset_ball hr3 hzb, hzn⟩)
  · rcases hside₃ with ⟨hp3, _⟩ | ⟨hn3, _⟩
    · obtain ⟨z, hzb, hzp⟩ := hHpos_ne
      exact Set.disjoint_left.1 (hdisj i₂ i₃ h23)
        (hp2 ⟨ball_subset_ball hr2 hzb, hzp⟩) (hp3 ⟨ball_subset_ball hr3 hzb, hzp⟩)
    · obtain ⟨z, hzb, hzn⟩ := hHneg_ne
      exact Set.disjoint_left.1 (hdisj i₁ i₃ h13)
        (hn1 ⟨ball_subset_ball hr1 hzb, hzn⟩) (hn3 ⟨ball_subset_ball hr3 hzb, hzn⟩)

/-- If `ElemCount P a b = 2`, then `openSegment ℝ a b ⊆ interior (⋃ i, (P i).polyRegion)`. -/
theorem openSegment_subset_interior_of_elemCount_eq_two {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {a b : Plane} (hcnt : ElemCount P a b = 2) :
    openSegment ℝ a b ⊆ interior (⋃ i : Fin n, (P i).polyRegion) := by
  let F := elemFinset P a b
  change F.card = 2 at hcnt
  obtain ⟨i₁, i₂, hi₁₂, hF_eq⟩ := Finset.card_eq_two.1 hcnt
  have hi₁ : i₁ ∈ F := hF_eq ▸ Finset.mem_insert_self i₁ {i₂}
  have hi₂ : i₂ ∈ F := hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
  obtain ⟨e₁, he₁⟩ := mem_elemFinset.1 hi₁
  obtain ⟨e₂, he₂⟩ := mem_elemFinset.1 hi₂
  intro x hx
  obtain ⟨r₁, hr₁, _, hzero₁, hside₁⟩ := local_half_balls_of_onSomeEdge he₁ hx
  obtain ⟨r₂, hr₂, _, _, hside₂⟩ := local_half_balls_of_onSomeEdge he₂ hx
  set u := Plane.dir (b - a)
  have hu_dir : Plane.IsDirection u := isDirection_dir (sub_ne_zero.2 he₁.1.symm)
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hHpos_ne : (ball x r ∩ {y | 0 < det u (y - x)}).Nonempty := by
    refine ⟨x + (r / 2) • perp u, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show x + (r / 2) • perp u - x = (r / 2) • perp u by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
      linarith
    · rw [mem_setOf_eq, show x + (r / 2) • perp u - x = (r / 2) • perp u by abel,
        det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
      linarith
  have hHneg_ne : (ball x r ∩ {y | det u (y - x) < 0}).Nonempty := by
    refine ⟨x + (-(r / 2)) • perp u, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show x + (-(r / 2)) • perp u - x = (-(r / 2)) • perp u by abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
      linarith
    · rw [mem_setOf_eq, show x + (-(r / 2)) • perp u - x = (-(r / 2)) • perp u by abel,
        det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
      linarith
  have hpair : (ball x r ∩ {y | 0 < det u (y - x)} ⊆ (P i₁).polyInt ∧
      ball x r ∩ {y | det u (y - x) < 0} ⊆ (P i₂).polyInt) ∨
      (ball x r ∩ {y | det u (y - x) < 0} ⊆ (P i₁).polyInt ∧
      ball x r ∩ {y | 0 < det u (y - x)} ⊆ (P i₂).polyInt) := by
    rcases hside₁ with ⟨hp₁, _⟩ | ⟨hn₁, _⟩ <;> rcases hside₂ with ⟨hp₂, _⟩ | ⟨hn₂, _⟩
    · exfalso; obtain ⟨z, hzb, hzp⟩ := hHpos_ne
      exact Set.disjoint_left.1 (hdisj i₁ i₂ hi₁₂)
        (hp₁ ⟨ball_subset_ball (min_le_left _ _) hzb, hzp⟩)
        (hp₂ ⟨ball_subset_ball (min_le_right _ _) hzb, hzp⟩)
    · exact Or.inl ⟨fun y hy => hp₁ ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩,
        fun y hy => hn₂ ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩⟩
    · exact Or.inr ⟨fun y hy => hn₁ ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩,
        fun y hy => hp₂ ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩⟩
    · exfalso; obtain ⟨z, hzb, hzn⟩ := hHneg_ne
      exact Set.disjoint_left.1 (hdisj i₁ i₂ hi₁₂)
        (hn₁ ⟨ball_subset_ball (min_le_left _ _) hzb, hzn⟩)
        (hn₂ ⟨ball_subset_ball (min_le_right _ _) hzb, hzn⟩)
  have hball_sub : ball x r ⊆ ⋃ i : Fin n, (P i).polyRegion := by
    intro y hyb
    rcases lt_trichotomy (det u (y - x)) 0 with hneg | hzero | hpos
    · rcases hpair with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · exact Set.mem_iUnion.2 ⟨i₂, (P i₂).polyInt_subset_polyRegion (h₂ ⟨hyb, hneg⟩)⟩
      · exact Set.mem_iUnion.2 ⟨i₁, (P i₁).polyInt_subset_polyRegion (h₁ ⟨hyb, hneg⟩)⟩
    · have hye : y ∈ (P i₁).poly.edge e₁ :=
        hzero₁ y (ball_subset_ball (min_le_left _ _) hyb) hzero
      exact Set.mem_iUnion.2 ⟨i₁, (P i₁).carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier hye)⟩
    · rcases hpair with ⟨h₁, _⟩ | ⟨_, h₂⟩
      · exact Set.mem_iUnion.2 ⟨i₁, (P i₁).polyInt_subset_polyRegion (h₁ ⟨hyb, hpos⟩)⟩
      · exact Set.mem_iUnion.2 ⟨i₂, (P i₂).polyInt_subset_polyRegion (h₂ ⟨hyb, hpos⟩)⟩
  exact mem_interior.2 ⟨ball x r, hball_sub, isOpen_ball, Metric.mem_ball_self hr⟩

lemma segment_subset_closure_openSegment {a b : Plane} (hab : a ≠ b) :
    segment ℝ a b ⊆ closure (openSegment ℝ a b) := by
  intro x hx
  rw [segment_eq_image' ℝ] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set δ := min (1 / 4 : ℝ) (ε / (2 * ‖b - a‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  set s := if t ≤ 1 / 2 then t + δ else t - δ
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hs0 : 0 < s := by
    dsimp [s]; split_ifs with h
    · linarith
    · linarith
  have hs1 : s < 1 := by
    dsimp [s]; split_ifs with h
    · linarith
    · linarith
  refine ⟨a + s • (b - a), ?_, ?_⟩
  · rw [openSegment_eq_image' ℝ]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
  · rw [dist_eq_norm, show a + t • (b - a) - (a + s • (b - a)) = (t - s) • (b - a) by module,
      norm_smul, Real.norm_eq_abs]
    have hts : |t - s| = δ := by
      dsimp [s]; split_ifs with h
      · rw [show t - (t + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      · rw [show t - (t - δ) = δ by ring, abs_of_pos hδ_pos]
    rw [hts]
    have hδ_r : δ ≤ ε / (2 * ‖b - a‖) := min_le_right _ _
    have h1 : δ * ‖b - a‖ ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right hδ_r hba_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hba_pos.ne'] at this
    linarith

/-- If `ElemCount P a b = 1`, then `segment ℝ a b ⊆ frontier (⋃ i, (P i).polyRegion)`. -/
theorem segment_subset_frontier_of_elemCount_eq_one {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {a b : Plane} (hcnt : ElemCount P a b = 1) :
    segment ℝ a b ⊆ frontier (⋃ i : Fin n, (P i).polyRegion) := by
  let F := elemFinset P a b
  change F.card = 1 at hcnt
  obtain ⟨i₁, hF_eq⟩ := Finset.card_eq_one.1 hcnt
  have hi₁ : i₁ ∈ F := hF_eq ▸ Finset.mem_singleton_self i₁
  obtain ⟨e₁, he₁⟩ := mem_elemFinset.1 hi₁
  set U := ⋃ i : Fin n, (P i).polyRegion
  have hopen_sub : openSegment ℝ a b ⊆ frontier U := by
    intro x hx
    obtain ⟨r₁, hr₁, _, _, hside₁⟩ := local_half_balls_of_onSomeEdge he₁ hx
    set u := Plane.dir (b - a)
    have hu_dir : Plane.IsDirection u := isDirection_dir (sub_ne_zero.2 he₁.1.symm)
    -- Show `x ∉ (P j).polyRegion` for every `j ≠ i₁`.
    have hx_not_other : ∀ j : Fin n, j ≠ i₁ → x ∉ (P j).polyRegion := by
      intro j hj hx_reg
      rw [(P j).polyRegion_eq_union] at hx_reg
      rcases hx_reg with hx_int | hx_car
      · obtain ⟨ε, hε, hball_j⟩ := Metric.isOpen_iff.1 (P j).isOpen_polyInt x hx_int
        set r := min r₁ ε
        have hr : 0 < r := lt_min hr₁ hε
        have hmeet : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
            (ball x r ∩ {y | 0 < s * det u (y - x)}).Nonempty := by
          intro s hs
          refine ⟨x + (s * (r / 2)) • perp u, ?_, ?_⟩
          · rw [mem_ball, dist_eq_norm, show x + (s * (r / 2)) • perp u - x = (s * (r / 2)) • perp u by abel,
              norm_smul, Real.norm_eq_abs, abs_mul,
              show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
              abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
            linarith
          · rw [mem_setOf_eq, show x + (s * (r / 2)) • perp u - x = (s * (r / 2)) • perp u by abel,
              det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
            have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
            rw [show s * (s * (r / 2)) = (s * s) * (r / 2) by ring, hs_sq, one_mul]
            linarith
        rcases hside₁ with ⟨hp, _⟩ | ⟨hn, _⟩
        · obtain ⟨y, hyb, hyp⟩ := hmeet 1 (Or.inl rfl)
          exact Set.disjoint_left.1 (hdisj i₁ j hj.symm)
            (hp ⟨ball_subset_ball (min_le_left _ _) hyb, by simpa using hyp⟩)
            (hball_j (ball_subset_ball (min_le_right _ _) hyb))
        · obtain ⟨y, hyb, hyn⟩ := hmeet (-1) (Or.inr rfl)
          dsimp only [mem_setOf_eq] at hyn
          exact Set.disjoint_left.1 (hdisj i₁ j hj.symm)
            (hn ⟨ball_subset_ball (min_le_left _ _) hyb, by
              dsimp only [mem_setOf_eq]; dsimp only [u] at hyn ⊢; linarith⟩)
            (hball_j (ball_subset_ball (min_le_right _ _) hyb))
      · rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hx_car
        obtain ⟨ej, hxej⟩ := hx_car
        rw [edge_eq_union_onSomeEdge P j ej] at hxej
        obtain ⟨c, d, hcd, hxcd⟩ := hxej
        have hx_open_cd : x ∈ openSegment ℝ c d := by
          rw [segment_eq_image ℝ] at hxcd
          obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxcd
          have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
            rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hx
            exact Set.disjoint_left.1 he₁.2.2.2.2 hx hcd.2.1)
          have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
            rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hx
            exact Set.disjoint_left.1 he₁.2.2.2.2 hx hcd.2.2.1)
          rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
        rcases openSegment_eq_or_disjoint_of_onSomeEdge P hdisj he₁ hcd with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hdisj_cd
        · have hjF : j ∈ F := mem_elemFinset.2 ⟨ej, hcd⟩
          rw [hF_eq, Finset.mem_singleton] at hjF
          exact hj hjF
        · have hjF : j ∈ F := mem_elemFinset.2 ⟨ej, onSomeEdge_symm hcd⟩
          rw [hF_eq, Finset.mem_singleton] at hjF
          exact hj hjF
        · exact Set.disjoint_left.1 hdisj_cd hx hx_open_cd
    let Kother : Set Plane := ⋃ j ∈ ({j : Fin n | j ≠ i₁} : Set _), (P j).polyRegion
    have hKother_compact : IsCompact Kother :=
      (Set.toFinite _).isCompact_biUnion fun j _ => (P j).isCompact_polyRegion
    have hx_not_K : x ∉ Kother := by
      simp only [Kother, Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
      exact hx_not_other
    obtain ⟨r₂, hr₂, hball_other⟩ := Plane.exists_ball_subset_diff isOpen_univ hKother_compact
      ⟨Set.mem_univ x, hx_not_K⟩
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hxU : x ∈ U := Set.mem_iUnion.2 ⟨i₁, (P i₁).carrier_subset_polyRegion
      (ClosedPolygon.edge_subset_carrier (he₁.2.2.2.1 (openSegment_subset_segment ℝ _ _ hx)))⟩
    have hx_cl_compl : x ∈ closure Uᶜ := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set ρ := min r ε
      have hρ : 0 < ρ := lt_min hr hε
      have hpick : ∀ s : ℝ, (s = 1 ∨ s = -1) →
          ∃ y ∈ ball x r, y ∈ ball x ε ∧ 0 < s * det u (y - x) := by
        intro s hs
        refine ⟨x + (s * (ρ / 2)) • perp u, ?_, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, show x + (s * (ρ / 2)) • perp u - x = (s * (ρ / 2)) • perp u by abel,
            norm_smul, Real.norm_eq_abs, abs_mul,
            show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
            abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
          linarith [min_le_left r ε]
        · rw [mem_ball, dist_eq_norm, show x + (s * (ρ / 2)) • perp u - x = (s * (ρ / 2)) • perp u by abel,
            norm_smul, Real.norm_eq_abs, abs_mul,
            show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
            abs_of_pos (by linarith), norm_perp, hu_dir.norm, mul_one]
          linarith [min_le_right r ε]
        · rw [show x + (s * (ρ / 2)) • perp u - x = (s * (ρ / 2)) • perp u by abel,
            det_smul_right, det_perp_self, hu_dir.norm, one_pow, mul_one]
          have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [show s * (s * (ρ / 2)) = (s * s) * (ρ / 2) by ring, hs_sq, one_mul]
          linarith
      have hy_out_compl : ∀ y, y ∈ ball x r → y ∈ Schoenflies.outside (P i₁).carrier → y ∈ Uᶜ := by
        intro y hyb hyout hyU
        rw [Set.mem_iUnion] at hyU
        obtain ⟨j, hj⟩ := hyU
        by_cases hji : j = i₁
        · subst hji
          rw [← (P j).compl_polyRegion_eq_outside] at hyout
          exact hyout hj
        · exact (hball_other (ball_subset_ball (min_le_right _ _) hyb)).2
            (Set.mem_biUnion hji hj)
      rcases hside₁ with ⟨_, hn_out⟩ | ⟨_, hp_out⟩
      · obtain ⟨y, hyr, hyε, hyn⟩ := hpick (-1) (Or.inr rfl)
        rw [mem_ball, dist_comm] at hyε
        exact ⟨y, hy_out_compl y hyr (hn_out ⟨ball_subset_ball (min_le_left _ _) hyr, by
          dsimp only [mem_setOf_eq]; dsimp only [u] at hyn ⊢; linarith⟩), hyε⟩
      · obtain ⟨y, hyr, hyε, hyp⟩ := hpick 1 (Or.inl rfl)
        rw [mem_ball, dist_comm] at hyε
        exact ⟨y, hy_out_compl y hyr (hp_out ⟨ball_subset_ball (min_le_left _ _) hyr, by
          dsimp only [mem_setOf_eq]; dsimp only [u] at hyp ⊢; linarith⟩), hyε⟩
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hxU, hx_cl_compl⟩
  exact (segment_subset_closure_openSegment he₁.1).trans
    (closure_minimal hopen_sub isClosed_frontier)

/-- **No isolated frontier vertices**: the frontier of `⋃ i, (P i).polyRegion` is the exact
union of all closed elementary segments with `ElemCount P a b = 1`. -/
theorem frontier_eq_union_elemCount_eq_one {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    frontier (⋃ i : Fin n, (P i).polyRegion) =
      {x | ∃ a b : Plane, ElemCount P a b = 1 ∧ x ∈ segment ℝ a b} := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  have hU_closed : IsClosed U := isClosed_iUnion_polyRegion P
  apply Set.Subset.antisymm
  · intro x hx
    rw [hU_closed.frontier_eq] at hx
    obtain ⟨hxU, hx_nint⟩ := hx
    have hx_car : x ∈ ⋃ i : Fin n, (P i).carrier := by
      by_contra hnot
      rw [Set.mem_iUnion] at hxU
      obtain ⟨i₀, hi₀⟩ := hxU
      rw [(P i₀).polyRegion_eq_union] at hi₀
      rcases hi₀ with h | h
      · exact hx_nint (interior_maximal ((P i₀).polyInt_subset_polyRegion.trans
          (Set.subset_iUnion (fun k => (P k).polyRegion) i₀)) (P i₀).isOpen_polyInt h)
      · exact hnot (Set.mem_iUnion.2 ⟨i₀, h⟩)
    by_cases hxV : x ∈ Vset P
    · -- Vertex case: if every incident elementary segment had `ElemCount = 2`, a punctured ball
      -- around `x` would miss `frontier U`, hence lie in `U`, putting `x ∈ interior U`.
      by_contra hnone
      have hall_two : ∀ (j : Fin n) (e : ZMod ((P j).m + 3)) (a b : Plane),
          OnSomeEdge P j e a b → x ∈ segment ℝ a b → ElemCount P a b = 2 := by
        intro j e a b heab hxab
        have hge : 1 ≤ ElemCount P a b :=
          Finset.card_pos.2 ⟨j, mem_elemFinset.2 ⟨e, heab⟩⟩
        have hle : ElemCount P a b ≤ 2 := elemCount_le_two P hdisj a b
        have hne1 : ElemCount P a b ≠ 1 := fun h1 => hnone ⟨a, b, h1, hxab⟩
        omega
      -- Choose `δ > 0` avoiding `Vset P \ {x}` and all edges not containing `x`.
      let K_V : Set Plane := Vset P \ {x}
      have hKV_compact : IsCompact K_V := ((finite_Vset P).subset Set.sdiff_subset).isCompact
      have hx_nKV : x ∉ K_V := fun h => h.2 rfl
      let K_E : Set Plane := ⋃ p ∈ {p : Σ j : Fin n, ZMod ((P j).m + 3) |
          x ∉ (P p.1).poly.edge p.2}, (P p.1).poly.edge p.2
      have hKE_compact : IsCompact K_E :=
        (Set.toFinite _).isCompact_biUnion fun _ _ => isCompact_segment _ _
      have hx_nKE : x ∉ K_E := by
        simp only [K_E, Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
        intro p hp hxp; exact hp hxp
      obtain ⟨δ, hδ, hball_avoid⟩ := Plane.exists_ball_subset_diff isOpen_univ
        (hKV_compact.union hKE_compact) ⟨Set.mem_univ x, fun h => h.elim hx_nKV hx_nKE⟩
      have hpb_disj : Disjoint (ball x δ \ {x}) (frontier U) := by
        rw [Set.disjoint_left]
        intro y ⟨hyb, hyx⟩ hyfr
        rw [hU_closed.frontier_eq] at hyfr
        have hy_car : y ∈ ⋃ j : Fin n, (P j).carrier := by
          by_contra hnot
          obtain ⟨hyU, hynint⟩ := hyfr
          rw [Set.mem_iUnion] at hyU
          obtain ⟨j₀, hj₀⟩ := hyU
          rw [(P j₀).polyRegion_eq_union] at hj₀
          rcases hj₀ with h | h
          · exact hynint (interior_maximal ((P j₀).polyInt_subset_polyRegion.trans
              (Set.subset_iUnion (fun k => (P k).polyRegion) j₀)) (P j₀).isOpen_polyInt h)
          · exact hnot (Set.mem_iUnion.2 ⟨j₀, h⟩)
        rw [Set.mem_iUnion] at hy_car
        obtain ⟨j, hyj⟩ := hy_car
        rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hyj
        obtain ⟨e, hye⟩ := hyj
        have hxe : x ∈ (P j).poly.edge e := by
          by_contra hnx
          exact (hball_avoid hyb).2 (Or.inr (Set.mem_biUnion (show (⟨j, e⟩ : Σ k, ZMod ((P k).m + 3)) ∈
            {p | x ∉ (P p.1).poly.edge p.2} from hnx) hye))
        rw [edge_eq_union_onSomeEdge P j e] at hye
        obtain ⟨a, b, heab, hyab⟩ := hye
        have hy_nV : y ∉ Vset P := fun hyV =>
          (hball_avoid hyb).2 (Or.inl ⟨hyV, hyx⟩)
        have hy_open : y ∈ openSegment ℝ a b := by
          rw [segment_eq_image ℝ] at hyab
          obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hyab
          have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
            rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hy_nV
            exact hy_nV heab.2.1)
          have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
            rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hy_nV
            exact hy_nV heab.2.2.1)
          rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
        -- Show `x ∈ segment ℝ a b` (otherwise `a` or `b` lies on `segment ℝ x y ⊆ ball x δ`).
        have hxab : x ∈ segment ℝ a b := by
          obtain ⟨ca, cb, hca0, hca1, hcb0, hcb1, hcab_ne, ha, hb⟩ := onSomeEdge_param heab
          obtain ⟨tx, htx, hx_pt⟩ := ClosedPolygon.mem_edge_iff.1 hxe
          obtain ⟨ty, hty, hy_pt⟩ := ClosedPolygon.mem_edge_iff.1 (heab.2.2.2.1 hyab)
          have hseg_xy : segment ℝ x y ⊆ ball x δ :=
            (convex_ball x δ).segment_subset (Metric.mem_ball_self hδ) hyb
          have hnot_ball : ∀ v ∈ Vset P, v ∈ segment ℝ x y → v = x := by
            intro v hvV hvxy
            by_contra hvx
            exact (hball_avoid (hseg_xy hvxy)).2 (Or.inl ⟨hvV, hvx⟩)
          have hbtw : min ca cb < ty ∧ ty < max ca cb := by
            rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
            · rw [min_eq_left hlt.le, max_eq_right hlt.le]
              have h1 := (mem_openSegment_pt_iff (P j).poly e hlt y).1 (by rwa [← ha, ← hb])
              obtain ⟨t', ht', heq⟩ := h1
              rw [hy_pt] at heq
              exact (pt_injective (P j).poly e heq).symm ▸ ht'
            · rw [min_eq_right hgt.le, max_eq_left hgt.le]
              have h1 := (mem_openSegment_pt_iff (P j).poly e hgt y).1
                (by rw [← ha, ← hb, openSegment_symm]; exact hy_open)
              obtain ⟨t', ht', heq⟩ := h1
              rw [hy_pt] at heq
              exact (pt_injective (P j).poly e heq).symm ▸ ht'
          have htx_range : min ca cb ≤ tx ∧ tx ≤ max ca cb := by
            constructor
            · by_contra hlt
              push Not at hlt
              have hle : tx ≤ min ca cb := hlt.le
              have hm_mem : (P j).poly.pt e (min ca cb) ∈ segment ℝ x y := by
                rw [hx_pt, hy_pt]
                rcases le_or_gt tx ty with hxy | hyx
                · rw [mem_segment_pt_iff (P j).poly e hxy]
                  exact ⟨min ca cb, ⟨hle, hbtw.1.le⟩, rfl⟩
                · linarith [hbtw.1]
              have hm_V : (P j).poly.pt e (min ca cb) ∈ Vset P := by
                rcases min_cases ca cb with ⟨hm, _⟩ | ⟨hm, _⟩
                · rw [hm, ← ha]; exact heab.2.1
                · rw [hm, ← hb]; exact heab.2.2.1
              have heq := hnot_ball _ hm_V hm_mem
              rw [hx_pt] at heq
              linarith [pt_injective (P j).poly e heq]
            · by_contra hgt
              push Not at hgt
              have hge : max ca cb ≤ tx := hgt.le
              have hm_mem : (P j).poly.pt e (max ca cb) ∈ segment ℝ x y := by
                rw [hx_pt, hy_pt]
                rcases le_or_gt ty tx with hyx | hxy
                · rw [segment_symm, mem_segment_pt_iff (P j).poly e hyx]
                  exact ⟨max ca cb, ⟨hbtw.2.le, hge⟩, rfl⟩
                · linarith [hbtw.2]
              have hm_V : (P j).poly.pt e (max ca cb) ∈ Vset P := by
                rcases max_cases ca cb with ⟨hm, _⟩ | ⟨hm, _⟩
                · rw [hm, ← ha]; exact heab.2.1
                · rw [hm, ← hb]; exact heab.2.2.1
              have heq := hnot_ball _ hm_V hm_mem
              rw [hx_pt] at heq
              linarith [pt_injective (P j).poly e heq]
          rw [hx_pt]
          rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
          · rw [ha, hb, mem_segment_pt_iff (P j).poly e hlt.le]
            rw [min_eq_left hlt.le, max_eq_right hlt.le] at htx_range
            exact ⟨tx, htx_range, rfl⟩
          · rw [segment_symm, ha, hb, mem_segment_pt_iff (P j).poly e hgt.le]
            rw [min_eq_right hgt.le, max_eq_left hgt.le] at htx_range
            exact ⟨tx, htx_range, rfl⟩
        have h2 := hall_two j e a b heab hxab
        exact hyfr.2 (openSegment_subset_interior_of_elemCount_eq_two P hdisj h2 hy_open)
      -- Connectedness of the punctured ball `ball x δ \ {x}` puts it entirely in `U`!
      have hpb_conn : IsConnected (ball x δ \ {x}) := isConnected_ball_diff_singleton x hδ
      have hpb_sub : ball x δ \ {x} ⊆ interior U ∪ Uᶜ := by
        intro y hy
        have hnotfr : y ∉ frontier U := Set.disjoint_left.1 hpb_disj hy
        rw [hU_closed.frontier_eq] at hnotfr
        by_cases hyU : y ∈ U
        · exact Or.inl (by_contra fun hnot => hnotfr ⟨hyU, hnot⟩)
        · exact Or.inr hyU
      have hpb_meet_int : ((ball x δ \ {x}) ∩ interior U).Nonempty := by
        rw [Set.mem_iUnion] at hxU
        obtain ⟨i₀, hi₀⟩ := hxU
        have hx_cl : x ∈ closure (P i₀).polyInt := hi₀
        obtain ⟨z, hzb, hz_int⟩ := _root_.mem_closure_iff.1 hx_cl (ball x δ) isOpen_ball
          (Metric.mem_ball_self hδ)
        have hne_open : (ball x δ ∩ (P i₀).polyInt).Nonempty := ⟨z, hzb, hz_int⟩
        have hinf := infinite_of_nonempty_isOpen (isOpen_ball.inter (P i₀).isOpen_polyInt) hne_open
        obtain ⟨w, ⟨hwb, hw_int⟩, hwx⟩ := (hinf.sdiff (Set.finite_singleton x)).nonempty
        exact ⟨w, ⟨hwb, hwx⟩, interior_maximal
          ((P i₀).polyInt_subset_polyRegion.trans (Set.subset_iUnion (fun k => (P k).polyRegion) i₀))
          (P i₀).isOpen_polyInt hw_int⟩
      have hpb_sub_U : ball x δ \ {x} ⊆ U := by
        intro y hy
        by_contra hnyU
        obtain ⟨z, _, hzint, hznU⟩ :=
          hpb_conn.isPreconnected (interior U) Uᶜ isOpen_interior hU_closed.isOpen_compl
            hpb_sub hpb_meet_int ⟨y, hy, hnyU⟩
        exact hznU (interior_subset hzint)
      have hball_sub_U : ball x δ ⊆ U := fun y hy => by
        by_cases hyx : y = x
        · exact hyx ▸ hxU
        · exact hpb_sub_U ⟨hy, hyx⟩
      exact hx_nint (mem_interior.2 ⟨ball x δ, hball_sub_U, isOpen_ball, Metric.mem_ball_self hδ⟩)
    · -- Non-vertex case: `x` lies in `openSegment ℝ a b` of some elementary segment.
      rw [Set.mem_iUnion] at hx_car
      obtain ⟨i₀, hi₀⟩ := hx_car
      rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hi₀
      obtain ⟨e₀, he₀⟩ := hi₀
      rw [edge_eq_union_onSomeEdge P i₀ e₀] at he₀
      obtain ⟨a, b, heab, hxab⟩ := he₀
      have hx_open : x ∈ openSegment ℝ a b := by
        have hxab' := hxab
        rw [segment_eq_image ℝ] at hxab'
        obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := hxab'
        have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
          rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hxt
          exact hxV (hxt ▸ heab.2.1))
        have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
          rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hxt
          exact hxV (hxt ▸ heab.2.2.1))
        rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, hxt⟩
      have hge : 1 ≤ ElemCount P a b :=
        Finset.card_pos.2 ⟨i₀, mem_elemFinset.2 ⟨e₀, heab⟩⟩
      have hle : ElemCount P a b ≤ 2 := elemCount_le_two P hdisj a b
      have hne2 : ElemCount P a b ≠ 2 := fun h2 =>
        hx_nint (openSegment_subset_interior_of_elemCount_eq_two P hdisj h2 hx_open)
      exact ⟨a, b, by omega, hxab⟩
  · intro x hx
    obtain ⟨a, b, hcnt, hxab⟩ := hx
    exact segment_subset_frontier_of_elemCount_eq_one P hdisj hcnt hxab

end ElemSubdivision

/-! ## 3. Cycle Criterion (`exists_simplePolygon_iff_exposed_cycle`) -/

section CycleCriterion

/-- A cyclic sequence of `L ≥ 3` distinct points whose consecutive segments are precisely all
exposed elementary segments (`ElemCount P a b = 1`). -/
def IsExposedCycle {n : ℕ} (P : Fin n → SimplePolygon) (L : ℕ) (cyc : Fin L → Plane) : Prop :=
  3 ≤ L ∧ Function.Injective cyc ∧
  (∀ k : Fin L, ElemCount P (cyc k) (cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) = 1) ∧
  (∀ a b : Plane, ElemCount P a b = 1 → ∃ k : Fin L,
    (a = cyc k ∧ b = cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) ∨
    (b = cyc k ∧ a = cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩))

lemma elemCount_eq_one_witness {n : ℕ} {P : Fin n → SimplePolygon} {a b : Plane}
    (h : ElemCount P a b = 1) : ∃ i e, OnSomeEdge P i e a b := by
  have hpos : (elemFinset P a b).Nonempty := Finset.card_pos.1 (by rw [← ElemCount, h]; exact Nat.one_pos)
  obtain ⟨i, hi⟩ := hpos
  exact ⟨i, mem_elemFinset.1 hi⟩

lemma elemCount_eq_of_endpoints {n : ℕ} (P : Fin n → SimplePolygon) {a b c d : Plane}
    (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) : ElemCount P a b = ElemCount P c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact elemCount_symm P _ _

/-- Build a `PreClosedPolygon L` from any injective cyclic vertex list of length `L ≥ 3`
whose consecutive edges each have `ElemCount P = 1`. -/
lemma exists_simplePolygon_of_exposed_ring {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {L : ℕ} (hL : 3 ≤ L) (cyc : Fin L → Plane) (hinj : Function.Injective cyc)
    (hadj : ∀ k : Fin L, ElemCount P (cyc k) (cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) = 1) :
    ∃ S : SimplePolygon,
      S.carrier = ⋃ k : Fin L, segment ℝ (cyc k) (cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) := by
  haveI : NeZero L := ⟨by omega⟩
  have hL_ne1 : L ≠ 1 := by omega
  let vert : ZMod L → Plane := fun i => cyc ⟨i.val, ZMod.val_lt i⟩
  have hvert_inj : Function.Injective vert := fun i j hij =>
    ZMod.val_injective L (congrArg Fin.val (hinj hij))
  have hsucc_val : ∀ i : ZMod L, (i + 1).val = (i.val + 1) % L := fun i => by
    rw [ZMod.val_add, ZMod.val_one'' hL_ne1]
  have hvert_elem : ∀ i : ZMod L, ElemCount P (vert i) (vert (i + 1)) = 1 := fun i => by
    have h := hadj ⟨i.val, ZMod.val_lt i⟩
    have heq : (⟨(i.val + 1) % L, Nat.mod_lt _ (ZMod.val_lt i).pos⟩ : Fin L) =
        ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩ := Fin.ext (hsucc_val i).symm
    simpa only [vert, heq] using h
  let pre : PreClosedPolygon L :=
    { hN := hL
      vertex := vert
      vertex_inj := hvert_inj
      edges_meet := fun i j hij => by
        obtain ⟨i₁, e₁, h₁⟩ := elemCount_eq_one_witness (hvert_elem i)
        obtain ⟨i₂, e₂, h₂⟩ := elemCount_eq_one_witness (hvert_elem j)
        have hdisj_open : Disjoint (openSegment ℝ (vert i) (vert (i + 1)))
            (openSegment ℝ (vert j) (vert (j + 1))) := by
          rcases openSegment_eq_or_disjoint_of_onSomeEdge P hdisj h₁ h₂ with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | hdisj_seg
          · exact absurd (hvert_inj h1) hij
          · have hij1 : i = j + 1 := hvert_inj h1
            have hij2 : i + 1 = j := hvert_inj h2
            have h2zero : ((2 : ℕ) : ZMod L) = 0 := by
              rw [Nat.cast_ofNat]
              linear_combination hij2 - hij1
            have hdvd := (ZMod.natCast_eq_zero_iff 2 L).1 h2zero
            have hle := Nat.le_of_dvd (by decide) hdvd
            omega
          · exact hdisj_seg
        intro x ⟨hxi, hxj⟩
        by_contra hxnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxnot
        have hxi_open : x ∈ openSegment ℝ (vert i) (vert (i + 1)) := by
          rw [segment_eq_image ℝ] at hxi
          obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := hxi
          have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
            rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hxt
            exact hxnot.1 hxt.symm)
          have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
            rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hxt
            exact hxnot.2 hxt.symm)
          rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, hxt⟩
        have hx_nV : x ∉ Vset P := Set.disjoint_left.1 h₁.2.2.2.2 hxi_open
        have hxj_open : x ∈ openSegment ℝ (vert j) (vert (j + 1)) := by
          rw [segment_eq_image ℝ] at hxj
          obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxj
          have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
            rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hx_nV
            exact hx_nV h₂.2.1)
          have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
            rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hx_nV
            exact hx_nV h₂.2.2.1)
          rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
        exact Set.disjoint_left.1 hdisj_open hxi_open hxj_open }
  obtain ⟨S, hS_car⟩ := pre.toSimplePolygon
  refine ⟨S, ?_⟩
  rw [hS_car]
  ext x
  simp only [PreClosedPolygon.carrier, pre, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, ZMod.val_lt i⟩, ?_⟩
    have heq : (⟨(i.val + 1) % L, Nat.mod_lt _ (ZMod.val_lt i).pos⟩ : Fin L) =
        ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩ := Fin.ext (hsucc_val i).symm
    simpa only [vert, heq] using hi
  · rintro ⟨⟨k, hk⟩, hkmem⟩
    let i : ZMod L := (k : ZMod L)
    have hival : i.val = k := by
      simp only [i, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    have hi1val : (i + 1).val = (k + 1) % L := by
      rw [hsucc_val, hival]
    refine ⟨i, ?_⟩
    simpa only [vert, hival, hi1val] using hkmem

private lemma vertex_mem_edge_iff_elem {m : ℕ} (P : ClosedPolygon m) (r e : ZMod (m + 3)) :
    P.vertex r ∈ P.edge e ↔ r = e ∨ r = e + 1 := by
  constructor
  · intro h
    by_cases hre : r = e
    · exact Or.inl hre
    · have hm := P.edges_meet e r (Ne.symm hre) ⟨h, left_mem_segment ℝ _ _⟩
      rcases hm with h1 | h1
      · exact Or.inl (P.vertex_inj h1)
      · exact Or.inr (P.vertex_inj h1)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

private lemma flatten_at {α : Type*} :
    ∀ (gs : List (List α)) (gIdx : ℕ) (hg : gIdx < gs.length)
      (j : ℕ) (hj : j < gs[gIdx].length),
      (gs.take gIdx).flatten.length + j < gs.flatten.length ∧
      gs.flatten[(gs.take gIdx).flatten.length + j]'(by
        have hdrop : gs = gs.take gIdx ++ gs.drop gIdx := (List.take_append_drop gIdx gs).symm
        have _ : gs.drop gIdx ≠ [] := by
          intro h; have := List.length_drop (i := gIdx) (l := gs); simp [h] at this; omega
        have hlen : gs.flatten.length = (gs.take gIdx).flatten.length + (gs.drop gIdx).flatten.length := by
          conv_lhs => rw [hdrop, List.flatten_append, List.length_append]
        have hhd : gs[gIdx].length ≤ (gs.drop gIdx).flatten.length := by
          have hcons : gs.drop gIdx = gs[gIdx] :: gs.drop (gIdx + 1) := List.drop_eq_getElem_cons hg
          rw [hcons, List.flatten_cons, List.length_append]; omega
        omega) = gs[gIdx][j] := by
  intro gs gIdx hg j hj
  have hdrop : gs = gs.take gIdx ++ gs.drop gIdx := (List.take_append_drop gIdx gs).symm
  have hcons : gs.drop gIdx = gs[gIdx] :: gs.drop (gIdx + 1) := List.drop_eq_getElem_cons hg
  have hflat : gs.flatten = (gs.take gIdx).flatten ++ (gs[gIdx] ++ (gs.drop (gIdx + 1)).flatten) := by
    conv_lhs => rw [hdrop, List.flatten_append, hcons, List.flatten_cons]
  have hlen : (gs.take gIdx).flatten.length + j < gs.flatten.length := by
    rw [hflat, List.length_append, List.length_append]; omega
  refine ⟨hlen, ?_⟩
  simp only [hflat]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1; omega

private lemma flatten_decomp {α : Type*} :
    ∀ (gs : List (List α)) (i : ℕ) (hi : i < gs.flatten.length),
      ∃ (gIdx : ℕ) (hg : gIdx < gs.length) (j : ℕ) (hj : j < gs[gIdx].length),
        i = (gs.take gIdx).flatten.length + j ∧ gs.flatten[i] = gs[gIdx][j] := by
  intro gs
  induction gs with
  | nil => intro i hi; simp at hi
  | cons g gs ih =>
    intro i hi
    simp only [List.flatten_cons, List.length_append] at hi
    by_cases hig : i < g.length
    · refine ⟨0, by simp, i, hig, by simp, ?_⟩
      simp [List.getElem_append_left hig]
    · have hge : g.length ≤ i := not_lt.1 hig
      obtain ⟨gIdx, hgIdx, j, hj, hidx, hget⟩ := ih (i - g.length) (by omega)
      refine ⟨gIdx + 1, by simp; omega, j, hj, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
        omega
      · simp only [List.flatten_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right hge]
        exact hget

private lemma flatten_next_eq {α : Type*} (gs : List (List α)) (hne : ∀ g ∈ gs, g ≠ [])
    {gIdx : ℕ} (hg : gIdx < gs.length) {j : ℕ} (hj : j < gs[gIdx].length) :
    let i := (gs.take gIdx).flatten.length + j
    have hi : i < gs.flatten.length := (flatten_at gs gIdx hg j hj).1
    gs.flatten[(i + 1) % gs.flatten.length]'(Nat.mod_lt _ (by omega)) =
      if h1 : j + 1 < gs[gIdx].length then gs[gIdx][j + 1]
      else (gs[(gIdx + 1) % gs.length]'(Nat.mod_lt _ (by omega)))[0]'
        (List.length_pos_of_ne_nil (hne _ (List.getElem_mem _))) := by
  intro i hi
  by_cases h1 : j + 1 < gs[gIdx].length
  · simp only [h1, ↓reduceDIte]
    obtain ⟨hlt, hget⟩ := flatten_at gs gIdx hg (j + 1) h1
    have hmod : (i + 1) % gs.flatten.length = i + 1 := Nat.mod_eq_of_lt (by dsimp [i]; omega)
    simp only [hmod]
    simpa [i, Nat.add_assoc] using hget
  · simp only [h1, ↓reduceDIte]
    have hjeq : j + 1 = gs[gIdx].length := by omega
    have htake1 : (gs.take (gIdx + 1)).flatten.length = i + 1 := by
      have ht : gs.take (gIdx + 1) = gs.take gIdx ++ [gs[gIdx]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hg]; simp
      rw [ht, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append]
      dsimp [i]; omega
    by_cases hg1 : gIdx + 1 < gs.length
    · have h0pos : 0 < gs[gIdx + 1].length :=
        List.length_pos_of_ne_nil (hne _ (List.getElem_mem hg1))
      obtain ⟨hlt, hget⟩ := flatten_at gs (gIdx + 1) hg1 0 h0pos
      have hlt' : i + 1 < gs.flatten.length := by rw [← htake1]; simpa using hlt
      have hmod : (i + 1) % gs.flatten.length = i + 1 := Nat.mod_eq_of_lt hlt'
      have hmodg : (gIdx + 1) % gs.length = gIdx + 1 := Nat.mod_eq_of_lt hg1
      simp only [hmod]
      have hget' : gs.flatten[(gs.take (gIdx + 1)).flatten.length]'(by simpa using hlt) = gs[gIdx + 1][0] := by
        simpa using hget
      simpa [htake1, hmodg] using hget'
    · have hgeq : gIdx + 1 = gs.length := by omega
      have hflat_len : gs.flatten.length = i + 1 := by
        rw [← htake1, hgeq, List.take_length]
      have hmod : (i + 1) % gs.flatten.length = 0 := by rw [← hflat_len, Nat.mod_self]
      have hmodg : (gIdx + 1) % gs.length = 0 := by rw [hgeq, Nat.mod_self]
      simp only [hmod]
      have hg0 : 0 < gs.length := by omega
      have h0pos : 0 < gs[0].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hg0))
      have hget := (flatten_at gs 0 hg0 0 h0pos).2
      simpa [hmodg] using hget

/-- **Cycle criterion**: `⋃ i, (P i).polyRegion` equals `S.polyRegion` for some `SimplePolygon S`
if and only if the exposed elementary segments (`ElemCount P a b = 1`) form a single simple cycle. -/
theorem exists_simplePolygon_iff_exposed_cycle {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    (∃ S : SimplePolygon, S.polyRegion = ⋃ i : Fin n, (P i).polyRegion) ↔
      ∃ L cyc, IsExposedCycle P L cyc := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  constructor
  · rintro ⟨S, hS⟩
    have hfr_eq : frontier U = S.carrier := by
      rw [← hS, S.isClosed_polyRegion.frontier_eq, S.interior_polyRegion_eq, S.polyRegion_eq_union]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hnot⟩
        · exact absurd hx1 hnot
        · exact hx2
      · intro hx
        exact ⟨Or.inr hx, Set.disjoint_right.1 S.disjoint_polyInt_carrier hx⟩
    -- Every vertex of `S` lies in `Vset P`.
    have hvert_V : ∀ r : ZMod (S.m + 3), S.poly.vertex r ∈ Vset P := by
      intro r
      by_contra hnotV
      have hv_fr : S.poly.vertex r ∈ frontier U := by
        rw [hfr_eq]; exact ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _)
      rw [frontier_eq_union_elemCount_eq_one P hdisj] at hv_fr
      obtain ⟨a, b, hcnt, hv_ab⟩ := hv_fr
      obtain ⟨i₀, e₀, he₀⟩ := elemCount_eq_one_witness hcnt
      have hv_open : S.poly.vertex r ∈ openSegment ℝ a b := by
        rw [segment_eq_image ℝ] at hv_ab
        obtain ⟨t, ⟨ht0, ht1⟩, hvt⟩ := hv_ab
        have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
          rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hvt
          exact hnotV (hvt ▸ he₀.2.1))
        have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
          rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hvt
          exact hnotV (hvt ▸ he₀.2.2.1))
        rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, hvt⟩
      have hseg_S : segment ℝ a b ⊆ S.carrier := by
        rw [← hfr_eq]; exact segment_subset_frontier_of_elemCount_eq_one P hdisj hcnt
      obtain ⟨e, he⟩ := segment_subset_edge_of_subset_carrier S he₀.1 hseg_S
      obtain ⟨ta, hta, ha_pt⟩ := ClosedPolygon.mem_edge_iff.1 (he (left_mem_segment ℝ a b))
      obtain ⟨tb, htb, hb_pt⟩ := ClosedPolygon.mem_edge_iff.1 (he (right_mem_segment ℝ a b))
      have htab_ne : ta ≠ tb := fun h => he₀.1 (by rw [ha_pt, hb_pt, h])
      have htv : ∃ tv : ℝ, 0 < tv ∧ tv < S.poly.len e ∧ S.poly.vertex r = S.poly.pt e tv := by
        rcases lt_or_gt_of_ne htab_ne with hlt | hgt
        · obtain ⟨tv, htv, hvt⟩ := (mem_openSegment_pt_iff S.poly e hlt (S.poly.vertex r)).1
            (by rw [← ha_pt, ← hb_pt]; exact hv_open)
          exact ⟨tv, lt_of_le_of_lt hta.1 htv.1, lt_of_lt_of_le htv.2 htb.2, hvt⟩
        · obtain ⟨tv, htv, hvt⟩ := (mem_openSegment_pt_iff S.poly e hgt (S.poly.vertex r)).1
            (by rw [← ha_pt, ← hb_pt, openSegment_symm]; exact hv_open)
          exact ⟨tv, lt_of_le_of_lt htb.1 htv.1, lt_of_lt_of_le htv.2 hta.2, hvt⟩
      obtain ⟨tv, htv0, htv1, hvt⟩ := htv
      have hve : S.poly.vertex r ∈ S.poly.edge e :=
        hvt ▸ ClosedPolygon.pt_mem_edge ⟨htv0.le, htv1.le⟩
      rcases (vertex_mem_edge_iff_elem S.poly r e).1 hve with hre | hre
      · rw [hre, ← ClosedPolygon.pt_zero] at hvt
        exact htv0.ne' (pt_injective S.poly e hvt.symm)
      · rw [hre, ← ClosedPolygon.pt_len] at hvt
        exact htv1.ne (pt_injective S.poly e hvt.symm)
    -- Subdivide each edge `r` of `S` by `Vset P ∩ S.poly.edge r`.
    classical
    let N := S.m + 3
    let T : ZMod N → Finset ℝ := fun r =>
      have hfin : {t : ℝ | 0 ≤ t ∧ t ≤ S.poly.len r ∧ S.poly.pt r t ∈ Vset P}.Finite := by
        refine ((finite_Vset P).preimage ?_).subset (fun _ hs => hs.2.2)
        intro x₁ _ x₂ _ h; exact pt_injective S.poly r h
      hfin.toFinset
    have hmem_T : ∀ r t, t ∈ T r ↔ 0 ≤ t ∧ t ≤ S.poly.len r ∧ S.poly.pt r t ∈ Vset P := fun r t => by
      simp [T]
    have h0_T : ∀ r, (0 : ℝ) ∈ T r := fun r =>
      (hmem_T r 0).2 ⟨le_rfl, ClosedPolygon.len_pos.le, by rw [ClosedPolygon.pt_zero]; exact hvert_V r⟩
    have hlen_T : ∀ r, S.poly.len r ∈ T r := fun r =>
      (hmem_T r (S.poly.len r)).2 ⟨ClosedPolygon.len_pos.le, le_rfl,
        by rw [ClosedPolygon.pt_len]; exact hvert_V (r + 1)⟩
    let ts_full : ZMod N → List ℝ := fun r => (T r).sort (· ≤ ·)
    let ts_init : ZMod N → List ℝ := fun r => ((T r).erase (S.poly.len r)).sort (· ≤ ·)
    have hts_init_ne : ∀ r, ts_init r ≠ [] := fun r => by
      intro hnil
      have hmem0 : (0 : ℝ) ∈ ts_init r := by
        rw [Finset.mem_sort, Finset.mem_erase]
        exact ⟨(ClosedPolygon.len_pos (P := S.poly) (i := r)).ne, h0_T r⟩
      rw [hnil] at hmem0
      simp at hmem0
    have hts_init_head : ∀ r, (ts_init r)[0]'(List.length_pos_of_ne_nil (hts_init_ne r)) = 0 := by
      intro r
      have hsorted := ((T r).erase (S.poly.len r)).pairwise_sort (· ≤ ·)
      have hhead_mem : (ts_init r)[0]'(List.length_pos_of_ne_nil (hts_init_ne r)) ∈
          (T r).erase (S.poly.len r) := by
        rw [← Finset.mem_sort (r := (· ≤ ·))]
        exact List.getElem_mem _
      have h0_mem : (0 : ℝ) ∈ ts_init r := by
        rw [Finset.mem_sort, Finset.mem_erase]
        exact ⟨(ClosedPolygon.len_pos (P := S.poly) (i := r)).ne, h0_T r⟩
      have hge0 : (0 : ℝ) ≤ (ts_init r)[0]'(List.length_pos_of_ne_nil (hts_init_ne r)) :=
        ((hmem_T r _).1 (Finset.mem_erase.1 hhead_mem).2).1
      have hle0 : (ts_init r)[0]'(List.length_pos_of_ne_nil (hts_init_ne r)) ≤ (0 : ℝ) := by
        rcases List.getElem_of_mem h0_mem with ⟨k, hk, hk0⟩
        by_cases hk0' : k = 0
        · subst hk0'; exact hk0.le
        · have hrel := List.pairwise_iff_getElem.1 hsorted 0 k
            (List.length_pos_of_ne_nil (hts_init_ne r)) hk (Nat.pos_of_ne_zero hk0')
          rwa [hk0] at hrel
      exact le_antisymm hle0 hge0
    -- Build the list of subdivided point-lists, one per edge `0, ..., N - 1`.
    let pts : Fin N → List Plane := fun k =>
      (ts_init (k.1 : ZMod N)).map (S.poly.pt (k.1 : ZMod N))
    let gs : List (List Plane) := (List.finRange N).map pts
    have hgs_len : gs.length = N := by simp [gs]
    have hgs_ne : ∀ g ∈ gs, g ≠ [] := by
      intro g hg
      simp only [gs, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨k, rfl⟩ := hg
      simp only [pts, ne_eq, List.map_eq_nil_iff]
      exact hts_init_ne (k.1 : ZMod N)
    let L_list := gs.flatten
    let L := L_list.length
    have hL_ge : 3 ≤ L := by
      have hN3 : 3 ≤ N := by dsimp [N]; omega
      have hlen_ge : ∀ l : List (List Plane), (∀ g ∈ l, g ≠ []) → l.length ≤ l.flatten.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons g gs' ih =>
          have hg := List.length_pos_of_ne_nil (hl g List.mem_cons_self)
          have hgs' := ih (fun g' hg' => hl g' (List.mem_cons_of_mem g hg'))
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          omega
      exact le_trans hN3 (hgs_len ▸ hlen_ge gs hgs_ne)
    let cyc : Fin L → Plane := fun k => L_list[k.1]
    have hts_init_lt : ∀ r t, t ∈ ts_init r → 0 ≤ t ∧ t < S.poly.len r ∧ S.poly.pt r t ∈ Vset P := by
      intro r t ht
      rw [Finset.mem_sort, Finset.mem_erase, hmem_T] at ht
      exact ⟨ht.2.1, lt_of_le_of_ne ht.2.2.1 ht.1, ht.2.2.2⟩
    have hts_init_strict : ∀ r : ZMod N, (ts_init r).Pairwise (· < ·) := fun r => by
      have hle := ((T r).erase (S.poly.len r)).pairwise_sort (· ≤ ·)
      have hnd := ((T r).erase (S.poly.len r)).sort_nodup (· ≤ ·)
      exact (hle.and hnd).imp fun {a b} h => lt_of_le_of_ne h.1 h.2
    have hL_nodup : L_list.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ heq
      dsimp only [L_list] at heq
      obtain ⟨g₁, hg₁, j₁, hj₁, hi₁, hget₁⟩ := flatten_decomp gs i₁.1 i₁.2
      obtain ⟨g₂, hg₂, j₂, hj₂, hi₂, hget₂⟩ := flatten_decomp gs i₂.1 i₂.2
      have hg₁' : g₁ < N := hgs_len ▸ hg₁
      have hg₂' : g₂ < N := hgs_len ▸ hg₂
      let r₁ : ZMod N := (g₁ : ZMod N)
      let r₂ : ZMod N := (g₂ : ZMod N)
      have hgs_g₁ : gs[g₁]'hg₁ = (ts_init r₁).map (S.poly.pt r₁) := by
        simp [gs, pts, r₁]
      have hgs_g₂ : gs[g₂]'hg₂ = (ts_init r₂).map (S.poly.pt r₂) := by
        simp [gs, pts, r₂]
      have hj₁' : j₁ < (ts_init r₁).length := by
        have := hj₁; rw [hgs_g₁, List.length_map] at this; exact this
      have hj₂' : j₂ < (ts_init r₂).length := by
        have := hj₂; rw [hgs_g₂, List.length_map] at this; exact this
      set t₁ := (ts_init r₁)[j₁]'hj₁'
      set t₂ := (ts_init r₂)[j₂]'hj₂'
      have ht₁_mem : t₁ ∈ ts_init r₁ := List.getElem_mem hj₁'
      have ht₂_mem : t₂ ∈ ts_init r₂ := List.getElem_mem hj₂'
      have ht₁_prop := hts_init_lt r₁ t₁ ht₁_mem
      have ht₂_prop := hts_init_lt r₂ t₂ ht₂_mem
      have hpt_eq : S.poly.pt r₁ t₁ = S.poly.pt r₂ t₂ := by
        have h1 : gs[g₁][j₁] = S.poly.pt r₁ t₁ := by
          simp [hgs_g₁, t₁]
        have h2 : gs[g₂][j₂] = S.poly.pt r₂ t₂ := by
          simp [hgs_g₂, t₂]
        rw [← h1, ← h2, ← hget₁, ← hget₂, heq]
      have hr_eq : r₁ = r₂ := by
        by_contra hr_ne
        have hxe₁ : S.poly.pt r₁ t₁ ∈ S.poly.edge r₁ :=
          ClosedPolygon.pt_mem_edge ⟨ht₁_prop.1, ht₁_prop.2.1.le⟩
        have hxe₂ : S.poly.pt r₁ t₁ ∈ S.poly.edge r₂ := by
          rw [hpt_eq]; exact ClosedPolygon.pt_mem_edge ⟨ht₂_prop.1, ht₂_prop.2.1.le⟩
        have hm₁ := S.poly.edges_meet r₁ r₂ hr_ne ⟨hxe₁, hxe₂⟩
        have hm₂ := S.poly.edges_meet r₂ r₁ (Ne.symm hr_ne) ⟨hxe₂, hxe₁⟩
        have hv₁ : S.poly.pt r₁ t₁ = S.poly.vertex r₁ := by
          rcases hm₁ with h | h
          · exact h
          · exfalso; rw [← ClosedPolygon.pt_len] at h
            exact ht₁_prop.2.1.ne (pt_injective S.poly r₁ h)
        have hv₂ : S.poly.pt r₂ t₂ = S.poly.vertex r₂ := by
          rcases hm₂ with h | h
          · rw [← hpt_eq]; exact h
          · exfalso; rw [← ClosedPolygon.pt_len] at h
            exact ht₂_prop.2.1.ne (pt_injective S.poly r₂ (hpt_eq.symm.trans h))
        exact hr_ne (S.poly.vertex_inj (hv₁.symm.trans (hpt_eq.trans hv₂)))
      have hg_eq : g₁ = g₂ := by
        have hval := congrArg ZMod.val hr_eq
        simp only [r₁, r₂, ZMod.val_natCast, Nat.mod_eq_of_lt hg₁', Nat.mod_eq_of_lt hg₂'] at hval
        exact hval
      subst hg_eq
      have ht_eq : t₁ = t₂ := pt_injective S.poly r₁ hpt_eq
      have hj_eq : j₁ = j₂ := by
        have hnd := ((T r₁).erase (S.poly.len r₁)).sort_nodup (· ≤ ·)
        have hinj_j := List.nodup_iff_injective_getElem.1 hnd
        exact congrArg Fin.val (hinj_j (a₁ := ⟨j₁, hj₁'⟩) (a₂ := ⟨j₂, hj₂'⟩) ht_eq)
      subst hj_eq
      exact Fin.ext (hi₁.trans hi₂.symm)
    have hcyc_inj : Function.Injective cyc := fun i₁ i₂ h =>
      Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.1 hL_nodup h))
    -- Helper: any gap-free pair `t₁ < t₂` in `T r` has `ElemCount P (pt r t₁) (pt r t₂) = 1`.
    have hgap_elem : ∀ (r : ZMod N) (t₁ t₂ : ℝ),
        t₁ ∈ T r → t₂ ∈ T r → t₁ < t₂ → (∀ s ∈ T r, ¬ (t₁ < s ∧ s < t₂)) →
        ElemCount P (S.poly.pt r t₁) (S.poly.pt r t₂) = 1 := by
      intro r t₁ t₂ ht₁ ht₂ h12 hgap
      have ht₁' := (hmem_T r t₁).1 ht₁
      have ht₂' := (hmem_T r t₂).1 ht₂
      set a := S.poly.pt r t₁
      set b := S.poly.pt r t₂
      have hab : a ≠ b := fun h => h12.ne (pt_injective S.poly r h)
      have hseg_r : segment ℝ a b ⊆ S.poly.edge r := fun y hy => by
        rw [mem_segment_pt_iff S.poly r h12.le] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        exact ClosedPolygon.pt_mem_edge ⟨le_trans ht₁'.1 hs.1, le_trans hs.2 ht₂'.2.1⟩
      have hopen_disj_V : Disjoint (openSegment ℝ a b) (Vset P) := by
        rw [Set.disjoint_left]
        intro y hy hyV
        rw [mem_openSegment_pt_iff S.poly r h12] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        have hsT : s ∈ T r := (hmem_T r s).2
          ⟨le_trans ht₁'.1 hs.1.le, le_trans hs.2.le ht₂'.2.1, hyV⟩
        exact hgap s hsT hs
      set mid := S.poly.pt r ((t₁ + t₂) / 2)
      have hmid_open : mid ∈ openSegment ℝ a b :=
        (mem_openSegment_pt_iff S.poly r h12 mid).2 ⟨(t₁ + t₂) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hmid_fr : mid ∈ frontier U := by
        rw [hfr_eq]; exact ClosedPolygon.edge_subset_carrier (hseg_r (openSegment_subset_segment ℝ _ _ hmid_open))
      rw [frontier_eq_union_elemCount_eq_one P hdisj] at hmid_fr
      obtain ⟨c, d, hcd_cnt, hmid_cd⟩ := hmid_fr
      obtain ⟨i₀, e₀, hcd⟩ := elemCount_eq_one_witness hcd_cnt
      have hmid_nV : mid ∉ Vset P := Set.disjoint_left.1 hopen_disj_V hmid_open
      have hmid_open_cd : mid ∈ openSegment ℝ c d := by
        have h1 := hmid_cd
        rw [segment_eq_image ℝ] at h1
        obtain ⟨s, ⟨hs0, hs1⟩, hms⟩ := h1
        have hs0' : 0 < s := lt_of_le_of_ne hs0 (by
          rintro rfl; simp only [sub_zero, zero_smul, one_smul, add_zero] at hms
          exact hmid_nV (hms ▸ hcd.2.1))
        have hs1' : s < 1 := lt_of_le_of_ne hs1 (by
          rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at hms
          exact hmid_nV (hms ▸ hcd.2.2.1))
        rw [openSegment_eq_image ℝ]; exact ⟨s, ⟨hs0', hs1'⟩, hms⟩
      have hcd_sub_S : segment ℝ c d ⊆ S.carrier := by
        rw [← hfr_eq]; exact segment_subset_frontier_of_elemCount_eq_one P hdisj hcd_cnt
      obtain ⟨r', hr'⟩ := segment_subset_edge_of_subset_carrier S hcd.1 hcd_sub_S
      have hr'_eq : r' = r := by
        by_contra hr'_ne
        have hmid_r : mid ∈ S.poly.edge r := hseg_r (openSegment_subset_segment ℝ _ _ hmid_open)
        have hmid_r' : mid ∈ S.poly.edge r' := hr' (openSegment_subset_segment ℝ _ _ hmid_open_cd)
        have hm := S.poly.edges_meet r r' (Ne.symm hr'_ne) ⟨hmid_r, hmid_r'⟩
        rcases hm with h | h
        · rw [← ClosedPolygon.pt_zero] at h
          have := pt_injective S.poly r h
          linarith [ht₁'.1]
        · rw [← ClosedPolygon.pt_len] at h
          have := pt_injective S.poly r h
          linarith [ht₂'.2.1]
      rcases hr'_eq with rfl
      obtain ⟨tc, htc, hc_pt⟩ := ClosedPolygon.mem_edge_iff.1 (hr' (left_mem_segment ℝ c d))
      obtain ⟨td, htd, hd_pt⟩ := ClosedPolygon.mem_edge_iff.1 (hr' (right_mem_segment ℝ c d))
      have htc_T : tc ∈ T r' := (hmem_T r' tc).2 ⟨htc.1, htc.2, hc_pt ▸ hcd.2.1⟩
      have htd_T : td ∈ T r' := (hmem_T r' td).2 ⟨htd.1, htd.2, hd_pt ▸ hcd.2.2.1⟩
      have htcd_ne : tc ≠ td := fun h => hcd.1 (by rw [hc_pt, hd_pt, h])
      have hmid_btw_cd : min tc td < (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < max tc td := by
        rcases lt_or_gt_of_ne htcd_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          obtain ⟨tm, htm, heq⟩ := (mem_openSegment_pt_iff S.poly r' hlt mid).1
            (by rw [← hc_pt, ← hd_pt]; exact hmid_open_cd)
          exact (pt_injective S.poly r' heq).symm ▸ htm
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          obtain ⟨tm, htm, heq⟩ := (mem_openSegment_pt_iff S.poly r' hgt mid).1
            (by rw [← hc_pt, ← hd_pt, openSegment_symm]; exact hmid_open_cd)
          exact (pt_injective S.poly r' heq).symm ▸ htm
      have hnot_in_cd : ∀ v ∈ Vset P, ∀ tv : ℝ, 0 ≤ tv → tv ≤ S.poly.len r' →
          v = S.poly.pt r' tv → ¬ (min tc td < tv ∧ tv < max tc td) := by
        intro v hvV tv _ _ hv_pt hbtw
        have hv_open : v ∈ openSegment ℝ c d := by
          rcases lt_or_gt_of_ne htcd_ne with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hbtw
            rw [hc_pt, hd_pt, mem_openSegment_pt_iff S.poly r' hlt]
            exact ⟨tv, hbtw, hv_pt⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hbtw
            rw [openSegment_symm, hc_pt, hd_pt, mem_openSegment_pt_iff S.poly r' hgt]
            exact ⟨tv, hbtw, hv_pt⟩
        exact Set.disjoint_left.1 hcd.2.2.2.2 hv_open hvV
      have hmid1 : t₁ < (t₁ + t₂) / 2 := by linarith
      have hmid2 : (t₁ + t₂) / 2 < t₂ := by linarith
      have hmin_eq : min tc td = t₁ := by
        rcases lt_trichotomy (min tc td) t₁ with h | h | h
        · exfalso; exact hnot_in_cd a ht₁'.2.2 t₁ ht₁'.1 ht₁'.2.1 rfl
            ⟨h, lt_trans hmid1 hmid_btw_cd.2⟩
        · exact h
        · exfalso
          rcases min_cases tc td with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hgap tc htc_T ⟨hm ▸ h, hm ▸ lt_trans hmid_btw_cd.1 hmid2⟩
          · exact hgap td htd_T ⟨hm ▸ h, hm ▸ lt_trans hmid_btw_cd.1 hmid2⟩
      have hmax_eq : max tc td = t₂ := by
        rcases lt_trichotomy (max tc td) t₂ with h | h | h
        · exfalso
          rcases max_cases tc td with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hgap tc htc_T ⟨hm ▸ lt_trans hmid1 hmid_btw_cd.2, hm ▸ h⟩
          · exact hgap td htd_T ⟨hm ▸ lt_trans hmid1 hmid_btw_cd.2, hm ▸ h⟩
        · exact h
        · exfalso; exact hnot_in_cd b ht₂'.2.2 t₂ ht₂'.1 ht₂'.2.1 rfl
            ⟨lt_trans hmid_btw_cd.1 hmid2, h⟩
      have hpair_eq : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        rcases le_or_gt tc td with hle | hgt
        · rw [min_eq_left hle] at hmin_eq; rw [max_eq_right hle] at hmax_eq
          exact Or.inl ⟨by rw [hc_pt, hmin_eq], by rw [hd_pt, hmax_eq]⟩
        · rw [min_eq_right hgt.le] at hmin_eq; rw [max_eq_left hgt.le] at hmax_eq
          exact Or.inr ⟨by rw [hd_pt, hmin_eq], by rw [hc_pt, hmax_eq]⟩
      rw [elemCount_eq_of_endpoints P hpair_eq, hcd_cnt]
    -- Helper: consecutive elements of `ts_init r` (and `last` to `S.poly.len r`) are gap-free in `T r`.
    have hts_gap : ∀ (r : ZMod N) (j : ℕ) (hj : j < (ts_init r).length),
        ∃ t₂ ∈ T r, (ts_init r)[j]'hj < t₂ ∧
          (∀ s ∈ T r, ¬ ((ts_init r)[j]'hj < s ∧ s < t₂)) ∧
          (if h1 : j + 1 < (ts_init r).length then t₂ = (ts_init r)[j + 1]'h1
           else t₂ = S.poly.len r) := by
      intro r j hj
      set t₁ := (ts_init r)[j]'hj
      have ht₁_prop := hts_init_lt r t₁ (List.getElem_mem hj)
      by_cases h1 : j + 1 < (ts_init r).length
      · set t₂ := (ts_init r)[j + 1]'h1
        have ht₂_mem : t₂ ∈ ts_init r := List.getElem_mem h1
        have ht₂_T : t₂ ∈ T r := (Finset.mem_erase.1 ((Finset.mem_sort (r := (· ≤ ·))).1 ht₂_mem)).2
        have h12 : t₁ < t₂ :=
          List.pairwise_iff_getElem.1 (hts_init_strict r) j (j + 1) hj h1 (Nat.lt_succ_self j)
        refine ⟨t₂, ht₂_T, h12, fun s hsT hs => ?_, by simp [h1, t₂]⟩
        have hs_lt_len : s < S.poly.len r := lt_trans hs.2 (hts_init_lt r t₂ ht₂_mem).2.1
        have hs_mem : s ∈ ts_init r := by
          rw [Finset.mem_sort, Finset.mem_erase]; exact ⟨hs_lt_len.ne, hsT⟩
        obtain ⟨m, hm, hsm⟩ := List.getElem_of_mem hs_mem
        have hj_lt_m : j < m := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.1 hle) with rfl | hlt
          · exact hs.1.ne hsm
          · have := List.pairwise_iff_getElem.1 (hts_init_strict r) m j hm hj hlt
            linarith [hs.1, hsm]
        have hm_lt_j1 : m < j + 1 := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.1 hle) with rfl | hlt
          · exact hs.2.ne hsm.symm
          · have := List.pairwise_iff_getElem.1 (hts_init_strict r) (j + 1) m h1 hm hlt
            linarith [hs.2, hsm]
        omega
      · refine ⟨S.poly.len r, hlen_T r, ht₁_prop.2.1, fun s hsT hs => ?_, by simp [h1]⟩
        have hs_mem : s ∈ ts_init r := by
          rw [Finset.mem_sort, Finset.mem_erase]; exact ⟨hs.2.ne, hsT⟩
        obtain ⟨m, hm, hsm⟩ := List.getElem_of_mem hs_mem
        have hle : m ≤ j := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hs.1.ne hsm
        · have := List.pairwise_iff_getElem.1 (hts_init_strict r) m j hm hj hlt
          linarith [hs.1, hsm]
    -- Show every consecutive pair in `cyc` has `ElemCount P = 1`.
    have hcyc_adj : ∀ k : Fin L,
        ElemCount P (cyc k) (cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) = 1 := by
      intro k
      obtain ⟨gIdx, hgIdx, j, hj, hk_idx, hk_get⟩ := flatten_decomp gs k.1 k.2
      have hnxt := flatten_next_eq gs hgs_ne hgIdx hj
      have hgIdx' : gIdx < N := hgs_len ▸ hgIdx
      let r : ZMod N := (gIdx : ZMod N)
      have hgs_g : gs[gIdx]'hgIdx = (ts_init r).map (S.poly.pt r) := by simp [gs, pts, r]
      have hj' : j < (ts_init r).length := by
        have := hj; rw [hgs_g, List.length_map] at this; exact this
      set t₁ := (ts_init r)[j]'hj'
      have ht₁_T : t₁ ∈ T r := (Finset.mem_erase.1 ((Finset.mem_sort (r := (· ≤ ·))).1
        (List.getElem_mem hj'))).2
      obtain ⟨t₂, ht₂_T, h12, hgap, ht₂_eq⟩ := hts_gap r j hj'
      have hcur_eq : cyc k = S.poly.pt r t₁ := by
        change L_list[k.1] = _
        rw [hk_get]; simp [hgs_g, t₁]
      have hnxt_eq : cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩ = S.poly.pt r t₂ := by
        have hmod_eq : (k.1 + 1) % L = ((gs.take gIdx).flatten.length + j + 1) % gs.flatten.length := by
          rw [hk_idx]
        dsimp only [cyc]
        have hget_nxt : L_list[(k.1 + 1) % L]'(Nat.mod_lt _ k.pos) =
            gs.flatten[((gs.take gIdx).flatten.length + j + 1) % gs.flatten.length]'
              (Nat.mod_lt _ (by have := k.2; dsimp [L, L_list] at *; omega)) := by
          congr 1
        rw [hget_nxt, hnxt]
        by_cases h1 : j + 1 < (ts_init r).length
        · have h1' : j + 1 < gs[gIdx].length := by rw [hgs_g, List.length_map]; exact h1
          simp only [h1'] at ht₂_eq ⊢
          simp only [h1, ↓reduceDIte] at ht₂_eq
          simp [hgs_g, ht₂_eq]
        · have h1' : ¬ j + 1 < gs[gIdx].length := by rw [hgs_g, List.length_map]; exact h1
          simp only [h1', ↓reduceDIte]
          simp only [h1, ↓reduceDIte] at ht₂_eq
          have hg1_lt : (gIdx + 1) % gs.length < N := by rw [hgs_len]; exact Nat.mod_lt _ (by omega)
          let k₁ : Fin N := ⟨(gIdx + 1) % gs.length, hg1_lt⟩
          have hr1 : (k₁.1 : ZMod N) = r + 1 := by
            dsimp [k₁]; rw [hgs_len, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
          have hgs_next : gs[(gIdx + 1) % gs.length]'(Nat.mod_lt _ (by omega)) = pts k₁ := by
            simp [gs, k₁]
          simp only [hgs_next, pts, hr1, List.getElem_map, hts_init_head (r + 1), ClosedPolygon.pt_zero]
          rw [ht₂_eq, ClosedPolygon.pt_len]
      rw [hcur_eq, hnxt_eq]
      exact hgap_elem r t₁ t₂ ht₁_T ht₂_T h12 hgap
    -- Show every exposed segment appears as a consecutive pair of `cyc`.
    have hcyc_cov : ∀ a b : Plane, ElemCount P a b = 1 → ∃ k : Fin L,
        (a = cyc k ∧ b = cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) ∨
        (b = cyc k ∧ a = cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) := by
      intro a b hcnt
      obtain ⟨i₀, e₀, he₀⟩ := elemCount_eq_one_witness hcnt
      have hseg_S : segment ℝ a b ⊆ S.carrier := by
        rw [← hfr_eq]; exact segment_subset_frontier_of_elemCount_eq_one P hdisj hcnt
      obtain ⟨r, hr⟩ := segment_subset_edge_of_subset_carrier S he₀.1 hseg_S
      set mid : Plane := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hmid_open : mid ∈ openSegment ℝ a b := by
        rw [openSegment_eq_image ℝ]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [mid]; norm_num⟩
      have hmid_r : mid ∈ S.poly.edge r := hr (openSegment_subset_segment ℝ _ _ hmid_open)
      obtain ⟨tm, htm, hmid_pt⟩ := ClosedPolygon.mem_edge_iff.1 hmid_r
      have hmid_nV : mid ∉ Vset P := Set.disjoint_left.1 he₀.2.2.2.2 hmid_open
      have htm_pos : 0 < tm := lt_of_le_of_ne htm.1 (by
        intro htm0; rw [← htm0, ClosedPolygon.pt_zero] at hmid_pt
        exact hmid_nV (hmid_pt ▸ hvert_V r))
      have htm_lt : tm < S.poly.len r := lt_of_le_of_ne htm.2 (by
        intro htmL; rw [htmL, ClosedPolygon.pt_len] at hmid_pt
        exact hmid_nV (hmid_pt ▸ hvert_V (r + 1)))
      let T_le := (T r).filter (· ≤ tm)
      have hTle_ne : T_le.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0_T r, htm.1⟩⟩
      set t₁ := T_le.max' hTle_ne
      have ht₁_mem := Finset.mem_filter.1 (T_le.max'_mem hTle_ne)
      have ht₁_lt_tm : t₁ < tm := lt_of_le_of_ne ht₁_mem.2 (fun h => by
        have ht₁_V := ((hmem_T r t₁).1 ht₁_mem.1).2.2
        rw [h, ← hmid_pt] at ht₁_V
        exact hmid_nV ht₁_V)
      have ht₁_lt_len : t₁ < S.poly.len r := lt_trans ht₁_lt_tm htm_lt
      have ht₁_init : t₁ ∈ ts_init r := by
        rw [Finset.mem_sort, Finset.mem_erase]; exact ⟨ht₁_lt_len.ne, ht₁_mem.1⟩
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ht₁_init
      obtain ⟨t₂, ht₂_T, h12, _, ht₂_eq⟩ := hts_gap r j hj
      have htm_lt_t₂ : tm < t₂ := by
        by_contra hle
        have ht₂_le_tm : t₂ ≤ tm := not_lt.1 hle
        have ht₂_le_t₁ : t₂ ≤ t₁ := T_le.le_max' t₂ (Finset.mem_filter.2 ⟨ht₂_T, ht₂_le_tm⟩)
        rw [← hj_eq] at ht₂_le_t₁
        linarith
      have hmid_open_12 : mid ∈ openSegment ℝ (S.poly.pt r t₁) (S.poly.pt r t₂) := by
        rw [hmid_pt, mem_openSegment_pt_iff S.poly r (hj_eq ▸ h12)]
        exact ⟨tm, ⟨ht₁_lt_tm, htm_lt_t₂⟩, rfl⟩
      -- Map `(r, j)` back to `k : Fin L`.
      let gIdx := r.val
      have hgIdx : gIdx < gs.length := by rw [hgs_len]; exact ZMod.val_lt r
      have hr_cast : (gIdx : ZMod N) = r := ZMod.natCast_zmod_val r
      have hgs_g : gs[gIdx]'hgIdx = (ts_init r).map (S.poly.pt r) := by simp [gs, pts, hr_cast]
      have hj' : j < gs[gIdx].length := by rw [hgs_g, List.length_map]; exact hj
      obtain ⟨hk_lt, hk_get⟩ := flatten_at gs gIdx hgIdx j hj'
      let k : Fin L := ⟨(gs.take gIdx).flatten.length + j, hk_lt⟩
      have hnxt := flatten_next_eq gs hgs_ne hgIdx hj'
      have hk_cur : cyc k = S.poly.pt r t₁ := by
        change L_list[k.1] = _
        rw [hk_get]; simp [hgs_g, hj_eq]
      have hk_nxt : cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩ = S.poly.pt r t₂ := by
        dsimp only [cyc]
        have hget_nxt : L_list[(k.1 + 1) % L]'(Nat.mod_lt _ k.pos) =
            gs.flatten[((gs.take gIdx).flatten.length + j + 1) % gs.flatten.length]'
              (Nat.mod_lt _ (by have := hk_lt; dsimp [L, L_list] at *; omega)) := rfl
        rw [hget_nxt, hnxt]
        by_cases h1 : j + 1 < (ts_init r).length
        · have h1' : j + 1 < gs[gIdx].length := by rw [hgs_g, List.length_map]; exact h1
          simp only [h1'] at ht₂_eq ⊢
          simp only [h1, ↓reduceDIte] at ht₂_eq
          simp [hgs_g, ht₂_eq]
        · have h1' : ¬ j + 1 < gs[gIdx].length := by rw [hgs_g, List.length_map]; exact h1
          simp only [h1', ↓reduceDIte]
          simp only [h1, ↓reduceDIte] at ht₂_eq
          have hg1_lt : (gIdx + 1) % gs.length < N := by rw [hgs_len]; exact Nat.mod_lt _ (by omega)
          let k₁ : Fin N := ⟨(gIdx + 1) % gs.length, hg1_lt⟩
          have hr1 : (k₁.1 : ZMod N) = r + 1 := by
            dsimp [k₁]; rw [hgs_len, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, hr_cast]
          have hgs_next : gs[(gIdx + 1) % gs.length]'(Nat.mod_lt _ (by omega)) = pts k₁ := by
            simp [gs, k₁]
          simp only [hgs_next, pts, hr1, List.getElem_map, hts_init_head (r + 1), ClosedPolygon.pt_zero]
          rw [ht₂_eq, ClosedPolygon.pt_len]
      have hcnt_k := hcyc_adj k
      obtain ⟨ik, ek, hek⟩ := elemCount_eq_one_witness hcnt_k
      have hmid_open_k : mid ∈ openSegment ℝ (cyc k) (cyc ⟨(k.1 + 1) % L, Nat.mod_lt _ k.pos⟩) := by
        rw [hk_cur, hk_nxt]; exact hmid_open_12
      rcases openSegment_eq_or_disjoint_of_onSomeEdge P hdisj he₀ hek with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | hdisj_k
      · exact ⟨k, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨k, Or.inr ⟨h2, h1⟩⟩
      · exact absurd hmid_open_k (Set.disjoint_left.1 hdisj_k hmid_open)
    exact ⟨L, cyc, hL_ge, hcyc_inj, hcyc_adj, hcyc_cov⟩
  · rintro ⟨L, cyc, hL, hinj, hadj, hcov⟩
    obtain ⟨S, hS_car⟩ := exists_simplePolygon_of_exposed_ring P hdisj hL cyc hinj hadj
    have hfr_eq : frontier U = S.carrier := by
      rw [hS_car]
      apply Set.Subset.antisymm
      · intro x hx
        rw [frontier_eq_union_elemCount_eq_one P hdisj] at hx
        obtain ⟨a, b, hcnt, hxab⟩ := hx
        obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcov a b hcnt
        · exact Set.mem_iUnion.2 ⟨k, hxab⟩
        · exact Set.mem_iUnion.2 ⟨k, by rwa [segment_symm] at hxab⟩
      · rw [Set.iUnion_subset_iff]
        intro k
        exact segment_subset_frontier_of_elemCount_eq_one P hdisj (hadj k)
    exact ⟨S, (simplePolygon_of_frontier_eq_carrier hn P S hfr_eq).1.symm⟩

end CycleCriterion

/-! ## 4. Hole-Free Topological Equivalence -/

section HoleFreeEquiv

lemma isConnected_ball_diff_ray (v b₀ : Plane) (hb : b₀ ≠ v) {δ : ℝ} (hδ : 0 < δ)
    (hδb : δ ≤ ‖b₀ - v‖) : IsConnected (ball v δ \ segment ℝ v b₀) := by
  set u := Plane.dir (b₀ - v)
  have hu_dir : Plane.IsDirection u := isDirection_dir (sub_ne_zero.2 hb)
  have hu_norm : ‖u‖ = 1 := hu_dir.norm
  have hba_eq : b₀ - v = ‖b₀ - v‖ • u := by
    simp only [u, dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hb)), one_smul]
  let Hpos : Set Plane := ball v δ ∩ {y | 0 < det u (y - v)}
  let Hneg : Set Plane := ball v δ ∩ {y | det u (y - v) < 0}
  let Hback : Set Plane := ball v δ ∩ {y | coordAlong v u y < 0}
  have hlin_det : IsLinearMap ℝ (fun y : Plane => det u y) := isLinearMap_det_right u
  have hlin_in : IsLinearMap ℝ (fun y : Plane => inner ℝ u y) :=
    ⟨fun x y => inner_add_right u x y, fun c x => inner_smul_right u x c⟩
  have hHpos_conv : Convex ℝ Hpos := by
    have heq : {y : Plane | 0 < det u (y - v)} = {y : Plane | det u v < det u y} := by
      ext y; simp only [mem_setOf_eq, det, PiLp.sub_apply]
      constructor <;> intro h <;> linarith
    rw [show Hpos = ball v δ ∩ {y | det u v < det u y} by rw [← heq]]
    exact (convex_ball v δ).inter (convex_halfSpace_gt hlin_det (det u v))
  have hHneg_conv : Convex ℝ Hneg := by
    have heq : {y : Plane | det u (y - v) < 0} = {y : Plane | det u y < det u v} := by
      ext y; simp only [mem_setOf_eq, det, PiLp.sub_apply]
      constructor <;> intro h <;> linarith
    rw [show Hneg = ball v δ ∩ {y | det u y < det u v} by rw [← heq]]
    exact (convex_ball v δ).inter (convex_halfSpace_lt hlin_det (det u v))
  have hHback_conv : Convex ℝ Hback := by
    have heq : {y : Plane | coordAlong v u y < 0} = {y : Plane | inner ℝ u y < inner ℝ u v} := by
      ext y
      simp only [mem_setOf_eq, coordAlong, inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [show Hback = ball v δ ∩ {y | inner ℝ u y < inner ℝ u v} by rw [← heq]]
    exact (convex_ball v δ).inter (convex_halfSpace_lt hlin_in (inner ℝ u v))
  have hball_quad : ∀ s : ℝ, |s| = δ / 4 →
      v - (δ / 4) • u + s • perp u ∈ ball v δ := by
    intro s hs
    rw [mem_ball, dist_eq_norm, show v - (δ / 4) • u + s • perp u - v = (-(δ / 4)) • u + s • perp u by module]
    calc ‖(-(δ / 4)) • u + s • perp u‖
      _ ≤ ‖(-(δ / 4)) • u‖ + ‖s • perp u‖ := norm_add_le _ _
      _ = δ / 4 + δ / 4 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by linarith), hs, norm_perp, hu_norm, mul_one]
      _ < δ := by linarith
  have hw1_pos : v - (δ / 4) • u + (δ / 4) • perp u ∈ Hpos := by
    refine ⟨hball_quad (δ / 4) (abs_of_pos (by linarith)), ?_⟩
    rw [mem_setOf_eq, show v - (δ / 4) • u + (δ / 4) • perp u - v = (-(δ / 4)) • u + (δ / 4) • perp u by module,
      det_add_right, det_smul_right, det_self, mul_zero, zero_add, det_smul_right, det_perp_self,
      hu_norm, one_pow, mul_one]
    linarith
  have hw1_back : v - (δ / 4) • u + (δ / 4) • perp u ∈ Hback := by
    refine ⟨hw1_pos.1, ?_⟩
    rw [mem_setOf_eq, coordAlong,
      show v - (δ / 4) • u + (δ / 4) • perp u - v = (-(δ / 4)) • u + (δ / 4) • perp u by module,
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, inner_perp_self, mul_zero, add_zero]
    linarith
  have hw2_neg : v - (δ / 4) • u - (δ / 4) • perp u ∈ Hneg := by
    have hmem : v - (δ / 4) • u + (-(δ / 4)) • perp u ∈ ball v δ :=
      hball_quad (-(δ / 4)) (by rw [abs_neg, abs_of_pos (by linarith)])
    refine ⟨by simpa [sub_eq_add_neg, neg_smul] using hmem, ?_⟩
    rw [mem_setOf_eq, show v - (δ / 4) • u - (δ / 4) • perp u - v = (-(δ / 4)) • u + (-(δ / 4)) • perp u by module,
      det_add_right, det_smul_right, det_self, mul_zero, zero_add, det_smul_right, det_perp_self,
      hu_norm, one_pow, mul_one]
    linarith
  have hw2_back : v - (δ / 4) • u - (δ / 4) • perp u ∈ Hback := by
    refine ⟨hw2_neg.1, ?_⟩
    rw [mem_setOf_eq, coordAlong,
      show v - (δ / 4) • u - (δ / 4) • perp u - v = (-(δ / 4)) • u + (-(δ / 4)) • perp u by module,
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, inner_perp_self, mul_zero, add_zero]
    linarith
  have hcov : ball v δ \ segment ℝ v b₀ = (Hpos ∪ Hback) ∪ Hneg := by
    ext y
    simp only [Hpos, Hneg, Hback, Set.mem_sdiff, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨hyb, hynseg⟩
      rcases lt_trichotomy (det u (y - v)) 0 with hneg | hzero | hpos
      · exact Or.inr ⟨hyb, hneg⟩
      · left
        right
        refine ⟨hyb, ?_⟩
        by_contra hge
        push Not at hge
        have hy_decomp := frame_decomp hu_dir v y
        have hca_zero : coordAcross v u y = 0 := hzero
        rw [hca_zero, zero_smul, add_zero] at hy_decomp
        set t := coordAlong v u y
        have hnorm_lt : |t| < δ := by
          have h1 : ‖y - v‖ = |t| := by
            conv_lhs => rw [hy_decomp]
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
          rw [← h1, ← dist_eq_norm]
          exact mem_ball.1 hyb
        have hbn_pos : 0 < ‖b₀ - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
        have ht_le : t ≤ ‖b₀ - v‖ := le_trans (le_abs_self t) (le_trans hnorm_lt.le hδb)
        apply hynseg
        rw [segment_eq_image' ℝ]
        refine ⟨t / ‖b₀ - v‖, ⟨div_nonneg hge hbn_pos.le, (div_le_one hbn_pos).2 ht_le⟩, ?_⟩
        dsimp only
        have h1 : (t / ‖b₀ - v‖) • (b₀ - v) = t • u := by
          nth_rw 2 [hba_eq]
          rw [smul_smul, div_mul_cancel₀ _ hbn_pos.ne']
        rw [h1, ← hy_decomp]
      · exact Or.inl (Or.inl ⟨hyb, hpos⟩)
    · rintro ((⟨hyb, hy⟩ | ⟨hyb, hy⟩) | ⟨hyb, hy⟩)
      · refine ⟨hyb, fun hyseg => ?_⟩
        rw [segment_eq_image' ℝ] at hyseg
        obtain ⟨t, _, rfl⟩ := hyseg
        rw [add_sub_cancel_left, hba_eq, smul_smul, det_smul_right, det_self, mul_zero] at hy
        exact lt_irrefl 0 hy
      · refine ⟨hyb, fun hyseg => ?_⟩
        rw [segment_eq_image' ℝ] at hyseg
        obtain ⟨t, ht, rfl⟩ := hyseg
        rw [coordAlong, add_sub_cancel_left, hba_eq, smul_smul, inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hy
        have h1 : 0 ≤ t * ‖b₀ - v‖ := mul_nonneg ht.1 (norm_nonneg _)
        linarith
      · refine ⟨hyb, fun hyseg => ?_⟩
        rw [segment_eq_image' ℝ] at hyseg
        obtain ⟨t, _, rfl⟩ := hyseg
        rw [add_sub_cancel_left, hba_eq, smul_smul, det_smul_right, det_self, mul_zero] at hy
        exact lt_irrefl 0 hy
  rw [hcov]
  refine ⟨⟨_, Or.inl (Or.inl hw1_pos)⟩, ?_⟩
  have h12 : IsPreconnected (Hpos ∪ Hback) := hHpos_conv.isPreconnected.union _ hw1_pos hw1_back hHback_conv.isPreconnected
  exact h12.union _ (Or.inr hw2_back) hw2_neg hHneg_conv.isPreconnected

/-- Every vertex incident to an exposed elementary segment has at least one other exposed neighbor. -/
lemma exists_ne_elemCount_eq_one {n : ℕ} (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt)
    {v b₀ : Plane} (hb₀ : ElemCount P v b₀ = 1) :
    ∃ b₁ : Plane, b₁ ≠ b₀ ∧ ElemCount P v b₁ = 1 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨i₀, e₀, he₀⟩ := elemCount_eq_one_witness hb₀
  have hbv : b₀ ≠ v := he₀.1.symm
  have hbv_pos : 0 < ‖b₀ - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hbv)
  let K_V : Set Plane := Vset P \ {v}
  have hKV_compact : IsCompact K_V := ((finite_Vset P).subset Set.sdiff_subset).isCompact
  have hv_nKV : v ∉ K_V := fun h => h.2 rfl
  let K_E : Set Plane := ⋃ p ∈ {p : Σ j : Fin n, ZMod ((P j).m + 3) |
      v ∉ (P p.1).poly.edge p.2}, (P p.1).poly.edge p.2
  have hKE_compact : IsCompact K_E :=
    (Set.toFinite _).isCompact_biUnion fun _ _ => isCompact_segment _ _
  have hv_nKE : v ∉ K_E := by
    simp only [K_E, Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
    intro p hp hvp; exact hp hvp
  obtain ⟨δ₀, hδ₀, hball_avoid⟩ := Plane.exists_ball_subset_diff isOpen_univ
    (hKV_compact.union hKE_compact) ⟨Set.mem_univ v, fun h => h.elim hv_nKV hv_nKE⟩
  set δ := min δ₀ ‖b₀ - v‖
  have hδ : 0 < δ := lt_min hδ₀ hbv_pos
  have hδb : δ ≤ ‖b₀ - v‖ := min_le_right _ _
  have hball_avoid' : ball v δ ⊆ Set.univ \ (K_V ∪ K_E) :=
    (ball_subset_ball (min_le_left _ _)).trans hball_avoid
  set U := ⋃ i : Fin n, (P i).polyRegion
  have hU_closed : IsClosed U := isClosed_iUnion_polyRegion P
  have hray_disj : Disjoint (ball v δ \ segment ℝ v b₀) (frontier U) := by
    rw [Set.disjoint_left]
    intro y ⟨hyb, hynseg⟩ hyfr
    rw [frontier_eq_union_elemCount_eq_one P hdisj] at hyfr
    obtain ⟨a, b, hcnt, hyab⟩ := hyfr
    obtain ⟨j, e, heab⟩ := elemCount_eq_one_witness hcnt
    have hye : y ∈ (P j).poly.edge e := heab.2.2.2.1 hyab
    have hve : v ∈ (P j).poly.edge e := by
      by_contra hnv
      exact (hball_avoid' hyb).2 (Or.inr (Set.mem_biUnion (show (⟨j, e⟩ : Σ k, ZMod ((P k).m + 3)) ∈
        {p | v ∉ (P p.1).poly.edge p.2} from hnv) hye))
    have hvab : v ∈ segment ℝ a b := by
      obtain ⟨ca, cb, hca0, hca1, hcb0, hcb1, hcab_ne, ha, hb⟩ := onSomeEdge_param heab
      obtain ⟨tv, htv, hv_pt⟩ := ClosedPolygon.mem_edge_iff.1 hve
      obtain ⟨ty, hty, hy_pt⟩ := ClosedPolygon.mem_edge_iff.1 hye
      have hseg_vy : segment ℝ v y ⊆ ball v δ :=
        (convex_ball v δ).segment_subset (Metric.mem_ball_self hδ) hyb
      have hnot_ball : ∀ w ∈ Vset P, w ∈ segment ℝ v y → w = v := by
        intro w hwV hwvy
        by_contra hwv
        exact (hball_avoid' (hseg_vy hwvy)).2 (Or.inl ⟨hwV, hwv⟩)
      have hy_in_range : min ca cb ≤ ty ∧ ty ≤ max ca cb := by
        rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          obtain ⟨t', ht', heq⟩ := (mem_segment_pt_iff (P j).poly e hlt.le y).1
            (by rw [← ha, ← hb]; exact hyab)
          rw [hy_pt] at heq
          exact (pt_injective (P j).poly e heq).symm ▸ ht'
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          obtain ⟨t', ht', heq⟩ := (mem_segment_pt_iff (P j).poly e hgt.le y).1
            (by rw [← ha, ← hb, segment_symm]; exact hyab)
          rw [hy_pt] at heq
          exact (pt_injective (P j).poly e heq).symm ▸ ht'
      have htv_range : min ca cb ≤ tv ∧ tv ≤ max ca cb := by
        constructor
        · by_contra hlt
          push Not at hlt
          have hle : tv ≤ min ca cb := hlt.le
          have hm_mem : (P j).poly.pt e (min ca cb) ∈ segment ℝ v y := by
            rw [hv_pt, hy_pt]
            rcases le_or_gt tv ty with hvy | hyv
            · rw [mem_segment_pt_iff (P j).poly e hvy]
              exact ⟨min ca cb, ⟨hle, by linarith [hy_in_range.1]⟩, rfl⟩
            · linarith [hy_in_range.1]
          have hm_V : (P j).poly.pt e (min ca cb) ∈ Vset P := by
            rcases min_cases ca cb with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm, ← ha]; exact heab.2.1
            · rw [hm, ← hb]; exact heab.2.2.1
          have heq := hnot_ball _ hm_V hm_mem
          rw [hv_pt] at heq
          linarith [pt_injective (P j).poly e heq]
        · by_contra hgt
          push Not at hgt
          have hge : max ca cb ≤ tv := hgt.le
          have hm_mem : (P j).poly.pt e (max ca cb) ∈ segment ℝ v y := by
            rw [hv_pt, hy_pt]
            rcases le_or_gt ty tv with hyv | hvy
            · rw [segment_symm, mem_segment_pt_iff (P j).poly e hyv]
              exact ⟨max ca cb, ⟨hy_in_range.2, hge⟩, rfl⟩
            · linarith [hy_in_range.2]
          have hm_V : (P j).poly.pt e (max ca cb) ∈ Vset P := by
            rcases max_cases ca cb with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm, ← ha]; exact heab.2.1
            · rw [hm, ← hb]; exact heab.2.2.1
          have heq := hnot_ball _ hm_V hm_mem
          rw [hv_pt] at heq
          linarith [pt_injective (P j).poly e heq]
      rw [hv_pt]
      rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
      · rw [ha, hb, mem_segment_pt_iff (P j).poly e hlt.le]
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at htv_range
        exact ⟨tv, htv_range, rfl⟩
      · rw [segment_symm, ha, hb, mem_segment_pt_iff (P j).poly e hgt.le]
        rw [min_eq_right hgt.le, max_eq_left hgt.le] at htv_range
        exact ⟨tv, htv_range, rfl⟩
    have hv_end : v = a ∨ v = b := by
      have hvab' := hvab
      rw [segment_eq_image ℝ] at hvab'
      obtain ⟨t, ⟨ht0, ht1⟩, hvt⟩ := hvab'
      by_cases ht0' : t = 0
      · left; simp only [ht0', sub_zero, zero_smul, one_smul, add_zero] at hvt; exact hvt.symm
      · by_cases ht1' : t = 1
        · right; simp only [ht1', sub_self, zero_smul, one_smul, zero_add] at hvt; exact hvt.symm
        · exfalso
          have hv_open : v ∈ openSegment ℝ a b := by
            rw [openSegment_eq_image ℝ]
            exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1'⟩, hvt⟩
          exact Set.disjoint_left.1 heab.2.2.2.2 hv_open he₀.2.1
    rcases hv_end with rfl | rfl
    · have hb_eq : b = b₀ := by by_contra hne; exact hnone b hne hcnt
      rw [hb_eq] at hyab
      exact hynseg hyab
    · have ha_eq : a = b₀ := by
        by_contra hne
        exact hnone a hne (elemCount_symm P a v ▸ hcnt)
      rw [ha_eq, segment_symm] at hyab
      exact hynseg hyab
  -- Now `z := v + (δ / 2) • dir (b₀ - v) ∈ openSegment ℝ v b₀ ⊆ frontier U`.
  set z := v + (δ / 2) • Plane.dir (b₀ - v)
  have hz_seg : z ∈ segment ℝ v b₀ := by
    rw [segment_eq_image' ℝ]
    refine ⟨(δ / 2) / ‖b₀ - v‖, ⟨by positivity, (div_le_one hbv_pos).2 (by linarith)⟩, ?_⟩
    dsimp only [z, Plane.dir]
    rw [smul_smul, div_eq_mul_inv, mul_comm (δ / 2) ‖b₀ - v‖⁻¹]
  have hz_fr : z ∈ frontier U := segment_subset_frontier_of_elemCount_eq_one P hdisj hb₀ hz_seg
  have hz_cl_int : z ∈ closure (interior U) := by
    have hzU : z ∈ U := hU_closed.closure_eq ▸ hz_fr.1
    rw [show U = ⋃ i : Fin n, (P i).polyRegion from rfl, iUnion_polyRegion_eq_closure_interior P] at hzU
    exact hzU
  have hz_cl_compl : z ∈ closure Uᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz_fr
    exact hz_fr.2
  have hball_z_sub : ball z (δ / 2) ⊆ ball v δ := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have hzv : dist z v = δ / 2 := by
      rw [dist_eq_norm, show z - v = (δ / 2) • Plane.dir (b₀ - v) by simp [z],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), (isDirection_dir (sub_ne_zero.2 hbv)).norm, mul_one]
    linarith [dist_triangle y z v]
  obtain ⟨y₁, hy₁_ball, hy₁_int⟩ := _root_.mem_closure_iff.1 hz_cl_int (ball z (δ / 2)) isOpen_ball
    (Metric.mem_ball_self (by linarith))
  obtain ⟨y₂, hy₂_ball, hy₂_compl⟩ := _root_.mem_closure_iff.1 hz_cl_compl (ball z (δ / 2)) isOpen_ball
    (Metric.mem_ball_self (by linarith))
  have hseg_fr : segment ℝ v b₀ ⊆ frontier U :=
    segment_subset_frontier_of_elemCount_eq_one P hdisj hb₀
  have hy₁_in : y₁ ∈ ball v δ \ segment ℝ v b₀ := ⟨hball_z_sub hy₁_ball, fun hy1 =>
    (hU_closed.frontier_eq ▸ hseg_fr hy1).2 hy₁_int⟩
  have hy₂_in : y₂ ∈ ball v δ \ segment ℝ v b₀ := ⟨hball_z_sub hy₂_ball, fun hy2 =>
    hy₂_compl (hU_closed.frontier_eq ▸ hseg_fr hy2).1⟩
  have hconn := isConnected_ball_diff_ray v b₀ hbv hδ hδb
  have hsub_cov : ball v δ \ segment ℝ v b₀ ⊆ interior U ∪ Uᶜ := by
    intro y hy
    have hnfr := Set.disjoint_left.1 hray_disj hy
    rw [hU_closed.frontier_eq] at hnfr
    by_cases hyU : y ∈ U
    · exact Or.inl (by_contra fun hnot => hnfr ⟨hyU, hnot⟩)
    · exact Or.inr hyU
  obtain ⟨w, _, hw_int, hw_compl⟩ := hconn.isPreconnected (interior U) Uᶜ
    isOpen_interior hU_closed.isOpen_compl hsub_cov ⟨y₁, hy₁_in, hy₁_int⟩ ⟨y₂, hy₂_in, hy₂_compl⟩
  exact hw_compl (interior_subset hw_int)

private lemma elemCount_eq_one_ne {n : ℕ} {P : Fin n → SimplePolygon} {a b : Plane}
    (h : ElemCount P a b = 1) : a ≠ b :=
  (elemCount_eq_one_witness h).choose_spec.choose_spec.1

private lemma elemCount_eq_one_mem_Vset {n : ℕ} {P : Fin n → SimplePolygon} {a b : Plane}
    (h : ElemCount P a b = 1) : a ∈ Vset P ∧ b ∈ Vset P :=
  let hw := (elemCount_eq_one_witness h).choose_spec.choose_spec
  ⟨hw.2.1, hw.2.2.1⟩

private lemma cycle_of_back_edge {n : ℕ} (P : Fin n → SimplePolygon)
    (path : List Plane) (hlen : 2 ≤ path.length) (hnd : path.Nodup)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < path.length),
      ElemCount P (path[j]'(by omega)) (path[j + 1]'hj) = 1)
    {w : Plane} (hw_ne_prev : w ≠ path[path.length - 2]'(by omega))
    (hw_adj : ElemCount P (path[path.length - 1]'(by omega)) w = 1)
    (hw_mem : w ∈ path) :
    ∃ L cyc, 3 ≤ L ∧ Function.Injective cyc ∧
      (∀ m : Fin L, ElemCount P (cyc m) (cyc ⟨(m.1 + 1) % L, Nat.mod_lt _ m.pos⟩) = 1) := by
  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hw_mem
  have hw_ne_u : w ≠ path[path.length - 1]'(by omega) := (elemCount_eq_one_ne hw_adj).symm
  have hidx_lt : idx + 2 < path.length := by
    by_contra hge
    have hcas : idx = path.length - 2 ∨ idx = path.length - 1 := by omega
    rcases hcas with rfl | rfl
    · exact hw_ne_prev hidx_eq.symm
    · exact hw_ne_u hidx_eq.symm
  let cycList := path.drop idx
  have hcyc_len : 3 ≤ cycList.length := by
    simp only [cycList, List.length_drop]; omega
  have hcyc_nd : cycList.Nodup := hnd.sublist (List.drop_sublist idx path)
  let cyc : Fin cycList.length → Plane := fun m => cycList[m.1]
  refine ⟨cycList.length, cyc, hcyc_len, ?_, ?_⟩
  · intro m₁ m₂ h
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.1 hcyc_nd h))
  · intro m
    dsimp only [cyc]
    by_cases hm1 : m.1 + 1 < cycList.length
    · have hmod : (m.1 + 1) % cycList.length = m.1 + 1 := Nat.mod_eq_of_lt hm1
      simp only [hmod, cycList, List.getElem_drop]
      exact hadj (idx + m.1) (by simp only [cycList, List.length_drop] at hm1; omega)
    · have hmeq : m.1 = cycList.length - 1 := by omega
      have hmod : (m.1 + 1) % cycList.length = 0 := by
        rw [hmeq, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, cycList, List.getElem_drop, add_zero, hidx_eq]
      have hlast_idx : idx + m.1 = path.length - 1 := by
        simp only [cycList, List.length_drop] at hmeq; omega
      have hlast_pt : path[idx + m.1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1
      rw [hlast_pt]
      exact hw_adj

/-- Any finite nonempty interior-disjoint polygon family has a simple cycle of exposed boundary
segments, yielding a `SimplePolygon` whose carrier lies inside `frontier (⋃ i, (P i).polyRegion)`. -/
lemma exists_simplePolygon_carrier_subset_frontier {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    ∃ S : SimplePolygon, S.carrier ⊆ frontier (⋃ i : Fin n, (P i).polyRegion) := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  have hU_closed : IsClosed U := isClosed_iUnion_polyRegion P
  have hU_bdd : IsBounded U := isBounded_iUnion_polyRegion P
  have hU_ne : U.Nonempty := (nonempty_interior_iUnion_polyRegion hn P).mono interior_subset
  have hfr_ne : (frontier U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hint_eq : interior U = U := by
      apply Set.Subset.antisymm interior_subset
      intro x hxU
      by_contra hnx
      have : x ∈ frontier U := by rw [hU_closed.frontier_eq]; exact ⟨hxU, hnx⟩
      rw [hempty] at this
      exact this
    have hU_open : IsOpen U := hint_eq ▸ isOpen_interior
    have hcompl_empty : (Set.univ ∩ Uᶜ).Nonempty → False := by
      intro hne
      obtain ⟨z, _, hzU, hzc⟩ := isPreconnected_univ U Uᶜ hU_open hU_closed.isOpen_compl
        (fun x _ => by_cases (fun h => Or.inl h) (fun h => Or.inr h))
        ⟨hU_ne.some, Set.mem_univ _, hU_ne.some_mem⟩ hne
      exact hzc hzU
    have hU_univ : U = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      by_contra hnx
      exact hcompl_empty ⟨x, Set.mem_univ x, hnx⟩
    exact not_isBounded_univ_plane (hU_univ ▸ hU_bdd)
  obtain ⟨x₀, hx₀⟩ := hfr_ne
  rw [frontier_eq_union_elemCount_eq_one P hdisj] at hx₀
  obtain ⟨a₀, b₀, hab₀, _⟩ := hx₀
  classical
  let Vfin : Finset Plane := (finite_Vset P).toFinset
  have hwalk : ∀ (k : ℕ) (path : List Plane),
      Vfin.card - path.length ≤ k →
      2 ≤ path.length → path.Nodup →
      (∀ p ∈ path, p ∈ Vset P) →
      (∀ (j : ℕ) (hj : j + 1 < path.length),
        ElemCount P (path[j]'(by omega)) (path[j + 1]'hj) = 1) →
      ∃ L cyc, 3 ≤ L ∧ Function.Injective cyc ∧
        (∀ m : Fin L, ElemCount P (cyc m) (cyc ⟨(m.1 + 1) % L, Nat.mod_lt _ m.pos⟩) = 1) := by
    intro k
    induction k with
    | zero =>
      intro path hk hlen hnd hmem hadj
      have hlen_le : path.length ≤ Vfin.card := by
        have hsub : path.toFinset ⊆ Vfin := fun p hp => by
          rw [Set.Finite.mem_toFinset]
          exact hmem p (List.mem_toFinset.1 hp)
        calc path.length = path.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ Vfin.card := Finset.card_le_card hsub
      have hlen_eq : path.length = Vfin.card := by omega
      have hlast_eq : path.length - 2 + 1 = path.length - 1 := by omega
      have hadj_last : ElemCount P (path[path.length - 2]'(by omega)) (path[path.length - 1]'(by omega)) = 1 := by
        simpa only [hlast_eq] using hadj (path.length - 2) (by omega)
      obtain ⟨w, hw_ne, hw_adj⟩ := exists_ne_elemCount_eq_one P hdisj (elemCount_symm P _ _ ▸ hadj_last)
      have hw_mem : w ∈ path := by
        by_contra hnw
        have hsub : (w :: path).toFinset ⊆ Vfin := fun p hp => by
          rw [Set.Finite.mem_toFinset]
          rcases List.mem_cons.1 (List.mem_toFinset.1 hp) with rfl | hp'
          · exact (elemCount_eq_one_mem_Vset hw_adj).2
          · exact hmem p hp'
        have hnd' : (w :: path).Nodup := List.nodup_cons.2 ⟨hnw, hnd⟩
        have hle' := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd', List.length_cons, hlen_eq] at hle'
        omega
      exact cycle_of_back_edge P path hlen hnd hadj hw_ne hw_adj hw_mem
    | succ k ih =>
      intro path hk hlen hnd hmem hadj
      by_cases hle : Vfin.card - path.length ≤ k
      · exact ih path hle hlen hnd hmem hadj
      · have hlast_eq : path.length - 2 + 1 = path.length - 1 := by omega
        have hadj_last : ElemCount P (path[path.length - 2]'(by omega)) (path[path.length - 1]'(by omega)) = 1 := by
          simpa only [hlast_eq] using hadj (path.length - 2) (by omega)
        obtain ⟨w, hw_ne, hw_adj⟩ := exists_ne_elemCount_eq_one P hdisj (elemCount_symm P _ _ ▸ hadj_last)
        by_cases hw_mem : w ∈ path
        · exact cycle_of_back_edge P path hlen hnd hadj hw_ne hw_adj hw_mem
        · refine ih (path ++ [w]) (by simp; omega) (by simp; omega) ?_ ?_ ?_
          · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton w, fun x hx y hy heq => by
              simp only [List.mem_singleton] at hy; subst hy; exact hw_mem (heq ▸ hx)⟩
          · intro p hp
            rcases List.mem_append.1 hp with hp' | hp'
            · exact hmem p hp'
            · simp only [List.mem_singleton] at hp'; subst hp'
              exact (elemCount_eq_one_mem_Vset hw_adj).2
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj_old : j + 1 < path.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hj_old]
              exact hadj j hj_old
            · have hjeq : j = path.length - 1 := by omega
              subst hjeq
              rw [List.getElem_append_left (by omega),
                List.getElem_append_right (by omega)]
              simpa [show path.length - 1 + 1 - path.length = 0 by omega] using hw_adj
  have hnd0 : [a₀, b₀].Nodup :=
    List.nodup_cons.2 ⟨by simp [elemCount_eq_one_ne hab₀], List.nodup_singleton _⟩
  have hmem0 : ∀ p ∈ [a₀, b₀], p ∈ Vset P := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (elemCount_eq_one_mem_Vset hab₀).1
    · exact (elemCount_eq_one_mem_Vset hab₀).2
  have hadj0 : ∀ (j : ℕ) (hj : j + 1 < ([a₀, b₀] : List Plane).length),
      ElemCount P ([a₀, b₀][j]'(by omega)) ([a₀, b₀][j + 1]'hj) = 1 := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hab₀
  obtain ⟨L, cyc, hL, hinj, hadj⟩ := hwalk (Vfin.card - 2) [a₀, b₀] le_rfl (by simp) hnd0 hmem0 hadj0
  obtain ⟨S, hS_car⟩ := exists_simplePolygon_of_exposed_ring P hdisj hL cyc hinj hadj
  refine ⟨S, ?_⟩
  rw [hS_car, Set.iUnion_subset_iff]
  intro m
  exact segment_subset_frontier_of_elemCount_eq_one P hdisj (hadj m)

/-- **Topological hole-free characterization**: `⋃ i, (P i).polyRegion` equals `S.polyRegion`
for some `SimplePolygon S` if and only if both `interior (⋃ i, (P i).polyRegion)` and
`(⋃ i, (P i).polyRegion)ᶜ` are connected. -/
theorem exists_simplePolygon_iff_holeFree {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SimplePolygon)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt) :
    (∃ S : SimplePolygon, S.polyRegion = ⋃ i : Fin n, (P i).polyRegion) ↔
      IsConnected (interior (⋃ i : Fin n, (P i).polyRegion)) ∧
      IsConnected (⋃ i : Fin n, (P i).polyRegion)ᶜ := by
  set U := ⋃ i : Fin n, (P i).polyRegion
  constructor
  · rintro ⟨S, hS⟩
    rw [← hS, S.interior_polyRegion_eq]
    exact ⟨S.isConnected_polyInt, S.isConnected_compl_polyRegion⟩
  · rintro ⟨hInt, hCompl⟩
    obtain ⟨C, hC_sub⟩ := exists_simplePolygon_carrier_subset_frontier hn P hdisj
    have hU_closed : IsClosed U := isClosed_iUnion_polyRegion P
    have hU_bdd : IsBounded U := isBounded_iUnion_polyRegion P
    have hC_disj_int : Disjoint C.carrier (interior U) := Set.disjoint_left.2 fun x hxC hxInt =>
      (hU_closed.frontier_eq ▸ hC_sub hxC).2 hxInt
    have hC_disj_compl : Disjoint C.carrier Uᶜ := Set.disjoint_left.2 fun x hxC hxComp =>
      hxComp (hU_closed.frontier_eq ▸ hC_sub hxC).1
    have hcov_compl : Uᶜ ⊆ C.polyInt ∪ Schoenflies.outside C.carrier := by
      intro x hx
      change x ∈ Schoenflies.inside C.carrier ∪ Schoenflies.outside C.carrier
      rw [Schoenflies.inside_union_outside]
      exact Set.disjoint_right.1 hC_disj_compl hx
    have hUcompl_sub_out : Uᶜ ⊆ Schoenflies.outside C.carrier := by
      rcases hCompl.isPreconnected.subset_or_subset C.isOpen_polyInt
          C.poly.isSeparating_carrier.isOpen_outside Schoenflies.disjoint_inside_outside hcov_compl with
        h_in | h_out
      · exfalso
        exact not_isBounded_compl_of_isBounded hU_bdd (C.isBounded_polyInt.subset h_in)
      · exact h_out
    have hC_int_sub : C.polyInt ⊆ interior U := by
      refine interior_maximal (fun x hxin => ?_) C.isOpen_polyInt
      by_contra hnxU
      exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hxin (hUcompl_sub_out hnxU)
    have hcov_int : interior U ⊆ C.polyInt ∪ Schoenflies.outside C.carrier := by
      intro x hx
      change x ∈ Schoenflies.inside C.carrier ∪ Schoenflies.outside C.carrier
      rw [Schoenflies.inside_union_outside]
      exact Set.disjoint_right.1 hC_disj_int hx
    have hInt_sub_C : interior U ⊆ C.polyInt := by
      rcases hInt.isPreconnected.subset_or_subset C.isOpen_polyInt
          C.poly.isSeparating_carrier.isOpen_outside Schoenflies.disjoint_inside_outside hcov_int with
        h_in | h_out
      · exact h_in
      · exfalso
        obtain ⟨z, hz⟩ := C.nonempty_polyInt
        exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hz (h_out (hC_int_sub hz))
    have hInt_eq : interior U = C.polyInt := Set.Subset.antisymm hInt_sub_C hC_int_sub
    have hU_eq : U = C.polyRegion := by
      rw [show U = ⋃ i : Fin n, (P i).polyRegion from rfl,
        iUnion_polyRegion_eq_closure_interior P, hInt_eq]
      rfl
    exact ⟨C, hU_eq.symm⟩

/-- Equivalence of `CONNHoleFree` and `CONNSimple` on every `ConnInstance`. -/
theorem connHoleFree_iff_connSimple (inst : ConnInstance) :
    CONNHoleFree.Accepted inst ↔ CONNSimple.Accepted inst := by
  constructor
  · rintro ⟨M, hdisj, hInt, hCompl⟩
    let P : Fin inst.n → SimplePolygon := fun i =>
      (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon
    have hdisj' : ∀ i j : Fin inst.n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt := by
      intro i j hij
      dsimp only [P]
      rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, (P i).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneRigidMotion.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    rw [← hreg] at hInt hCompl
    obtain ⟨S, hS⟩ := (exists_simplePolygon_iff_holeFree inst.hn P hdisj').2 ⟨hInt, hCompl⟩
    exact ⟨M, hdisj, S, hS.trans hreg⟩
  · exact CONNSimple.to_holeFree

/-- Equivalence of `CONNHoleFreeRefl` and `CONNSimpleRefl` on every `ConnInstance`. -/
theorem connHoleFreeRefl_iff_connSimpleRefl (inst : ConnInstance) :
    CONNHoleFreeRefl.Accepted inst ↔ CONNSimpleRefl.Accepted inst := by
  constructor
  · rintro ⟨M, hdisj, hInt, hCompl⟩
    let P : Fin inst.n → SimplePolygon := fun i =>
      (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon
    have hdisj' : ∀ i j : Fin inst.n, i ≠ j → Disjoint (P i).polyInt (P j).polyInt := by
      intro i j hij
      dsimp only [P]
      rw [PlaneIsometry.polyInt_mapSimplePolygon, PlaneIsometry.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, (P i).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneIsometry.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    rw [← hreg] at hInt hCompl
    obtain ⟨S, hS⟩ := (exists_simplePolygon_iff_holeFree inst.hn P hdisj').2 ⟨hInt, hCompl⟩
    exact ⟨M, hdisj, S, hS.trans hreg⟩
  · exact CONNSimpleRefl.to_holeFreeRefl

end HoleFreeEquiv

end ConnLean
