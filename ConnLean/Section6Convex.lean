import ConnLean.Consequences
import ConnLean.PolygonTopology
import ConnLean.FramePoly

/-!
# Section 6: Convex Pieces Always Connect into a Simple Polygon (Theorem 22)

This file upgrades `thm_convex_pieces` (from `ConnLean.Consequences`) to the full
simple-polygon statement of Theorem 22:

1. **Collinear vertex elimination (`PreClosedPolygon.toSimplePolygon`)**: Any cyclic
   simple polygonal boundary with `N ≥ 3` distinct vertices (allowing 180° collinear
   vertices) reduces to a `SimplePolygon` (wrapping `Schoenflies.ClosedPolygon m`)
   with the exact same carrier.
2. **Segment-in-edge lemma (`segment_subset_edge_of_subset_carrier`)**: Any nondegenerate
   line segment contained in the carrier of a `SimplePolygon` lies in a single edge.
3. **Gluing lemma (`glue_simplePolygon_along_segment`)**: Two interior-disjoint
   `SimplePolygon`s meeting in a single nondegenerate segment `segment ℝ a b` have a
   union that is again a `SimplePolygon`, with `W.polyRegion = U.polyRegion ∪ Q.polyRegion`
   and `W.polyInt = interior (U.polyRegion ∪ Q.polyRegion)`.
4. **Convex `SimplePolygon` → `ConvexPolygon` bridge (`SimplePolygon.toConvexPolygon`)**.
5. **Theorem 22 (`theorem_22_convex_simple_polygons`)**: Every finite nonempty family of
   convex `SimplePolygon`s admits a permutation and proper rigid motions placing them with
   pairwise disjoint interiors so that their union is a `SimplePolygon`, and adding the
   pieces one at a time, each new piece meets the preceding union in a single positive-length
   segment.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Part 1: Reversing a SimplePolygon and Collinear Vertex Elimination -/

lemma det_antisymm (u v : Plane) : det u v = -det v u := by
  simp only [det]; ring

/-- Reverse the cyclic vertex order of a `ClosedPolygon`. -/
def reverseClosedPolygon {m : ℕ} (P : ClosedPolygon m) : ClosedPolygon m where
  vertex i := P.vertex (-i)
  vertex_inj := P.vertex_inj.comp neg_injective
  edges_meet i j hij := by
    have hneg : -(i + 1) = -i - 1 := by ring
    have hnegj : -(j + 1) = -j - 1 := by ring
    have hne : -i - 1 ≠ -j - 1 := fun h => hij (by
      have : -i = -j := by linear_combination h
      exact neg_injective this)
    rw [hneg, hnegj, segment_symm ℝ (P.vertex (-i)), segment_symm ℝ (P.vertex (-j))]
    have h1 : (-i - 1) + 1 = -i := by ring
    have h2 : (-j - 1) + 1 = -j := by ring
    have hm := P.edges_meet (-i - 1) (-j - 1) hne
    rw [h1, h2] at hm
    intro x hx
    rcases hm hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  corner i := by
    have h1 : -(i - 1) = -i + 1 := by ring
    have h2 : -(i + 1) = -i - 1 := by ring
    rw [h1, h2, det_antisymm]
    exact neg_ne_zero.2 (P.corner (-i))

theorem carrier_reverseClosedPolygon {m : ℕ} (P : ClosedPolygon m) :
    (reverseClosedPolygon P).carrier = P.carrier := by
  ext x
  simp only [ClosedPolygon.carrier, ClosedPolygon.edge, reverseClosedPolygon, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-i - 1, ?_⟩
    rw [show (-i - 1) + 1 = -i by ring, segment_symm]
    simpa [show -(i + 1) = -i - 1 by ring] using hi
  · rintro ⟨j, hj⟩
    refine ⟨-(j + 1), ?_⟩
    rw [show -(j + 1) + 1 = -j by ring, neg_neg, segment_symm]
    simpa [show -(-(j + 1)) = j + 1 by ring] using hj

/-- Reverse the cyclic vertex order of a `SimplePolygon`, preserving its carrier, interior,
and region. -/
def SimplePolygon.reverse (P : SimplePolygon) : SimplePolygon where
  m := P.m
  poly := reverseClosedPolygon P.poly

theorem SimplePolygon.carrier_reverse (P : SimplePolygon) : P.reverse.carrier = P.carrier :=
  carrier_reverseClosedPolygon P.poly

theorem SimplePolygon.polyInt_reverse (P : SimplePolygon) : P.reverse.polyInt = P.polyInt := by
  simp only [SimplePolygon.polyInt, SimplePolygon.reverse, carrier_reverseClosedPolygon]

theorem SimplePolygon.polyRegion_reverse (P : SimplePolygon) : P.reverse.polyRegion = P.polyRegion := by
  simp only [SimplePolygon.polyRegion, SimplePolygon.polyInt_reverse]

/-! ### Collinear segment helpers in `Plane` -/

/-- If `det u v = 0` and `u ≠ 0`, then `v` is a scalar multiple of `u`. -/
lemma exists_smul_eq_of_det_eq_zero {u v : Plane} (hu : u ≠ 0) (hdet : det u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hcoord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  simp only [det] at hdet
  rcases hcoord with h0 | h1
  · refine ⟨v 0 / u 0, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · refine ⟨v 1 / u 1, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]; field_simp [h1]

/-- If three distinct points `a, b, c` are collinear (`det (a - b) (c - b) = 0`) and
`segment ℝ a b ∩ segment ℝ b c ⊆ {b}`, then `b ∈ openSegment ℝ a c` and
`segment ℝ a c = segment ℝ a b ∪ segment ℝ b c`. -/
lemma collinear_between_of_inter_subset {a b c : Plane} (hab : a ≠ b) (hcb : c ≠ b)
    (hdet : det (a - b) (c - b) = 0)
    (hinter : segment ℝ a b ∩ segment ℝ b c ⊆ {b}) :
    b ∈ openSegment ℝ a c ∧ segment ℝ a c = segment ℝ a b ∪ segment ℝ b c := by
  have hab0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have hcb0 : c - b ≠ 0 := sub_ne_zero.2 hcb
  obtain ⟨t, ht⟩ := exists_smul_eq_of_det_eq_zero hab0 hdet
  have ht_ne : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hcb0 ht
  have ht_neg : t < 0 := by
    by_contra hge
    push Not at hge
    have ht_pos : 0 < t := lt_of_le_of_ne hge ht_ne.symm
    set s := min (1 : ℝ) t
    have hs_pos : 0 < s := lt_min one_pos ht_pos
    have hs1 : s ≤ 1 := min_le_left _ _
    have hst : s ≤ t := min_le_right _ _
    set p := b + s • (a - b)
    have hp_ab : p ∈ segment ℝ a b := by
      rw [segment_symm, segment_eq_image' ℝ]
      exact ⟨s, ⟨hs_pos.le, hs1⟩, rfl⟩
    have hp_bc : p ∈ segment ℝ b c := by
      rw [segment_eq_image' ℝ]
      refine ⟨s / t, ⟨div_nonneg hs_pos.le ht_pos.le, (div_le_one ht_pos).2 hst⟩, ?_⟩
      simp only [p, ht, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
    have hp_eq : p = b := Set.mem_singleton_iff.1 (hinter ⟨hp_ab, hp_bc⟩)
    have : s • (a - b) = 0 := by
      have := congrArg (· - b) hp_eq
      simpa [p] using this
    rcases smul_eq_zero.1 this with hs0 | h0
    · linarith
    · exact hab0 h0
  have h1mt : 0 < 1 - t := by linarith
  have hb_open : b ∈ openSegment ℝ a c := by
    rw [openSegment_eq_image ℝ]
    refine ⟨1 / (1 - t), ⟨div_pos one_pos h1mt, (div_lt_one h1mt).2 (by linarith)⟩, ?_⟩
    dsimp only
    have hc_eq : c = b + t • (a - b) := by
      have := congrArg (· + b) ht
      rw [sub_add_cancel, add_comm] at this
      exact this
    rw [hc_eq]
    have hne : 1 - t ≠ 0 := h1mt.ne'
    have h1 : 1 - 1 / (1 - t) = (-t) / (1 - t) := by field_simp [hne]; ring
    rw [h1]
    have hcomb : ((-t) / (1 - t)) • a + (1 / (1 - t)) • (b + t • (a - b)) =
        (((-t) / (1 - t) + t / (1 - t)) • a) + ((1 / (1 - t) - t / (1 - t)) • b) := by
      module
    rw [hcomb]
    have hc1 : (-t) / (1 - t) + t / (1 - t) = 0 := by field_simp [hne]; ring
    have hc2 : 1 / (1 - t) - t / (1 - t) = 1 := by field_simp [hne]
    rw [hc1, hc2, zero_smul, one_smul, zero_add]
  refine ⟨hb_open, ?_⟩
  have hb_seg : b ∈ segment ℝ a c := openSegment_subset_segment ℝ a c hb_open
  apply Set.Subset.antisymm
  · intro x hx
    rw [segment_eq_image' ℝ] at hx
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hx
    dsimp only
    have hca : c - a = (1 - t) • (b - a) := by
      have h1 : c - a = (c - b) - (a - b) := by abel
      rw [h1, ht]; module
    have hbc_eq : c - b = (-t) • (b - a) := by rw [ht]; module
    by_cases hu : u ≤ 1 / (1 - t)
    · left
      rw [segment_eq_image' ℝ]
      refine ⟨u * (1 - t), ⟨mul_nonneg hu0 h1mt.le, (le_div_iff₀ h1mt).1 hu⟩, ?_⟩
      dsimp only
      rw [hca, smul_smul]
    · right
      push Not at hu
      rw [segment_eq_image' ℝ]
      have hnt_pos : 0 < -t := by linarith
      refine ⟨(u * (1 - t) - 1) / (-t), ?_, ?_⟩
      · constructor
        · exact div_nonneg (by have := (div_lt_iff₀ h1mt).1 hu; linarith) hnt_pos.le
        · rw [div_le_one hnt_pos]
          nlinarith
      · dsimp only
        rw [hca, hbc_eq, smul_smul, div_mul_cancel₀ _ hnt_pos.ne', smul_smul]
        module
  · exact Set.union_subset
      ((convex_segment a c).segment_subset (left_mem_segment ℝ a c) hb_seg)
      ((convex_segment a c).segment_subset hb_seg (right_mem_segment ℝ a c))

/-- A cyclic simple polygon with `N ≥ 3` distinct vertices, allowing collinear vertices. -/
structure PreClosedPolygon (N : ℕ) where
  hN : 3 ≤ N
  vertex : ZMod N → Plane
  vertex_inj : Function.Injective vertex
  edges_meet : ∀ i j : ZMod N, i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}

namespace PreClosedPolygon

/-- The carrier (union of edges) of a `PreClosedPolygon`. -/
def carrier {N : ℕ} (P : PreClosedPolygon N) : Set Plane :=
  ⋃ i : ZMod N, segment ℝ (P.vertex i) (P.vertex (i + 1))

/-- Cyclically shift the vertex indexing of a `PreClosedPolygon` by `s`. -/
def shift {N : ℕ} (P : PreClosedPolygon N) (s : ZMod N) : PreClosedPolygon N where
  hN := P.hN
  vertex i := P.vertex (i + s)
  vertex_inj := P.vertex_inj.comp (add_left_injective s)
  edges_meet i j hij := by
    have hij' : i + s ≠ j + s := fun h => hij (add_right_cancel h)
    have h1 : i + 1 + s = (i + s) + 1 := by ring
    have h2 : j + 1 + s = (j + s) + 1 := by ring
    rw [h1, h2]
    exact P.edges_meet (i + s) (j + s) hij'

theorem carrier_shift {N : ℕ} (P : PreClosedPolygon N) (s : ZMod N) :
    (P.shift s).carrier = P.carrier := by
  ext x
  simp only [carrier, shift, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + s, ?_⟩
    rwa [show i + 1 + s = (i + s) + 1 by ring] at hi
  · rintro ⟨j, hj⟩
    refine ⟨j - s, ?_⟩
    rwa [show j - s + s = j by ring, show j - s + 1 + s = j + 1 by ring]

/-- For `N = 3`, every corner of a `PreClosedPolygon 3` is automatically non-collinear. -/
lemma corner_of_three (P : PreClosedPolygon 3) (i : ZMod 3) :
    det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0 := by
  intro hdet
  have h1 : i - 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 1 ≠ i := by fin_cases i <;> decide
  have h12 : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  have hne1 : P.vertex (i - 1) ≠ P.vertex i := fun h => h1 (P.vertex_inj h)
  have hne2 : P.vertex (i + 1) ≠ P.vertex i := fun h => h2 (P.vertex_inj h)
  have hinter : segment ℝ (P.vertex (i - 1)) (P.vertex i) ∩
      segment ℝ (P.vertex i) (P.vertex (i + 1)) ⊆ {P.vertex i} := by
    intro x ⟨hx1, hx2⟩
    have hm1 := P.edges_meet (i - 1) i h1 ⟨by simpa [sub_add_cancel] using hx1, hx2⟩
    have hm2 := P.edges_meet i (i - 1) h1.symm ⟨hx2, by simpa [sub_add_cancel] using hx1⟩
    simp only [sub_add_cancel, Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
    rcases hm1 with rfl | rfl
    · rcases hm2 with h | h
      · exact h
      · exact absurd (P.vertex_inj h) h12
    · rfl
  have hb := (collinear_between_of_inter_subset hne1 hne2 hdet hinter).1
  have hcyc : (i + 1 : ZMod 3) + 1 = i - 1 := by fin_cases i <;> decide
  have hi_in_opp : P.vertex i ∈ segment ℝ (P.vertex (i + 1)) (P.vertex ((i + 1) + 1)) := by
    rw [hcyc, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hb
  have hi_in_edge : P.vertex i ∈ segment ℝ (P.vertex i) (P.vertex (i + 1)) :=
    left_mem_segment ℝ _ _
  have hm := P.edges_meet (i + 1) i h2 ⟨hi_in_opp, hi_in_edge⟩
  rw [hcyc] at hm
  rcases hm with h | h
  · exact hne2 h.symm
  · exact hne1 h.symm

/-- Delete the last vertex `((N - 1 : ℕ) : ZMod N)` when it is collinear with its neighbors,
assuming `4 ≤ N`. -/
noncomputable def dropLast {N : ℕ} (P : PreClosedPolygon N) (hN4 : 4 ≤ N)
    (hdet : det (P.vertex (((N - 2 : ℕ) : ZMod N)) - P.vertex (((N - 1 : ℕ) : ZMod N)))
                (P.vertex 0 - P.vertex (((N - 1 : ℕ) : ZMod N))) = 0) :
    PreClosedPolygon (N - 1) := by
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero (N - 1) := ⟨by omega⟩
  let emb : ZMod (N - 1) → ZMod N := fun i => (i.val : ZMod N)
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have hi : i.val < N - 1 := ZMod.val_lt i
    have hj : j.val < N - 1 := ZMod.val_lt j
    have hval := congrArg ZMod.val hij
    simp only [emb, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val < N),
      Nat.mod_eq_of_lt (by omega : j.val < N)] at hval
    exact ZMod.val_injective (N - 1) hval
  have hemb_ne_last : ∀ i : ZMod (N - 1), emb i ≠ ((N - 1 : ℕ) : ZMod N) := by
    intro i h
    have hi : i.val < N - 1 := ZMod.val_lt i
    have hval := congrArg ZMod.val h
    simp only [emb, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val < N),
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hval
    omega
  set kPrev : ZMod N := ((N - 2 : ℕ) : ZMod N)
  set kLast : ZMod N := ((N - 1 : ℕ) : ZMod N)
  have hkPrev_succ : kPrev + 1 = kLast := by
    simp only [kPrev, kLast]
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ← Nat.cast_add,
      show N - 2 + 1 = N - 1 by omega]
  have hkLast_succ : kLast + 1 = (0 : ZMod N) := by
    simp only [kLast]
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ← Nat.cast_add,
      show N - 1 + 1 = N by omega, ZMod.natCast_self]
  have hkPrev_ne_last : kPrev ≠ kLast := by
    intro h; have := congrArg ZMod.val h
    simp only [kPrev, kLast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 2 < N),
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at this; omega
  have h0_ne_last : (0 : ZMod N) ≠ kLast := by
    intro h; have := congrArg ZMod.val h
    simp only [kLast, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at this; omega
  have h0_ne_prev : (0 : ZMod N) ≠ kPrev := by
    intro h; have := congrArg ZMod.val h
    simp only [kPrev, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : N - 2 < N)] at this; omega
  have hinter_last : segment ℝ (P.vertex kPrev) (P.vertex kLast) ∩
      segment ℝ (P.vertex kLast) (P.vertex 0) ⊆ {P.vertex kLast} := by
    intro x ⟨hx1, hx2⟩
    have hm1 := P.edges_meet kPrev kLast hkPrev_ne_last
      ⟨by rwa [hkPrev_succ], by rwa [hkLast_succ]⟩
    have hm2 := P.edges_meet kLast kPrev hkPrev_ne_last.symm
      ⟨by rwa [hkLast_succ], by rwa [hkPrev_succ]⟩
    rw [hkPrev_succ] at hm1
    rw [hkLast_succ] at hm2
    rcases hm1 with rfl | rfl
    · rcases hm2 with h | h
      · exact h
      · exact absurd (P.vertex_inj h).symm h0_ne_prev
    · rfl
  have hseg_merge : segment ℝ (P.vertex kPrev) (P.vertex 0) =
      segment ℝ (P.vertex kPrev) (P.vertex kLast) ∪ segment ℝ (P.vertex kLast) (P.vertex 0) :=
    (collinear_between_of_inter_subset
      (fun h => hkPrev_ne_last (P.vertex_inj h))
      (fun h => h0_ne_last (P.vertex_inj h))
      hdet hinter_last).2
  let lastM : ZMod (N - 1) := ((N - 2 : ℕ) : ZMod (N - 1))
  have hlastM_val : lastM.val = N - 2 := by
    simp only [lastM, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 2 < N - 1)]
  have hemb_lastM : emb lastM = kPrev := by
    simp only [emb, hlastM_val, kPrev]
  have hlastM_succ : lastM + 1 = 0 := by
    simp only [lastM]
    rw [show (1 : ZMod (N - 1)) = ((1 : ℕ) : ZMod (N - 1)) by norm_num, ← Nat.cast_add,
      show N - 2 + 1 = N - 1 by omega, ZMod.natCast_self]
  have hemb_zero : emb 0 = 0 := by simp [emb]
  have hemb_succ : ∀ i : ZMod (N - 1), i ≠ lastM → emb (i + 1) = emb i + 1 := by
    intro i hi
    have hlt : i.val < N - 2 := by
      have h1 : i.val < N - 1 := ZMod.val_lt i
      by_contra hge
      have heq : i.val = N - 2 := by omega
      exact hi (ZMod.val_injective (N - 1) (by rw [heq, hlastM_val]))
    have hval_add : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega : N - 1 ≠ 1)]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [emb, hval_add, Nat.cast_add, Nat.cast_one]
  have hemb_ne_prev : ∀ i : ZMod (N - 1), i ≠ lastM → emb i ≠ kPrev := fun i hi h =>
    hi (hemb_inj (h.trans hemb_lastM.symm))
  have hlast_not_mem : ∀ i : ZMod (N - 1), i ≠ lastM →
      P.vertex kLast ∉ segment ℝ (P.vertex (emb i)) (P.vertex (emb i + 1)) := by
    intro i hi hmem
    have hne : emb i ≠ kLast := hemb_ne_last i
    have hm := P.edges_meet (emb i) kLast hne ⟨hmem, left_mem_segment ℝ _ _⟩
    rcases hm with h | h
    · exact hne (P.vertex_inj h).symm
    · have hsucc : emb i + 1 = kLast := (P.vertex_inj h).symm
      have : emb i = kPrev := by linear_combination hsucc - hkPrev_succ
      exact hemb_ne_prev i hi this
  exact
    { hN := by omega
      vertex := fun i => P.vertex (emb i)
      vertex_inj := P.vertex_inj.comp hemb_inj
      edges_meet := fun i j hij => by
        by_cases hi : i = lastM
        · subst hi
          have hj : j ≠ lastM := hij.symm
          rw [hlastM_succ, hemb_lastM, hemb_zero, hemb_succ j hj, hseg_merge]
          intro x ⟨hx_u, hxj⟩
          have hx_ne_last : x ≠ P.vertex kLast := fun heq => hlast_not_mem j hj (heq ▸ hxj)
          rcases hx_u with hx1 | hx2
          · have hm := P.edges_meet kPrev (emb j) (hemb_ne_prev j hj).symm
              ⟨by rwa [hkPrev_succ], hxj⟩
            rw [hkPrev_succ] at hm
            rcases hm with rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hx_ne_last
          · have hm := P.edges_meet kLast (emb j) (hemb_ne_last j).symm
              ⟨by rwa [hkLast_succ], hxj⟩
            rw [hkLast_succ] at hm
            rcases hm with rfl | rfl
            · exact absurd rfl hx_ne_last
            · exact Or.inr rfl
        · by_cases hj : j = lastM
          · subst hj
            rw [hlastM_succ, hemb_lastM, hemb_zero, hemb_succ i hi, hseg_merge]
            intro x ⟨hxi, hx_u⟩
            rcases hx_u with hx1 | hx2
            · exact P.edges_meet (emb i) kPrev (hemb_ne_prev i hi) ⟨hxi, by rwa [hkPrev_succ]⟩
            · exact P.edges_meet (emb i) kLast (hemb_ne_last i) ⟨hxi, by rwa [hkLast_succ]⟩
          · rw [hemb_succ i hi, hemb_succ j hj]
            exact P.edges_meet (emb i) (emb j) (fun h => hij (hemb_inj h)) }

theorem carrier_dropLast {N : ℕ} (P : PreClosedPolygon N) (hN4 : 4 ≤ N)
    (hdet : det (P.vertex (((N - 2 : ℕ) : ZMod N)) - P.vertex (((N - 1 : ℕ) : ZMod N)))
                (P.vertex 0 - P.vertex (((N - 1 : ℕ) : ZMod N))) = 0) :
    (P.dropLast hN4 hdet).carrier = P.carrier := by
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero (N - 1) := ⟨by omega⟩
  set kPrev : ZMod N := ((N - 2 : ℕ) : ZMod N)
  set kLast : ZMod N := ((N - 1 : ℕ) : ZMod N)
  have hkPrev_succ : kPrev + 1 = kLast := by
    simp only [kPrev, kLast]
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ← Nat.cast_add,
      show N - 2 + 1 = N - 1 by omega]
  have hkLast_succ : kLast + 1 = (0 : ZMod N) := by
    simp only [kLast]
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ← Nat.cast_add,
      show N - 1 + 1 = N by omega, ZMod.natCast_self]
  have hkPrev_ne_last : kPrev ≠ kLast := by
    intro h; have := congrArg ZMod.val h
    simp only [kPrev, kLast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 2 < N),
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at this; omega
  have h0_ne_last : (0 : ZMod N) ≠ kLast := by
    intro h; have := congrArg ZMod.val h
    simp only [kLast, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : N - 1 < N)] at this; omega
  have h0_ne_prev : (0 : ZMod N) ≠ kPrev := by
    intro h; have := congrArg ZMod.val h
    simp only [kPrev, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : N - 2 < N)] at this; omega
  have hinter_last : segment ℝ (P.vertex kPrev) (P.vertex kLast) ∩
      segment ℝ (P.vertex kLast) (P.vertex 0) ⊆ {P.vertex kLast} := by
    intro x ⟨hx1, hx2⟩
    have hm1 := P.edges_meet kPrev kLast hkPrev_ne_last
      ⟨by rwa [hkPrev_succ], by rwa [hkLast_succ]⟩
    have hm2 := P.edges_meet kLast kPrev hkPrev_ne_last.symm
      ⟨by rwa [hkLast_succ], by rwa [hkPrev_succ]⟩
    rw [hkPrev_succ] at hm1
    rw [hkLast_succ] at hm2
    rcases hm1 with rfl | rfl
    · rcases hm2 with h | h
      · exact h
      · exact absurd (P.vertex_inj h).symm h0_ne_prev
    · rfl
  have hseg_merge : segment ℝ (P.vertex kPrev) (P.vertex 0) =
      segment ℝ (P.vertex kPrev) (P.vertex kLast) ∪ segment ℝ (P.vertex kLast) (P.vertex 0) :=
    (collinear_between_of_inter_subset
      (fun h => hkPrev_ne_last (P.vertex_inj h))
      (fun h => h0_ne_last (P.vertex_inj h))
      hdet hinter_last).2
  let lastM : ZMod (N - 1) := ((N - 2 : ℕ) : ZMod (N - 1))
  have hlastM_val : lastM.val = N - 2 := by
    simp only [lastM, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 2 < N - 1)]
  have hlastM_succ : lastM + 1 = 0 := by
    simp only [lastM]
    rw [show (1 : ZMod (N - 1)) = ((1 : ℕ) : ZMod (N - 1)) by norm_num, ← Nat.cast_add,
      show N - 2 + 1 = N - 1 by omega, ZMod.natCast_self]
  ext x
  simp only [carrier, dropLast, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases him : i = lastM
    · subst him
      rw [hlastM_succ, ZMod.val_zero, hlastM_val, Nat.cast_zero] at hi
      change x ∈ segment ℝ (P.vertex kPrev) (P.vertex 0) at hi
      rw [hseg_merge] at hi
      rcases hi with hx1 | hx2
      · exact ⟨kPrev, by rwa [hkPrev_succ]⟩
      · exact ⟨kLast, by rwa [hkLast_succ]⟩
    · have hlt : i.val < N - 2 := by
        have h1 : i.val < N - 1 := ZMod.val_lt i
        by_contra hge
        exact him (ZMod.val_injective (N - 1) (by rw [hlastM_val]; omega))
      have hval_add : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega : N - 1 ≠ 1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hval_add, Nat.cast_add, Nat.cast_one] at hi
      exact ⟨(i.val : ZMod N), hi⟩
  · rintro ⟨j, hj⟩
    by_cases hjL : j = kLast
    · subst hjL
      refine ⟨lastM, ?_⟩
      rw [hlastM_succ, ZMod.val_zero, hlastM_val, Nat.cast_zero]
      change x ∈ segment ℝ (P.vertex kPrev) (P.vertex 0)
      rw [hseg_merge]
      exact Or.inr (by rwa [← hkLast_succ])
    · by_cases hjP : j = kPrev
      · subst hjP
        refine ⟨lastM, ?_⟩
        rw [hlastM_succ, ZMod.val_zero, hlastM_val, Nat.cast_zero]
        change x ∈ segment ℝ (P.vertex kPrev) (P.vertex 0)
        rw [hseg_merge]
        exact Or.inl (by rwa [← hkPrev_succ])
      · have hjlt : j.val < N - 2 := by
          have h1 : j.val < N := ZMod.val_lt j
          have hne1 : j.val ≠ N - 1 := fun h => hjL (ZMod.val_injective N (by
            rw [h]; simp [kLast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 1 < N)]))
          have hne2 : j.val ≠ N - 2 := fun h => hjP (ZMod.val_injective N (by
            rw [h]; simp [kPrev, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : N - 2 < N)]))
          omega
        let i : ZMod (N - 1) := (j.val : ZMod (N - 1))
        have hi_val : i.val = j.val := by
          simp only [i, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j.val < N - 1)]
        have hi1_val : (i + 1).val = j.val + 1 := by
          rw [ZMod.val_add, hi_val, ZMod.val_one'' (by omega : N - 1 ≠ 1)]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨i, ?_⟩
        rw [hi_val, hi1_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        exact hj

private def zmodRingEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h; exact RingEquiv.refl _

/-- **Collinear vertex elimination**: Every `PreClosedPolygon N` reduces to a `SimplePolygon`
with the exact same carrier. -/
theorem toSimplePolygon : ∀ {N : ℕ} (P : PreClosedPolygon N),
    ∃ S : SimplePolygon, S.carrier = P.carrier := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro P
    by_cases hcorner : ∀ i : ZMod N,
        det (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) ≠ 0
    · let e : ZMod (N - 3 + 3) ≃+* ZMod N := zmodRingEquiv (Nat.sub_add_cancel P.hN)
      let poly : ClosedPolygon (N - 3) :=
        { vertex := fun i => P.vertex (e i)
          vertex_inj := P.vertex_inj.comp e.injective
          edges_meet := fun i j hij => by
            rw [map_add, map_add, map_one]
            exact P.edges_meet (e i) (e j) (fun h => hij (e.injective h))
          corner := fun i => by
            rw [map_sub, map_add, map_one]
            exact hcorner (e i) }
      refine ⟨⟨N - 3, poly⟩, ?_⟩
      ext x
      simp only [SimplePolygon.carrier, ClosedPolygon.carrier, ClosedPolygon.edge,
        PreClosedPolygon.carrier, poly, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        rw [map_add, map_one] at hi
        exact ⟨e i, hi⟩
      · rintro ⟨j, hj⟩
        refine ⟨e.symm j, ?_⟩
        rw [map_add, map_one, e.apply_symm_apply]
        exact hj
    · push Not at hcorner
      obtain ⟨k, hk⟩ := hcorner
      have hN4 : 4 ≤ N := by
        by_contra hlt
        have hN3 : N = 3 := by have := P.hN; omega
        subst hN3
        exact P.corner_of_three k hk
      let s : ZMod N := k - ((N - 1 : ℕ) : ZMod N)
      let P' := P.shift s
      have hkPrev : ((N - 2 : ℕ) : ZMod N) + s = k - 1 := by
        haveI : NeZero N := ⟨by omega⟩
        have h1 : ((N - 2 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
          rw [← Nat.cast_add, show N - 2 + 1 = N - 1 by omega]
        simp only [s, Nat.cast_one] at h1 ⊢
        linear_combination h1
      have hkLast : ((N - 1 : ℕ) : ZMod N) + s = k := by simp [s]
      have hkZero : (0 : ZMod N) + s = k + 1 := by
        haveI : NeZero N := ⟨by omega⟩
        have h1 : ((N - 1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
          rw [← Nat.cast_add, show N - 1 + 1 = N by omega, ZMod.natCast_self]
        simp only [s, Nat.cast_one] at h1 ⊢
        linear_combination -h1
      have hdet' : det (P'.vertex (((N - 2 : ℕ) : ZMod N)) - P'.vertex (((N - 1 : ℕ) : ZMod N)))
          (P'.vertex 0 - P'.vertex (((N - 1 : ℕ) : ZMod N))) = 0 := by
        simp only [P', shift, hkPrev, hkLast, hkZero]
        exact hk
      obtain ⟨S, hS⟩ := ih (N - 1) (by omega) (P'.dropLast hN4 hdet')
      refine ⟨S, ?_⟩
      rw [hS, carrier_dropLast, carrier_shift]

end PreClosedPolygon

/-! ## Part 2: Segment-in-Edge Lemma and Gluing Two Simple Polygons Along a Segment -/

/-- If `y ∈ segment ℝ p q` with `y ≠ p`, then `q - p` is a positive scalar multiple of `y - p`. -/
lemma exists_pos_smul_sub_of_mem_segment {p q y : Plane} (hy : y ∈ segment ℝ p q) (hne : y ≠ p) :
    ∃ c : ℝ, 0 < c ∧ q - p = c • (y - p) := by
  rw [segment_eq_image' ℝ] at hy
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hy
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0' : t = 0 := le_antisymm (not_lt.1 hle) ht0
    exact hne (by simp [ht0'])
  refine ⟨t⁻¹, inv_pos.2 ht_pos, ?_⟩
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]

/-- **Segment-in-edge lemma**: Any nondegenerate line segment contained in the carrier of a
`SimplePolygon` lies in a single edge of the polygon. -/
theorem segment_subset_edge_of_subset_carrier (P : SimplePolygon) {a b : Plane}
    (hab : a ≠ b) (hseg : segment ℝ a b ⊆ P.carrier) :
    ∃ e : ZMod (P.m + 3), segment ℝ a b ⊆ P.poly.edge e := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hkey : (s - t) • (b - a) = 0 := by
      simp only [f, AffineMap.lineMap_apply_module] at hst
      linear_combination (norm := module) hst
    rcases smul_eq_zero.1 hkey with h | h
    · linarith
    · exact absurd h hba
  let T : ZMod (P.m + 3) → Set ℝ := fun e => Icc (0 : ℝ) 1 ∩ f ⁻¹' (P.poly.edge e)
  have hT_closed : ∀ e, IsClosed (T e) := fun e =>
    isClosed_Icc.inter ((isCompact_segment _ _).isClosed.preimage AffineMap.lineMap_continuous)
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ e, T e := by
    intro t ht
    have hft : f t ∈ P.carrier := hseg (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
    rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hft
    obtain ⟨e, he⟩ := hft
    exact Set.mem_iUnion.2 ⟨e, ht, he⟩
  -- Restrict to the edges `e` for which `T e` is infinite.
  let Epos : Set (ZMod (P.m + 3)) := {e | (T e).Infinite}
  have hcov_pos : Icc (0 : ℝ) 1 ⊆ ⋃ e ∈ Epos, T e := by
    let F : Set ℝ := ⋃ e ∈ Eposᶜ, T e
    have hF_fin : F.Finite :=
      (Set.toFinite _).biUnion fun e he => Set.not_infinite.1 he
    have hclosed_pos : IsClosed (⋃ e ∈ Epos, T e) :=
      (Set.toFinite _).isClosed_biUnion fun e _ => hT_closed e
    have hdiff_sub : Icc (0 : ℝ) 1 \ F ⊆ ⋃ e ∈ Epos, T e := by
      intro t ⟨ht, htF⟩
      obtain ⟨e, he⟩ := Set.mem_iUnion.1 (hcov ht)
      by_cases hep : e ∈ Epos
      · exact Set.mem_biUnion hep he
      · exact absurd (Set.mem_biUnion hep he) htF
    -- Show `Icc 0 1 ⊆ closure (Icc 0 1 \ F)`.
    have hdense : Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 \ F) := by
      intro t ht
      rw [Metric.mem_closure_iff]
      intro ε hε
      let lo := max (0 : ℝ) (t - ε / 2)
      let hi := min (1 : ℝ) (t + ε / 2)
      have hlo_lt_hi : lo < hi := by
        simp only [lo, hi, lt_min_iff, max_lt_iff]
        exact ⟨⟨by norm_num, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      have hinf : (Icc lo hi).Infinite := Set.Icc_infinite hlo_lt_hi
      have hsub_icc : Icc lo hi ⊆ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
      obtain ⟨s, hs, hsF⟩ := (hinf.sdiff hF_fin).nonempty
      refine ⟨s, ⟨hsub_icc hs, hsF⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : t - ε / 2 ≤ s := le_trans (le_max_right _ _) hs.1
      have h2 : s ≤ t + ε / 2 := le_trans hs.2 (min_le_right _ _)
      constructor <;> linarith
    exact hdense.trans (closure_minimal hdiff_sub hclosed_pos)
  -- Any two distinct edges in `Epos` have disjoint `T e₁` and `T e₂` (otherwise collinear corner!).
  have hdisj_pos : ∀ e₁ ∈ Epos, ∀ e₂ ∈ Epos, e₁ ≠ e₂ → Disjoint (T e₁) (T e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have hx₁ : f t ∈ P.poly.edge e₁ := ht₁.2
    have hx₂ : f t ∈ P.poly.edge e₂ := ht₂.2
    have hm1 := P.poly.edges_meet e₁ e₂ hne ⟨hx₁, hx₂⟩
    have hm2 := P.poly.edges_meet e₂ e₁ hne.symm ⟨hx₂, hx₁⟩
    -- Helper: if `f t = P.poly.vertex k` and `e` is an edge with endpoint `k` and `T e` infinite,
    -- then the other endpoint minus `vertex k` is a scalar multiple of `b - a`.
    have hdir : ∀ (e : ZMod (P.m + 3)) (p q : Plane), (T e).Infinite →
        P.poly.edge e = segment ℝ p q → f t = p → ∃ c : ℝ, q - p = c • (b - a) := by
      intro e p q hinf hedge hftp
      obtain ⟨t', ht'e, ht'ne⟩ := (hinf.sdiff (Set.finite_singleton t)).nonempty
      have hne_pt : f t' ≠ p := fun h => ht'ne (hf_inj (h.trans hftp.symm))
      have hmem : f t' ∈ segment ℝ p q := hedge ▸ ht'e.2
      obtain ⟨c, _, hc⟩ := exists_pos_smul_sub_of_mem_segment hmem hne_pt
      have hdiff : f t' - p = (t' - t) • (b - a) := by
        rw [← hftp]
        simp only [f, AffineMap.lineMap_apply_module]
        module
      exact ⟨c * (t' - t), by rw [hc, hdiff, smul_smul]⟩
    -- Identify the shared vertex `k` where `e₁` and `e₂` meet.
    have hcontra : ∀ (k : ZMod (P.m + 3)),
        (∃ c₁ : ℝ, P.poly.vertex (k - 1) - P.poly.vertex k = c₁ • (b - a)) →
        (∃ c₂ : ℝ, P.poly.vertex (k + 1) - P.poly.vertex k = c₂ • (b - a)) → False := by
      rintro k ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      apply P.poly.corner k
      rw [hc₁, hc₂, det_smul_left, det_smul_right, det_self, mul_zero, mul_zero]
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hne (P.poly.vertex_inj (h1.symm.trans h2))
    · have hk : e₁ = e₂ + 1 := P.poly.vertex_inj (h1.symm.trans h2)
      have he₂_eq : e₂ = e₁ - 1 := by linear_combination -hk
      refine hcontra e₁ ?_ ?_
      · refine hdir e₂ (P.poly.vertex e₁) (P.poly.vertex (e₁ - 1)) he₂ ?_ h1
        rw [ClosedPolygon.edge, he₂_eq, sub_add_cancel, segment_symm]
      · exact hdir e₁ (P.poly.vertex e₁) (P.poly.vertex (e₁ + 1)) he₁ rfl h1
    · have hk : e₂ = e₁ + 1 := P.poly.vertex_inj (h2.symm.trans h1)
      have he₁_eq : e₁ = e₂ - 1 := by linear_combination -hk
      refine hcontra e₂ ?_ ?_
      · refine hdir e₁ (P.poly.vertex e₂) (P.poly.vertex (e₂ - 1)) he₁ ?_ h2
        rw [ClosedPolygon.edge, he₁_eq, sub_add_cancel, segment_symm]
      · exact hdir e₂ (P.poly.vertex e₂) (P.poly.vertex (e₂ + 1)) he₂ rfl h2
    · exact hne (add_right_cancel (P.poly.vertex_inj (h1.symm.trans h2)))
  -- Pick `e₀ ∈ Epos` containing `0`; by connectedness of `Icc 0 1`, `Icc 0 1 ⊆ T e₀`.
  have h0_mem : (0 : ℝ) ∈ ⋃ e ∈ Epos, T e := hcov_pos ⟨le_rfl, zero_le_one⟩
  rw [Set.mem_iUnion₂] at h0_mem
  obtain ⟨e₀, he₀, h0_Te₀⟩ := h0_mem
  refine ⟨e₀, ?_⟩
  let B : Set ℝ := ⋃ e ∈ Epos \ {e₀}, T e
  have hB_closed : IsClosed B := (Set.toFinite _).isClosed_biUnion fun e _ => hT_closed e
  have hdisj_AB : Disjoint (T e₀) B := by
    rw [Set.disjoint_left]
    intro t htA htB
    rw [Set.mem_iUnion₂] at htB
    obtain ⟨e, ⟨he, hene⟩, htB⟩ := htB
    exact Set.disjoint_left.1 (hdisj_pos e₀ he₀ e he (Ne.symm hene)) htA htB
  have hsub_AB : Icc (0 : ℝ) 1 ⊆ T e₀ ∪ B := by
    intro t ht
    obtain ⟨e, he, hte⟩ := Set.mem_iUnion₂.1 (hcov_pos ht)
    by_cases h : e = e₀
    · exact Or.inl (h ▸ hte)
    · exact Or.inr (Set.mem_biUnion ⟨he, h⟩ hte)
  have hB_empty : ¬ (Icc (0 : ℝ) 1 ∩ B).Nonempty := by
    intro ⟨y, hyI, hyB⟩
    have hcov_compl : Icc (0 : ℝ) 1 ⊆ (T e₀)ᶜ ∪ Bᶜ := by
      intro t _
      by_cases ht : t ∈ T e₀
      · exact Or.inr (fun htB => Set.disjoint_left.1 hdisj_AB ht htB)
      · exact Or.inl ht
    have hne1 : (Icc (0 : ℝ) 1 ∩ (T e₀)ᶜ).Nonempty :=
      ⟨y, hyI, fun hyA => Set.disjoint_left.1 hdisj_AB hyA hyB⟩
    have hne2 : (Icc (0 : ℝ) 1 ∩ Bᶜ).Nonempty :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0B => Set.disjoint_left.1 hdisj_AB h0_Te₀ h0B⟩
    obtain ⟨z, hzI, hzNotA, hzNotB⟩ := isPreconnected_Icc (T e₀)ᶜ Bᶜ
      (hT_closed e₀).isOpen_compl hB_closed.isOpen_compl hcov_compl hne1 hne2
    rcases hsub_AB hzI with hzA | hzB
    · exact hzNotA hzA
    · exact hzNotB hzB
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rcases hsub_AB ht with hA | hB
  · exact hA.2
  · exact absurd ⟨t, ht, hB⟩ hB_empty

/-! ### Splicing two `SimplePolygon`s along a shared segment -/

/-- Helper: points on `P.edge e` between `P.pt e c₁` and `P.pt e c₂` (`c₁ ≤ c₂`). -/
lemma mem_segment_pt_iff {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) (x : Plane) :
    x ∈ segment ℝ (P.pt e c₁) (P.pt e c₂) ↔
      ∃ t ∈ Icc c₁ c₂, x = P.pt e t := by
  rw [segment_eq_image ℝ]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨(1 - s) * c₁ + s * c₂, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
    module
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases heq : c₁ = c₂
    · subst heq
      have ht : t = c₁ := le_antisymm ht2 ht1
      subst ht
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hlt : c₁ < c₂ := lt_of_le_of_ne h12 heq
      have hpos : 0 < c₂ - c₁ := sub_pos.2 hlt
      refine ⟨(t - c₁) / (c₂ - c₁),
        ⟨div_nonneg (sub_nonneg.2 ht1) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
      have hne : c₂ - c₁ ≠ 0 := hpos.ne'
      have hcoef : (1 - (t - c₁) / (c₂ - c₁)) * c₁ + ((t - c₁) / (c₂ - c₁)) * c₂ = t := by
        field_simp [hne]; ring
      calc (1 - (t - c₁) / (c₂ - c₁)) • (P.vertex e + c₁ • P.tang e) +
            ((t - c₁) / (c₂ - c₁)) • (P.vertex e + c₂ • P.tang e)
          = P.vertex e + ((1 - (t - c₁) / (c₂ - c₁)) * c₁ + ((t - c₁) / (c₂ - c₁)) * c₂) • P.tang e := by
            module
        _ = P.vertex e + t • P.tang e := by rw [hcoef]

/-- Helper: points on `openSegment ℝ (P.pt e c₁) (P.pt e c₂)` (`c₁ < c₂`). -/
lemma mem_openSegment_pt_iff {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {c₁ c₂ : ℝ} (h12 : c₁ < c₂) (x : Plane) :
    x ∈ openSegment ℝ (P.pt e c₁) (P.pt e c₂) ↔
      ∃ t ∈ Ioo c₁ c₂, x = P.pt e t := by
  rw [openSegment_eq_image ℝ]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨(1 - s) * c₁ + s * c₂, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
    module
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hpos : 0 < c₂ - c₁ := sub_pos.2 h12
    refine ⟨(t - c₁) / (c₂ - c₁),
      ⟨div_pos (sub_pos.2 ht1) hpos, (div_lt_one hpos).2 (by linarith)⟩, ?_⟩
    simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
    have hne : c₂ - c₁ ≠ 0 := hpos.ne'
    have hcoef : (1 - (t - c₁) / (c₂ - c₁)) * c₁ + ((t - c₁) / (c₂ - c₁)) * c₂ = t := by
      field_simp [hne]; ring
    calc (1 - (t - c₁) / (c₂ - c₁)) • (P.vertex e + c₁ • P.tang e) +
          ((t - c₁) / (c₂ - c₁)) • (P.vertex e + c₂ • P.tang e)
        = P.vertex e + ((1 - (t - c₁) / (c₂ - c₁)) * c₁ + ((t - c₁) / (c₂ - c₁)) * c₂) • P.tang e := by
          module
      _ = P.vertex e + t • P.tang e := by rw [hcoef]

/-- `P.pt e` is injective as a function of `c : ℝ`. -/
lemma pt_injective {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3)) :
    Function.Injective (P.pt e) := by
  intro c₁ c₂ h
  have h' := congrArg (coordAlong (P.vertex e) (P.tang e)) h
  simpa [ClosedPolygon.pt] using h'

/-- One half of the spliced vertex list: vertices of `P` starting at `b = P.pt e cb` and
going around `P.carrier \ openSegment ℝ a b`, stopping just before `a = P.pt e ca`. -/
private noncomputable def spliceHalf {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    (ca cb : ℝ) : List Plane :=
  (if cb < P.len e then [P.pt e cb] else []) ++
    (List.range (m + 2)).map (fun (k : ℕ) => P.vertex (e + 1 + (k : ZMod (m + 3)))) ++
    (if 0 < ca then [P.vertex e] else [])

/-- Edge `k` of the open chain `L` closed by `endPt`: from `L[k]` to `L[k+1]` (or `endPt` if last). -/
private def chainEdge (L : List Plane) (endPt : Plane) (k : ℕ) (hk : k < L.length) : Set Plane :=
  segment ℝ L[k] (if h : k + 1 < L.length then L[k + 1] else endPt)

/-- Right endpoint of `chainEdge L endPt k hk`. -/
private def chainNext (L : List Plane) (endPt : Plane) (k : ℕ) : Plane :=
  if h : k + 1 < L.length then L[k + 1] else endPt

private lemma spliceHalf_length_ge {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3)) (ca cb : ℝ) :
    2 ≤ (spliceHalf P e ca cb).length := by
  simp only [spliceHalf, List.length_append, List.length_map, List.length_range]
  split_ifs <;> (simp; try omega)

private lemma spliceHalf_head {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {ca cb : ℝ} (hcb : cb ≤ P.len e) :
    (spliceHalf P e ca cb)[0]'(by have := spliceHalf_length_ge P e ca cb; omega) = P.pt e cb := by
  simp only [spliceHalf]
  by_cases h : cb < P.len e
  · simp [h]
  · have heq : cb = P.len e := le_antisymm hcb (not_lt.1 h)
    subst heq
    simp [ClosedPolygon.pt_len]

/-- Helper: `P.vertex i ∈ P.edge e` iff `i = e` or `i = e + 1`. -/
private lemma vertex_mem_edge_iff {m : ℕ} (P : ClosedPolygon m) (i e : ZMod (m + 3)) :
    P.vertex i ∈ P.edge e ↔ i = e ∨ i = e + 1 := by
  constructor
  · intro h
    by_cases hie : i = e
    · exact Or.inl hie
    · have hm := P.edges_meet e i (Ne.symm hie) ⟨h, left_mem_segment ℝ _ _⟩
      rcases hm with h1 | h1
      · exact Or.inl (P.vertex_inj h1)
      · exact Or.inr (P.vertex_inj h1)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Helper: an interior point `P.pt e c` (`0 < c < P.len e`) is not any vertex of `P` and does not
lie on any edge `e' ≠ e`. -/
private lemma pt_not_mem_other_edge {m : ℕ} (P : ClosedPolygon m) (e e' : ZMod (m + 3))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < P.len e) (hne : e' ≠ e) :
    P.pt e c ∉ P.edge e' := by
  intro hmem
  have hm := P.edges_meet e e' hne.symm ⟨ClosedPolygon.pt_mem_edge ⟨hc0.le, hc1.le⟩, hmem⟩
  rcases hm with h | h
  · rw [← ClosedPolygon.pt_zero] at h
    exact hc0.ne' (pt_injective P e h)
  · rw [← ClosedPolygon.pt_len] at h
    exact hc1.ne (pt_injective P e h)

/-- Helper: `spliceHalf P e ca cb` has no duplicate elements. -/
private lemma spliceHalf_nodup {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {ca cb : ℝ} (hca0 : 0 ≤ ca) (hcab : ca < cb) (_hcb1 : cb ≤ P.len e) :
    (spliceHalf P e ca cb).Nodup := by
  let mid := (List.range (m + 2)).map (fun (k : ℕ) => P.vertex (e + 1 + (k : ZMod (m + 3))))
  have hmid_nodup : mid.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [List.mem_range] at hk₁ hk₂
    have h1 := P.vertex_inj heq
    have h2 : (k₁ : ZMod (m + 3)) = (k₂ : ZMod (m + 3)) := by linear_combination h1
    have h3 := congrArg ZMod.val h2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k₁ < m + 3),
      Nat.mod_eq_of_lt (by omega : k₂ < m + 3)] at h3
    exact h3
  have hve_not_mid : P.vertex e ∉ mid := by
    simp only [mid, List.mem_map, List.mem_range, not_exists, not_and]
    intro k hk heq
    have h1 := P.vertex_inj heq
    have h2 : ((k + 1 : ℕ) : ZMod (m + 3)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]; linear_combination h1
    have h3 := congrArg ZMod.val h2
    simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k + 1 < m + 3)] at h3
    omega
  have hb_not_vert : cb < P.len e → ∀ j : ZMod (m + 3), P.pt e cb ≠ P.vertex j := by
    intro hlt j heq
    have hcb_pos : 0 < cb := lt_of_le_of_lt hca0 hcab
    have hj : P.vertex j ∈ P.edge e := heq ▸ ClosedPolygon.pt_mem_edge ⟨hcb_pos.le, hlt.le⟩
    rcases (vertex_mem_edge_iff P j e).1 hj with h | h
    · rw [h, ← ClosedPolygon.pt_zero] at heq; exact hcb_pos.ne' (pt_injective P e heq)
    · rw [h, ← ClosedPolygon.pt_len] at heq; exact hlt.ne (pt_injective P e heq)
  simp only [spliceHalf]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, hmid_nodup, ?_⟩, ?_, ?_⟩
  · split_ifs <;> simp
  · intro x hx y hy heq
    split_ifs at hx with hlt
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [List.mem_map] at hy
      obtain ⟨k, _, rfl⟩ := hy
      exact hb_not_vert hlt _ heq
    · simp at hx
  · split_ifs <;> simp
  · intro x hx y hy heq
    split_ifs at hy with hca_pos
    · simp only [List.mem_singleton] at hy
      subst hy
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · split_ifs at hx1 with hlt
        · simp only [List.mem_singleton] at hx1
          subst hx1
          exact hb_not_vert hlt e heq
        · simp at hx1
      · exact hve_not_mid (heq ▸ hx2)
    · simp at hy

/-- Every element of `spliceHalf P e ca cb` lies in `P.carrier` and is distinct from `P.pt e ca`,
and the only element of `spliceHalf P e ca cb` lying in `segment ℝ (P.pt e ca) (P.pt e cb)` is
`P.pt e cb`. -/
private lemma spliceHalf_mem_props {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {ca cb : ℝ} (hca0 : 0 ≤ ca) (hcab : ca < cb) (hcb1 : cb ≤ P.len e) :
    ∀ x ∈ spliceHalf P e ca cb,
      x ∈ P.carrier ∧
      (x ∈ segment ℝ (P.pt e ca) (P.pt e cb) → x = P.pt e cb) := by
  intro x hx
  simp only [spliceHalf, List.mem_append] at hx
  have hcb_pos : 0 < cb := lt_of_le_of_lt hca0 hcab
  rcases hx with (hx1 | hx2) | hx3
  · split_ifs at hx1 with hlt
    · simp only [List.mem_singleton] at hx1
      subst hx1
      exact ⟨ClosedPolygon.edge_subset_carrier (ClosedPolygon.pt_mem_edge ⟨hcb_pos.le, hcb1⟩),
        fun _ => rfl⟩
    · simp at hx1
  · simp only [List.mem_map, List.mem_range] at hx2
    obtain ⟨k, hk, rfl⟩ := hx2
    refine ⟨ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _), fun hseg => ?_⟩
    have hedge : P.vertex (e + 1 + (k : ZMod (m + 3))) ∈ P.edge e := by
      rw [mem_segment_pt_iff P e hcab.le] at hseg
      obtain ⟨t, ht, heq⟩ := hseg
      rw [heq]
      exact ClosedPolygon.pt_mem_edge ⟨le_trans hca0 ht.1, le_trans ht.2 hcb1⟩
    rcases (vertex_mem_edge_iff P (e + 1 + (k : ZMod (m + 3))) e).1 hedge with h | h
    · have h2 : ((k + 1 : ℕ) : ZMod (m + 3)) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]; linear_combination h
      have h3 := congrArg ZMod.val h2
      simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k + 1 < m + 3)] at h3
      omega
    · have h2 : (k : ZMod (m + 3)) = 0 := by linear_combination h
      have h3 := congrArg ZMod.val h2
      simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < m + 3)] at h3
      subst h3
      simp only [Nat.cast_zero, add_zero] at hseg ⊢
      rw [mem_segment_pt_iff P e hcab.le] at hseg
      obtain ⟨t, ht, heq⟩ := hseg
      rw [← ClosedPolygon.pt_len] at heq ⊢
      have ht_eq := pt_injective P e heq
      have hcb_eq : cb = P.len e := le_antisymm hcb1 (ht_eq ▸ ht.2)
      rw [hcb_eq]
  · split_ifs at hx3 with hca_pos
    · simp only [List.mem_singleton] at hx3
      subst hx3
      refine ⟨ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _), fun hseg => ?_⟩
      rw [mem_segment_pt_iff P e hcab.le] at hseg
      obtain ⟨t, ht, heq⟩ := hseg
      rw [← ClosedPolygon.pt_zero] at heq
      have ht0 := pt_injective P e heq
      linarith [ht.1]
    · simp at hx3

/-- Classification of the `k`-th edge of `spliceHalf P e ca cb` (closed by `a = P.pt e ca`). -/
private lemma spliceHalf_edge_classify {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {ca cb : ℝ} (hca0 : 0 ≤ ca) (_hcab : ca < cb) (_hcb1 : cb ≤ P.len e)
    (k : ℕ) (hk : k < (spliceHalf P e ca cb).length) :
    let L := spliceHalf P e ca cb
    let a := P.pt e ca
    let b := P.pt e cb
    let p := L[k]'hk
    let q := chainNext L a k
    (k = 0 ∧ cb < P.len e ∧ p = b ∧ q = P.vertex (e + 1)) ∨
    (k + 1 = L.length ∧ 0 < ca ∧ p = P.vertex e ∧ q = a) ∨
    (∃ e' : ZMod (m + 3), e' ≠ e ∧ p = P.vertex e' ∧ q = P.vertex (e' + 1) ∧
      e' = e + 1 + ((k - if cb < P.len e then 1 else 0 : ℕ) : ZMod (m + 3))) := by
  set L := spliceHalf P e ca cb
  set off : ℕ := if cb < P.len e then 1 else 0
  set tail : ℕ := if 0 < ca then 1 else 0
  have hL_len : L.length = off + (m + 2) + tail := by
    simp only [L, spliceHalf, List.length_append, List.length_map, List.length_range, off, tail]
    split_ifs <;> simp
  -- Direct lookup helper for `L[j]`.
  have hget : ∀ (j : ℕ) (hj : j < L.length),
      (j = 0 ∧ cb < P.len e ∧ L[j]'hj = P.pt e cb) ∨
      (off ≤ j ∧ j < off + (m + 2) ∧ L[j]'hj = P.vertex (e + 1 + ((j - off : ℕ) : ZMod (m + 3)))) ∨
      (j = off + (m + 2) ∧ 0 < ca ∧ L[j]'hj = P.vertex e) := by
    intro j hj
    simp only [L, spliceHalf] at hj ⊢
    by_cases hlt : cb < P.len e
    · have hoff : off = 1 := if_pos hlt
      by_cases hj0 : j = 0
      · subst hj0; left; exact ⟨rfl, hlt, by simp [hlt]⟩
      · by_cases hjmid : j < 1 + (m + 2)
        · right; left
          refine ⟨by omega, by omega, ?_⟩
          have h1 : j < (([P.pt e cb] ++ (List.range (m + 2)).map
              (fun (k : ℕ) => P.vertex (e + 1 + (k : ZMod (m + 3))))).length) := by simp; omega
          simp only [hlt, ↓reduceIte]
          rw [List.getElem_append_left h1, List.getElem_append_right (by simp; omega)]
          simp [hoff]
        · right; right
          have hca_pos : 0 < ca := by
            by_contra h
            have htail : tail = 0 := if_neg h
            rw [List.length_append, List.length_append] at hj
            simp only [hlt, h, ↓reduceIte, List.length_singleton, List.length_nil,
              List.length_map, List.length_range] at hj
            omega
          have hj_eq : j = 1 + (m + 2) := by
            rw [List.length_append, List.length_append] at hj
            simp only [hlt, hca_pos, ↓reduceIte, List.length_singleton,
              List.length_map, List.length_range] at hj
            omega
          refine ⟨by omega, hca_pos, ?_⟩
          simp only [hlt, hca_pos, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp [hj_eq]
    · have hoff : off = 0 := if_neg hlt
      by_cases hjmid : j < m + 2
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        simp only [hlt, ↓reduceIte, List.nil_append]
        rw [List.getElem_append_left (by simp; omega)]
        simp [hoff]
      · right; right
        have hca_pos : 0 < ca := by
          by_contra h
          rw [List.length_append, List.length_append] at hj
          simp only [hlt, h, ↓reduceIte, List.length_nil, List.length_map, List.length_range] at hj
          omega
        have hj_eq : j = m + 2 := by
          rw [List.length_append, List.length_append] at hj
          simp only [hlt, hca_pos, ↓reduceIte, List.length_nil, List.length_singleton,
            List.length_map, List.length_range] at hj
          omega
        refine ⟨by omega, hca_pos, ?_⟩
        simp only [hlt, hca_pos, ↓reduceIte, List.nil_append]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hj_eq]
  rcases hget k hk with ⟨hk0, hcb_lt, hp⟩ | ⟨hk_lo, hk_hi, hp⟩ | ⟨hk_eq, hca_pos, hp⟩
  · -- Case 1: `k = 0`, `cb < P.len e`.
    left
    have h1lt : 1 < L.length := by have := spliceHalf_length_ge P e ca cb; omega
    have hq : chainNext L (P.pt e ca) 0 = P.vertex (e + 1) := by
      simp only [chainNext, Nat.zero_add, h1lt, ↓reduceDIte]
      have hoff : off = 1 := if_pos hcb_lt
      rcases hget 1 h1lt with ⟨h, _, _⟩ | ⟨_, _, hq⟩ | ⟨h, _, _⟩
      · omega
      · simpa [hoff] using hq
      · omega
    exact ⟨hk0, hcb_lt, hp, by simpa [hk0] using hq⟩
  · -- Case 3: middle edge `e' = e + 1 + (k - off)`.
    right; right
    set d := k - off
    have hd_lt : d < m + 2 := by omega
    refine ⟨e + 1 + (d : ZMod (m + 3)), ?_, hp, ?_, rfl⟩
    · intro heq
      have h1 : ((d + 1 : ℕ) : ZMod (m + 3)) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]; linear_combination heq
      have h2 := congrArg ZMod.val h1
      simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d + 1 < m + 3)] at h2
      omega
    · by_cases hlast_mid : k + 1 < off + (m + 2)
      · have hk1 : k + 1 < L.length := by omega
        change chainNext L (P.pt e ca) k = _
        simp only [chainNext, hk1, ↓reduceDIte]
        rcases hget (k + 1) hk1 with ⟨h, _, _⟩ | ⟨_, _, hq⟩ | ⟨h, _, _⟩
        · omega
        · rw [hq, show k + 1 - off = d + 1 by omega, Nat.cast_add, Nat.cast_one]
          congr 1; ring
        · omega
      · -- `k + 1 = off + (m + 2)`, so `d = m + 1`, hence `e + 1 + d + 1 = e`!
        have hd_eq : d = m + 1 := by omega
        have he_wrap : e + 1 + (d : ZMod (m + 3)) + 1 = e := by
          rw [hd_eq]
          have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self (m + 3)
          have h1 : (1 : ZMod (m + 3)) + ((m + 1 : ℕ) : ZMod (m + 3)) + 1 = ((m + 3 : ℕ) : ZMod (m + 3)) := by
            push_cast; ring
          linear_combination h1 + h0
        rw [he_wrap]
        change chainNext L (P.pt e ca) k = _
        by_cases hca_pos : 0 < ca
        · have hk1 : k + 1 < L.length := by
            have htail : tail = 1 := if_pos hca_pos; omega
          simp only [chainNext, hk1, ↓reduceDIte]
          rcases hget (k + 1) hk1 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hq⟩
          · omega
          · omega
          · exact hq
        · have hca_eq : ca = 0 := le_antisymm (not_lt.1 hca_pos) hca0
          have hk1 : ¬ k + 1 < L.length := by
            have htail : tail = 0 := if_neg hca_pos; omega
          simp only [chainNext, hk1, ↓reduceDIte, hca_eq, ClosedPolygon.pt_zero]
  · -- Case 2: `k = off + (m + 2)`, `0 < ca`, last element of `L`.
    right; left
    have htail : tail = 1 := if_pos hca_pos
    have hk1 : k + 1 = L.length := by omega
    refine ⟨hk1, hca_pos, hp, ?_⟩
    change chainNext L (P.pt e ca) k = _
    simp only [chainNext, show ¬ k + 1 < L.length by omega, ↓reduceDIte]

/-- The union of all edges of `spliceHalf P e ca cb` (closed by `a = P.pt e ca`) is
`P.carrier \ openSegment ℝ a b`. -/
private lemma spliceHalf_carrier {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3))
    {ca cb : ℝ} (hca0 : 0 ≤ ca) (hcab : ca < cb) (hcb1 : cb ≤ P.len e) :
    (⋃ (k : Fin (spliceHalf P e ca cb).length),
      chainEdge (spliceHalf P e ca cb) (P.pt e ca) k.1 k.2) =
    P.carrier \ openSegment ℝ (P.pt e ca) (P.pt e cb) := by
  set L := spliceHalf P e ca cb
  set a := P.pt e ca
  set b := P.pt e cb
  have hopen_disj_other : ∀ e' : ZMod (m + 3), e' ≠ e → Disjoint (P.edge e') (openSegment ℝ a b) := by
    intro e' he'
    rw [Set.disjoint_left]
    intro x hxe' hxopen
    rw [mem_openSegment_pt_iff P e hcab] at hxopen
    obtain ⟨t, ht, rfl⟩ := hxopen
    exact pt_not_mem_other_edge P e e' (lt_of_le_of_lt hca0 ht.1) (lt_of_lt_of_le ht.2 hcb1) he' hxe'
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, chainEdge]
  constructor
  · rintro ⟨⟨k, hk⟩, hxk⟩
    change x ∈ segment ℝ (L[k]'hk) (chainNext L a k) at hxk
    rcases spliceHalf_edge_classify P e hca0 hcab hcb1 k hk with
      ⟨_, hcb_lt, hp, hq⟩ | ⟨_, hca_pos, hp, hq⟩ | ⟨e', he', hp, hq, _⟩
    · rw [hp, hq, ← ClosedPolygon.pt_len] at hxk
      rw [mem_segment_pt_iff P e hcb1] at hxk
      obtain ⟨t, ht, rfl⟩ := hxk
      refine ⟨ClosedPolygon.edge_subset_carrier (ClosedPolygon.pt_mem_edge
        ⟨le_trans (le_trans hca0 hcab.le) ht.1, ht.2⟩), ?_⟩
      intro hopen
      rw [mem_openSegment_pt_iff P e hcab] at hopen
      obtain ⟨s, hs, heq⟩ := hopen
      have := pt_injective P e heq
      linarith [ht.1, hs.2]
    · rw [hp, hq, ← ClosedPolygon.pt_zero] at hxk
      rw [mem_segment_pt_iff P e hca0] at hxk
      obtain ⟨t, ht, rfl⟩ := hxk
      refine ⟨ClosedPolygon.edge_subset_carrier (ClosedPolygon.pt_mem_edge
        ⟨ht.1, le_trans ht.2 (le_trans hcab.le hcb1)⟩), ?_⟩
      intro hopen
      rw [mem_openSegment_pt_iff P e hcab] at hopen
      obtain ⟨s, hs, heq⟩ := hopen
      have := pt_injective P e heq
      linarith [ht.2, hs.1]
    · rw [hp, hq] at hxk
      exact ⟨ClosedPolygon.edge_subset_carrier hxk,
        Set.disjoint_left.1 (hopen_disj_other e' he') hxk⟩
  · rintro ⟨hxcar, hxnot⟩
    rw [ClosedPolygon.carrier, Set.mem_iUnion] at hxcar
    obtain ⟨e', hxe'⟩ := hxcar
    set off : ℕ := if cb < P.len e then 1 else 0
    set tail : ℕ := if 0 < ca then 1 else 0
    have hL_len : L.length = off + (m + 2) + tail := by
      simp only [L, spliceHalf, List.length_append, List.length_map, List.length_range, off, tail]
      split_ifs <;> simp
    by_cases he' : e' = e
    · subst e'
      rw [ClosedPolygon.mem_edge_iff] at hxe'
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxe'
      have ht_out : t ≤ ca ∨ cb ≤ t := by
        by_contra h
        push Not at h
        exact hxnot ((mem_openSegment_pt_iff P e hcab _).2 ⟨t, h, rfl⟩)
      rcases ht_out with hle | hge
      · by_cases hca_pos : 0 < ca
        · have htail : tail = 1 := if_pos hca_pos
          have hk : off + (m + 2) < L.length := by omega
          refine ⟨⟨off + (m + 2), hk⟩, ?_⟩
          change P.pt e t ∈ segment ℝ (L[off + (m + 2)]'hk) (chainNext L a (off + (m + 2)))
          rcases spliceHalf_edge_classify P e hca0 hcab hcb1 (off + (m + 2)) hk with
            ⟨h0, _, _, _⟩ | ⟨_, _, hp, hq⟩ | ⟨e'', he'', _, _, he_eq⟩
          · omega
          · rw [hp, hq, ← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hca0]
            exact ⟨t, ⟨ht0, hle⟩, rfl⟩
          · exfalso
            have : (off + (m + 2) - if cb < P.len e then 1 else 0 : ℕ) = m + 2 := by omega
            rw [this] at he_eq
            have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self (m + 3)
            have h1 : (1 : ZMod (m + 3)) + ((m + 2 : ℕ) : ZMod (m + 3)) = ((m + 3 : ℕ) : ZMod (m + 3)) := by
              push_cast; ring
            have : e + 1 + ((m + 2 : ℕ) : ZMod (m + 3)) = e := by linear_combination h1 + h0
            exact he'' (he_eq.trans this)
        · have ht_zero : t = 0 := le_antisymm (le_trans hle (not_lt.1 hca_pos)) ht0
          subst ht_zero
          rw [ClosedPolygon.pt_zero]
          have hk : off + (m + 1) < L.length := by omega
          refine ⟨⟨off + (m + 1), hk⟩, ?_⟩
          change P.vertex e ∈ segment ℝ (L[off + (m + 1)]'hk) (chainNext L a (off + (m + 1)))
          rcases spliceHalf_edge_classify P e hca0 hcab hcb1 (off + (m + 1)) hk with
            ⟨h0, _, _, _⟩ | ⟨_, hca', _, _⟩ | ⟨e'', _, hp, hq, he_eq⟩
          · omega
          · exact absurd hca' hca_pos
          · rw [hp, hq]
            have hd : off + (m + 1) - (if cb < P.len e then 1 else 0) = m + 1 := by omega
            rw [hd] at he_eq
            have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self (m + 3)
            have h1 : (1 : ZMod (m + 3)) + ((m + 1 : ℕ) : ZMod (m + 3)) + 1 = ((m + 3 : ℕ) : ZMod (m + 3)) := by
              push_cast; ring
            have he_wrap : e'' + 1 = e := by linear_combination (congrArg (· + 1) he_eq) + h1 + h0
            rw [he_wrap]
            exact right_mem_segment ℝ _ _
      · by_cases hcb_lt : cb < P.len e
        · have hk : 0 < L.length := by omega
          refine ⟨⟨0, hk⟩, ?_⟩
          change P.pt e t ∈ segment ℝ (L[0]'hk) (chainNext L a 0)
          rcases spliceHalf_edge_classify P e hca0 hcab hcb1 0 hk with
            ⟨_, _, hp, hq⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, _, _, _⟩
          · rw [hp, hq, ← ClosedPolygon.pt_len, mem_segment_pt_iff P e hcb1]
            exact ⟨t, ⟨hge, ht1⟩, rfl⟩
          · have := spliceHalf_length_ge P e ca cb; omega
          · exfalso
            rename_i e'' _ hp _ _
            have h0eq : L[0]'hk = b := spliceHalf_head P e hcb1
            rw [h0eq] at hp
            have hcb_pos : 0 < cb := lt_of_le_of_lt hca0 hcab
            have hj : P.vertex e'' ∈ P.edge e := hp ▸ ClosedPolygon.pt_mem_edge ⟨hcb_pos.le, hcb_lt.le⟩
            rcases (vertex_mem_edge_iff P e'' e).1 hj with h | h
            · rw [h, ← ClosedPolygon.pt_zero] at hp; exact hcb_pos.ne' (pt_injective P e hp)
            · rw [h, ← ClosedPolygon.pt_len] at hp; exact hcb_lt.ne (pt_injective P e hp)
        · -- `cb = P.len e`, so `t = P.len e`, `P.pt e t = P.vertex (e + 1)` at `k = 0`!
          have ht_len : t = P.len e := le_antisymm ht1 (le_trans (not_lt.1 hcb_lt) hge)
          subst ht_len
          rw [ClosedPolygon.pt_len]
          have hk : 0 < L.length := by omega
          refine ⟨⟨0, hk⟩, ?_⟩
          change P.vertex (e + 1) ∈ segment ℝ (L[0]'hk) (chainNext L a 0)
          have h0eq : L[0]'hk = P.vertex (e + 1) := by
            rw [spliceHalf_head P e hcb1, show cb = P.len e from le_antisymm hcb1 (not_lt.1 hcb_lt),
              ClosedPolygon.pt_len]
          rw [h0eq]
          exact left_mem_segment ℝ _ _
    · -- `e' ≠ e`: find `d = (e' - (e + 1)).val < m + 2`, then `k = off + d`.
      set d := (e' - (e + 1)).val
      have hd_lt : d < m + 2 := by
        have h1 : d < m + 3 := ZMod.val_lt _
        have hne_last : d ≠ m + 2 := by
          intro hd
          have h2 : e' - (e + 1) = ((m + 2 : ℕ) : ZMod (m + 3)) := by
            rw [← hd, ZMod.natCast_zmod_val]
          have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self (m + 3)
          have h3 : (1 : ZMod (m + 3)) + ((m + 2 : ℕ) : ZMod (m + 3)) = ((m + 3 : ℕ) : ZMod (m + 3)) := by
            push_cast; ring
          exact he' (by linear_combination h2 + h3 + h0)
        omega
      have hk : off + d < L.length := by omega
      refine ⟨⟨off + d, hk⟩, ?_⟩
      change x ∈ segment ℝ (L[off + d]'hk) (chainNext L a (off + d))
      rcases spliceHalf_edge_classify P e hca0 hcab hcb1 (off + d) hk with
        ⟨h0, hcb_lt, _, _⟩ | ⟨h1, hca_pos, _, _⟩ | ⟨e'', _, hp, hq, he_eq⟩
      · have hoff : off = 1 := if_pos hcb_lt; omega
      · have htail : tail = 1 := if_pos hca_pos
        change off + d + 1 = L.length at h1
        omega
      · have hsub : off + d - (if cb < P.len e then 1 else 0) = d := by omega
        rw [hsub] at he_eq
        have he''_eq : e'' = e' := by
          rw [he_eq, show (d : ZMod (m + 3)) = e' - (e + 1) from ZMod.natCast_zmod_val _]
          ring
        rw [hp, hq, he''_eq]
        exact hxe'

/-- **Gluing lemma**: Two interior-disjoint simple polygons meeting in a single nondegenerate
line segment `segment ℝ a b` have a union that is again a `SimplePolygon`. -/
theorem glue_simplePolygon_along_segment (U Q : SimplePolygon) {a b : Plane} (hab : a ≠ b)
    (hdisj : Disjoint U.polyInt Q.polyInt)
    (hinter : U.polyRegion ∩ Q.polyRegion = segment ℝ a b) :
    ∃ W : SimplePolygon,
      W.polyRegion = U.polyRegion ∪ Q.polyRegion ∧
      W.polyInt = interior (U.polyRegion ∪ Q.polyRegion) := by
  -- Step 1: `segment ℝ a b ⊆ U.carrier ∩ Q.carrier` and `U.carrier ∩ Q.carrier = segment ℝ a b`.
  have hseg_sub_car : segment ℝ a b ⊆ U.carrier ∩ Q.carrier := by
    intro x hx
    have hxq : x ∈ U.polyRegion ∩ Q.polyRegion := hinter.symm ▸ hx
    have hnotU : x ∉ U.polyInt := by
      intro hxU
      have hcl : x ∈ closure Q.polyInt := hxq.2
      obtain ⟨y, hyU, hyQ⟩ := _root_.mem_closure_iff.1 hcl U.polyInt U.isOpen_polyInt hxU
      exact Set.disjoint_left.1 hdisj hyU hyQ
    have hnotQ : x ∉ Q.polyInt := by
      intro hxQ
      have hcl : x ∈ closure U.polyInt := hxq.1
      obtain ⟨y, hyQ, hyU⟩ := _root_.mem_closure_iff.1 hcl Q.polyInt Q.isOpen_polyInt hxQ
      exact Set.disjoint_left.1 hdisj hyU hyQ
    have hU := hxq.1; rw [U.polyRegion_eq_union] at hU
    have hQ := hxq.2; rw [Q.polyRegion_eq_union] at hQ
    exact ⟨hU.resolve_left hnotU, hQ.resolve_left hnotQ⟩
  have hcar_inter : U.carrier ∩ Q.carrier = segment ℝ a b :=
    Set.Subset.antisymm
      (by rw [← hinter]; exact Set.inter_subset_inter U.carrier_subset_polyRegion Q.carrier_subset_polyRegion)
      hseg_sub_car
  -- Step 2: `segment ℝ a b` lies on a single edge `eU` of `U` and a single edge `eQ` of `Q`.
  obtain ⟨eU, heU⟩ := segment_subset_edge_of_subset_carrier U hab
    (hseg_sub_car.trans Set.inter_subset_left)
  obtain ⟨eQ, heQ⟩ := segment_subset_edge_of_subset_carrier Q hab
    (hseg_sub_car.trans Set.inter_subset_right)
  -- Express `a, b` along `eU` and `eQ`.
  obtain ⟨ca, hca, haU⟩ := ClosedPolygon.mem_edge_iff.1 (heU (left_mem_segment ℝ a b))
  obtain ⟨cb, hcb, hbU⟩ := ClosedPolygon.mem_edge_iff.1 (heU (right_mem_segment ℝ a b))
  have hcab_ne : ca ≠ cb := fun h => hab (by rw [haU, hbU, h])
  -- Helper proving the result under the normalized ordering `ca < cb` on `U` and `db < da` on `Q`.
  suffices hnorm : ∀ (U' Q' : SimplePolygon) (a' b' : Plane) (eU' : ZMod (U'.m + 3))
      (eQ' : ZMod (Q'.m + 3)) (ca' cb' da' db' : ℝ),
      a' ≠ b' →
      Disjoint U'.polyInt Q'.polyInt →
      U'.polyRegion ∩ Q'.polyRegion = segment ℝ a' b' →
      U'.carrier ∩ Q'.carrier = segment ℝ a' b' →
      0 ≤ ca' → ca' < cb' → cb' ≤ U'.poly.len eU' →
      a' = U'.poly.pt eU' ca' → b' = U'.poly.pt eU' cb' →
      0 ≤ db' → db' < da' → da' ≤ Q'.poly.len eQ' →
      a' = Q'.poly.pt eQ' da' → b' = Q'.poly.pt eQ' db' →
      ∃ W : SimplePolygon,
        W.polyRegion = U'.polyRegion ∪ Q'.polyRegion ∧
        W.polyInt = interior (U'.polyRegion ∪ Q'.polyRegion) by
    -- Normalize `(a, b)` so `ca < cb`, then reverse `Q` if needed so `db < da`.
    have hnorm_U : ∀ (a' b' : Plane) (ca' cb' : ℝ),
        a' ≠ b' →
        U.polyRegion ∩ Q.polyRegion = segment ℝ a' b' →
        U.carrier ∩ Q.carrier = segment ℝ a' b' →
        segment ℝ a' b' ⊆ Q.poly.edge eQ →
        0 ≤ ca' → ca' < cb' → cb' ≤ U.poly.len eU →
        a' = U.poly.pt eU ca' → b' = U.poly.pt eU cb' →
        ∃ W : SimplePolygon,
          W.polyRegion = U.polyRegion ∪ Q.polyRegion ∧
          W.polyInt = interior (U.polyRegion ∪ Q.polyRegion) := by
      intro a' b' ca' cb' hab' hinter' hcar' heQ' hca'0 hcab' hcb'1 haU' hbU'
      obtain ⟨da', hda', haQ'⟩ := ClosedPolygon.mem_edge_iff.1 (heQ' (left_mem_segment ℝ a' b'))
      obtain ⟨db', hdb', hbQ'⟩ := ClosedPolygon.mem_edge_iff.1 (heQ' (right_mem_segment ℝ a' b'))
      have hdab_ne : da' ≠ db' := fun h => hab' (by rw [haQ', hbQ', h])
      rcases lt_or_gt_of_ne hdab_ne with hlt | hgt
      · -- Reverse `Q`!
        let Qr := Q.reverse
        let eQr : ZMod (Q.m + 3) := -(eQ + 1)
        have hlen_rev : Qr.poly.len eQr = Q.poly.len eQ := by
          change (reverseClosedPolygon Q.poly).len (-(eQ + 1)) = Q.poly.len eQ
          simp only [ClosedPolygon.len, reverseClosedPolygon]
          have h1 : -(-(eQ + 1)) = eQ + 1 := by ring
          have h2 : -(-(eQ + 1) + 1) = eQ := by ring
          rw [h2, h1, norm_sub_rev]
        have hpt_rev : ∀ t : ℝ, Qr.poly.pt eQr (Q.poly.len eQ - t) = Q.poly.pt eQ t := by
          intro t
          change (reverseClosedPolygon Q.poly).pt (-(eQ + 1)) (Q.poly.len eQ - t) = Q.poly.pt eQ t
          have h1 : -(-(eQ + 1)) = eQ + 1 := by ring
          have h2 : -(-(eQ + 1) + 1) = eQ := by ring
          have htang : (reverseClosedPolygon Q.poly).tang (-(eQ + 1)) = -Q.poly.tang eQ := by
            simp only [ClosedPolygon.tang, reverseClosedPolygon, dir]
            rw [h2, h1, show Q.poly.vertex eQ - Q.poly.vertex (eQ + 1) =
              -(Q.poly.vertex (eQ + 1) - Q.poly.vertex eQ) by abel, norm_neg, smul_neg]
          simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
          rw [htang]
          change Q.poly.vertex (-(-(eQ + 1))) + (Q.poly.len eQ - t) • -Q.poly.tang eQ =
            Q.poly.vertex eQ + t • Q.poly.tang eQ
          rw [h1, ← ClosedPolygon.pt_len (P := Q.poly) (i := eQ)]
          simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]
          module
        obtain ⟨W, hWr, hWi⟩ := hnorm U Qr a' b' eU eQr ca' cb' (Q.poly.len eQ - da') (Q.poly.len eQ - db')
          hab' (by rw [Q.polyInt_reverse]; exact hdisj) (by rw [Q.polyRegion_reverse]; exact hinter')
          (by rw [Q.carrier_reverse]; exact hcar') hca'0 hcab' hcb'1 haU' hbU'
          (by linarith [hdb'.2]) (by linarith) (by rw [hlen_rev]; linarith [hda'.1])
          (by rw [hpt_rev, ← haQ']) (by rw [hpt_rev, ← hbQ'])
        exact ⟨W, by rw [Q.polyRegion_reverse] at hWr; exact hWr,
          by rw [Q.polyRegion_reverse] at hWi; exact hWi⟩
      · exact hnorm U Q a' b' eU eQ ca' cb' da' db' hab' hdisj hinter' hcar'
          hca'0 hcab' hcb'1 haU' hbU' hdb'.1 hgt hda'.2 haQ' hbQ'
    rcases lt_or_gt_of_ne hcab_ne with hlt | hgt
    · exact hnorm_U a b ca cb hab hinter hcar_inter heQ hca.1 hlt hcb.2 haU hbU
    · exact hnorm_U b a cb ca hab.symm (by rwa [segment_symm]) (by rwa [segment_symm])
        (by rwa [segment_symm]) hcb.1 hgt hca.2 hbU haU
  -- Now prove the normalized gluing lemma!
  intro U Q a b eU eQ ca cb da db hab hdisj hinter hcar_inter
    hca0 hcab hcb1 haU hbU hdb0 hdba hda1 haQ hbQ
  set LU := spliceHalf U.poly eU ca cb
  set LQ := spliceHalf Q.poly eQ db da
  set L := LU ++ LQ
  have hLU_ge : 2 ≤ LU.length := spliceHalf_length_ge U.poly eU ca cb
  have hLQ_ge : 2 ≤ LQ.length := spliceHalf_length_ge Q.poly eQ db da
  have hL_ge : 4 ≤ L.length := by simp only [L, List.length_append]; omega
  have hLU_head : LU[0]'(by omega) = b := by rw [hbU]; exact spliceHalf_head U.poly eU hcb1
  have hLQ_head : LQ[0]'(by omega) = a := by rw [haQ]; exact spliceHalf_head Q.poly eQ hda1
  have hLU_nodup : LU.Nodup := spliceHalf_nodup U.poly eU hca0 hcab hcb1
  have hLQ_nodup : LQ.Nodup := spliceHalf_nodup Q.poly eQ hdb0 hdba hda1
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hLU_nodup, hLQ_nodup, ?_⟩
    intro x hxU y hyQ heq
    subst heq
    have hU_p := spliceHalf_mem_props U.poly eU hca0 hcab hcb1 x hxU
    have hQ_p := spliceHalf_mem_props Q.poly eQ hdb0 hdba hda1 x hyQ
    have hx_seg : x ∈ segment ℝ a b := hcar_inter ▸ ⟨hU_p.1, hQ_p.1⟩
    have hxb : x = b := by
      rw [hbU]
      exact hU_p.2 (by rwa [← haU, ← hbU])
    have hxa : x = a := by
      rw [haQ]
      exact hQ_p.2 (by rw [← hbQ, ← haQ, segment_symm]; exact hx_seg)
    exact hab (hxa.symm.trans hxb)
  -- Helper: cyclic next element of `L` at index `k < L.length`.
  haveI : NeZero L.length := ⟨by omega⟩
  let vert : ZMod L.length → Plane := fun i => L[i.val]'(ZMod.val_lt i)
  have hvert_inj : Function.Injective vert := by
    intro i j hij
    have h := (List.nodup_iff_injective_getElem.1 hL_nodup)
      (a₁ := ⟨i.val, ZMod.val_lt i⟩) (a₂ := ⟨j.val, ZMod.val_lt j⟩) hij
    exact ZMod.val_injective L.length (congrArg Fin.val h)
  -- Express each cyclic edge `segment ℝ (vert i) (vert (i + 1))` as a `LU`-edge or `LQ`-edge.
  have hedge_eq : ∀ (i : ZMod L.length),
      (∃ (hi : i.val < LU.length),
        vert i = LU[i.val]'hi ∧ vert (i + 1) = chainNext LU a i.val) ∨
      (∃ (hi : LU.length ≤ i.val) (hj : i.val - LU.length < LQ.length),
        vert i = LQ[i.val - LU.length]'hj ∧ vert (i + 1) = chainNext LQ b (i.val - LU.length)) := by
    intro i
    have hi_lt : i.val < L.length := ZMod.val_lt i
    have hL_len : L.length = LU.length + LQ.length := List.length_append
    have hnext_val : (i + 1).val = if i.val + 1 < L.length then i.val + 1 else 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega : L.length ≠ 1)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : i.val + 1 = L.length := by omega
        rw [heq, Nat.mod_self]
    by_cases hiU : i.val < LU.length
    · left
      refine ⟨hiU, by simp only [vert, L, List.getElem_append_left hiU], ?_⟩
      simp only [vert, chainNext]
      by_cases hi1 : i.val + 1 < LU.length
      · have hlt : i.val + 1 < L.length := by omega
        simp only [hi1, ↓reduceDIte]
        have hv : (i + 1).val = i.val + 1 := by rw [hnext_val, if_pos hlt]
        simp only [hv, L, List.getElem_append_left hi1]
      · have heq : i.val + 1 = LU.length := by omega
        have hlt : i.val + 1 < L.length := by omega
        simp only [hi1, ↓reduceDIte]
        have hv : (i + 1).val = LU.length := by rw [hnext_val, if_pos hlt, heq]
        simp only [hv, L, List.getElem_append_right le_rfl, Nat.sub_self, hLQ_head]
    · right
      have hge : LU.length ≤ i.val := not_lt.1 hiU
      have hj : i.val - LU.length < LQ.length := by omega
      refine ⟨hge, hj, by simp only [vert, L, List.getElem_append_right hge], ?_⟩
      simp only [vert, chainNext]
      by_cases hj1 : i.val - LU.length + 1 < LQ.length
      · have hlt : i.val + 1 < L.length := by omega
        simp only [hj1, ↓reduceDIte]
        have hv : (i + 1).val = i.val + 1 := by rw [hnext_val, if_pos hlt]
        have hsub : i.val + 1 - LU.length = i.val - LU.length + 1 := by omega
        simp only [hv, L, List.getElem_append_right (by omega : LU.length ≤ i.val + 1), hsub]
      · have hnot : ¬ i.val + 1 < L.length := by omega
        simp only [hj1, ↓reduceDIte]
        have hv : (i + 1).val = 0 := by rw [hnext_val, if_neg hnot]
        simp only [hv, L, List.getElem_append_left (by omega : 0 < LU.length), hLU_head]
  -- Helper for same-half `edges_meet`: two distinct edges of `spliceHalf P e c₁ c₂` meet only at
  -- endpoints of the first edge!
  have hsame_half : ∀ {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3)) {c₁ c₂ : ℝ}
      (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ ≤ P.len e)
      (k₁ k₂ : ℕ) (hk₁ : k₁ < (spliceHalf P e c₁ c₂).length)
      (hk₂ : k₂ < (spliceHalf P e c₁ c₂).length) (hne : k₁ ≠ k₂),
      segment ℝ ((spliceHalf P e c₁ c₂)[k₁]'hk₁) (chainNext (spliceHalf P e c₁ c₂) (P.pt e c₁) k₁) ∩
      segment ℝ ((spliceHalf P e c₁ c₂)[k₂]'hk₂) (chainNext (spliceHalf P e c₁ c₂) (P.pt e c₁) k₂) ⊆
      {(spliceHalf P e c₁ c₂)[k₁]'hk₁, chainNext (spliceHalf P e c₁ c₂) (P.pt e c₁) k₁} := by
    intro m P e c₁ c₂ hc₁ h12 hc₂ k₁ k₂ hk₁ hk₂ hne
    have hdisj_ends : ∀ x,
        x ∈ segment ℝ (P.pt e c₂) (P.vertex (e + 1)) →
        x ∈ segment ℝ (P.vertex e) (P.pt e c₁) → False := by
      intro x hx1 hx2
      rw [← ClosedPolygon.pt_len, mem_segment_pt_iff P e hc₂] at hx1
      rw [← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hc₁] at hx2
      obtain ⟨t₁, ht₁, rfl⟩ := hx1
      obtain ⟨t₂, ht₂, heq⟩ := hx2
      have := pt_injective P e heq
      linarith [ht₁.1, ht₂.2]
    rcases spliceHalf_edge_classify P e hc₁ h12 hc₂ k₁ hk₁ with
      ⟨hk1_0, hc₂_lt, hp1, hq1⟩ | ⟨hk1_last, hc₁_pos, hp1, hq1⟩ | ⟨e₁, he₁, hp1, hq1, he₁_def⟩ <;>
    rcases spliceHalf_edge_classify P e hc₁ h12 hc₂ k₂ hk₂ with
      ⟨hk2_0, _, hp2, hq2⟩ | ⟨hk2_last, _, hp2, hq2⟩ | ⟨e₂, he₂, hp2, hq2, he₂_def⟩
    · exact absurd (hk1_0.trans hk2_0.symm) hne
    · rw [hp1, hq1, hp2, hq2]; intro x ⟨hx1, hx2⟩; exact absurd hx2 (hdisj_ends x hx1)
    · rw [hp1, hq1, hp2, hq2]
      intro x ⟨hx1, hx2⟩
      have hx1' : x ∈ P.edge e := by
        rw [← ClosedPolygon.pt_len, mem_segment_pt_iff P e hc₂] at hx1
        obtain ⟨t, ht, rfl⟩ := hx1
        exact ClosedPolygon.pt_mem_edge ⟨le_trans (le_trans hc₁ h12.le) ht.1, ht.2⟩
      have hm := P.edges_meet e e₂ he₂.symm ⟨hx1', hx2⟩
      rcases hm with rfl | rfl
      · exfalso
        rw [← ClosedPolygon.pt_len, mem_segment_pt_iff P e hc₂] at hx1
        obtain ⟨t, ht, heq⟩ := hx1
        rw [← ClosedPolygon.pt_zero] at heq
        have := pt_injective P e heq
        linarith [ht.1]
      · exact Or.inr rfl
    · rw [hp1, hq1, hp2, hq2]; intro x ⟨hx1, hx2⟩; exact absurd hx1 (hdisj_ends x hx2)
    · exact absurd (by omega : k₁ = k₂) hne
    · rw [hp1, hq1, hp2, hq2]
      intro x ⟨hx1, hx2⟩
      have hx1' : x ∈ P.edge e := by
        rw [← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hc₁] at hx1
        obtain ⟨t, ht, rfl⟩ := hx1
        exact ClosedPolygon.pt_mem_edge ⟨ht.1, le_trans ht.2 (le_trans h12.le hc₂)⟩
      have hm := P.edges_meet e e₂ he₂.symm ⟨hx1', hx2⟩
      rcases hm with rfl | rfl
      · exact Or.inl rfl
      · exfalso
        rw [← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hc₁] at hx1
        obtain ⟨t, ht, heq⟩ := hx1
        rw [← ClosedPolygon.pt_len] at heq
        have := pt_injective P e heq
        linarith [ht.2]
    · rw [hp1, hq1, hp2, hq2]
      intro x ⟨hx1, hx2⟩
      have hx2' : x ∈ P.edge e := by
        rw [← ClosedPolygon.pt_len, mem_segment_pt_iff P e hc₂] at hx2
        obtain ⟨t, ht, rfl⟩ := hx2
        exact ClosedPolygon.pt_mem_edge ⟨le_trans (le_trans hc₁ h12.le) ht.1, ht.2⟩
      exact P.edges_meet e₁ e he₁ ⟨hx1, hx2'⟩
    · rw [hp1, hq1, hp2, hq2]
      intro x ⟨hx1, hx2⟩
      have hx2' : x ∈ P.edge e := by
        rw [← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hc₁] at hx2
        obtain ⟨t, ht, rfl⟩ := hx2
        exact ClosedPolygon.pt_mem_edge ⟨ht.1, le_trans ht.2 (le_trans h12.le hc₂)⟩
      exact P.edges_meet e₁ e he₁ ⟨hx1, hx2'⟩
    · rw [hp1, hq1, hp2, hq2]
      have he12 : e₁ ≠ e₂ := by
        intro heq
        set off : ℕ := if c₂ < P.len e then 1 else 0
        have h1 : ((k₁ - off : ℕ) : ZMod (m + 3)) = ((k₂ - off : ℕ) : ZMod (m + 3)) := by
          linear_combination heq - he₁_def + he₂_def
        have hlen : (spliceHalf P e c₁ c₂).length = off + (m + 2) + (if 0 < c₁ then 1 else 0) := by
          simp only [spliceHalf, List.length_append, List.length_map, List.length_range, off]
          split_ifs <;> simp
        have hk_bounds : ∀ (k : ℕ) (hk : k < (spliceHalf P e c₁ c₂).length) (e' : ZMod (m + 3)),
            e' ≠ e →
            (spliceHalf P e c₁ c₂)[k]'hk = P.vertex e' →
            e' = e + 1 + ((k - off : ℕ) : ZMod (m + 3)) →
            off ≤ k ∧ k < off + (m + 2) := by
          intro k hk e' he' hpk hdef
          have hlo : off ≤ k := by
            by_cases hlt : c₂ < P.len e
            · have hoff : off = 1 := if_pos hlt
              by_contra h0
              have hk0 : k = 0 := by omega
              subst hk0
              rw [spliceHalf_head P e hc₂] at hpk
              have hc₂_pos : 0 < c₂ := lt_of_le_of_lt hc₁ h12
              have hj : P.vertex e' ∈ P.edge e := hpk ▸ ClosedPolygon.pt_mem_edge ⟨hc₂_pos.le, hlt.le⟩
              rcases (vertex_mem_edge_iff P e' e).1 hj with rfl | rfl
              · exact he' rfl
              · rw [← ClosedPolygon.pt_len] at hpk; exact hlt.ne (pt_injective P e hpk)
            · have hoff : off = 0 := if_neg hlt; omega
          have hhi : k < off + (m + 2) := by
            by_contra hge
            have hkeq : k = off + (m + 2) := by
              split_ifs at hlen <;> omega
            have hsub : k - off = m + 2 := by omega
            rw [hsub] at hdef
            have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self (m + 3)
            have h3 : (1 : ZMod (m + 3)) + ((m + 2 : ℕ) : ZMod (m + 3)) = ((m + 3 : ℕ) : ZMod (m + 3)) := by
              push_cast; ring
            exact he' (by linear_combination hdef + h3 + h0)
          exact ⟨hlo, hhi⟩
        have hb1 := hk_bounds k₁ hk₁ e₁ he₁ hp1 he₁_def
        have hb2 := hk_bounds k₂ hk₂ e₂ he₂ hp2 he₂_def
        have hval := congrArg ZMod.val h1
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k₁ - off < m + 3),
          Nat.mod_eq_of_lt (by omega : k₂ - off < m + 3)] at hval
        exact hne (by omega)
      exact P.edges_meet e₁ e₂ he12
  -- Helper for cross-half `edges_meet`: if `x ∈ {P.pt e c₁, P.pt e c₂}` lies on edge `k` of
  -- `spliceHalf P e c₁ c₂`, then `x` is one of the two endpoints of edge `k`!
  have hcross_end : ∀ {m : ℕ} (P : ClosedPolygon m) (e : ZMod (m + 3)) {c₁ c₂ : ℝ}
      (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ ≤ P.len e)
      (k : ℕ) (hk : k < (spliceHalf P e c₁ c₂).length) (x : Plane),
      x ∈ segment ℝ ((spliceHalf P e c₁ c₂)[k]'hk) (chainNext (spliceHalf P e c₁ c₂) (P.pt e c₁) k) →
      (x = P.pt e c₁ ∨ x = P.pt e c₂) →
      x ∈ ({(spliceHalf P e c₁ c₂)[k]'hk, chainNext (spliceHalf P e c₁ c₂) (P.pt e c₁) k} : Set Plane) := by
    intro m P e c₁ c₂ hc₁ h12 hc₂ k hk x hxk hxab
    rcases spliceHalf_edge_classify P e hc₁ h12 hc₂ k hk with
      ⟨_, _, hp, hq⟩ | ⟨_, _, hp, hq⟩ | ⟨e', he', hp, hq, _⟩
    · rw [hp, hq] at hxk ⊢
      rcases hxab with rfl | rfl
      · exfalso
        rw [← ClosedPolygon.pt_len, mem_segment_pt_iff P e hc₂] at hxk
        obtain ⟨t, ht, heq⟩ := hxk
        have := pt_injective P e heq; linarith [ht.1]
      · exact Or.inl rfl
    · rw [hp, hq] at hxk ⊢
      rcases hxab with rfl | rfl
      · exact Or.inr rfl
      · exfalso
        rw [← ClosedPolygon.pt_zero, mem_segment_pt_iff P e hc₁] at hxk
        obtain ⟨t, ht, heq⟩ := hxk
        have := pt_injective P e heq; linarith [ht.2]
    · rw [hp, hq] at hxk ⊢
      have hxe : x ∈ P.edge e := by
        rcases hxab with rfl | rfl
        · exact ClosedPolygon.pt_mem_edge ⟨hc₁, le_trans h12.le hc₂⟩
        · exact ClosedPolygon.pt_mem_edge ⟨le_trans hc₁ h12.le, hc₂⟩
      exact P.edges_meet e' e he' ⟨hxk, hxe⟩
  -- Build the `PreClosedPolygon L.length`!
  let pre : PreClosedPolygon L.length :=
    { hN := by omega
      vertex := vert
      vertex_inj := hvert_inj
      edges_meet := fun i j hij => by
        have hval_ne : i.val ≠ j.val := fun h => hij (ZMod.val_injective L.length h)
        rcases hedge_eq i with ⟨hiU, hpi, hqi⟩ | ⟨hiQ, hiQ', hpi, hqi⟩ <;>
        rcases hedge_eq j with ⟨hjU, hpj, hqj⟩ | ⟨hjQ, hjQ', hpj, hqj⟩
        · rw [hpi, hqi, hpj, hqj, haU]
          exact hsame_half U.poly eU hca0 hcab hcb1 i.val j.val hiU hjU hval_ne
        · rw [hpi, hqi, hpj, hqj]
          intro x ⟨hxi, hxj⟩
          have hxi_sub : x ∈ U.carrier \ openSegment ℝ a b := by
            rw [SimplePolygon.carrier, haU, hbU, ← spliceHalf_carrier U.poly eU hca0 hcab hcb1]
            exact Set.mem_iUnion.2 ⟨⟨i.val, hiU⟩, by rw [← haU]; exact hxi⟩
          have hxj_sub : x ∈ Q.carrier \ openSegment ℝ b a := by
            rw [SimplePolygon.carrier, hbQ, haQ, ← spliceHalf_carrier Q.poly eQ hdb0 hdba hda1]
            exact Set.mem_iUnion.2 ⟨⟨j.val - LU.length, hjQ'⟩, by rw [← hbQ]; exact hxj⟩
          have hx_seg : x ∈ segment ℝ a b := hcar_inter ▸ ⟨hxi_sub.1, hxj_sub.1⟩
          have hx_end : x = a ∨ x = b := by
            by_contra h
            push Not at h
            have hopen : x ∈ openSegment ℝ a b := by
              rw [segment_eq_image ℝ] at hx_seg
              obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx_seg
              have ht0' : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; exact h.1 (by simp))
              have ht1' : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; exact h.2 (by simp))
              rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
            exact hxi_sub.2 hopen
          rw [haU] at hxi ⊢
          exact hcross_end U.poly eU hca0 hcab hcb1 i.val hiU x hxi
            (hx_end.imp (fun h => h.trans haU) (fun h => h.trans hbU))
        · rw [hpi, hqi, hpj, hqj]
          intro x ⟨hxi, hxj⟩
          have hxi_sub : x ∈ Q.carrier \ openSegment ℝ b a := by
            rw [SimplePolygon.carrier, hbQ, haQ, ← spliceHalf_carrier Q.poly eQ hdb0 hdba hda1]
            exact Set.mem_iUnion.2 ⟨⟨i.val - LU.length, hiQ'⟩, by rw [← hbQ]; exact hxi⟩
          have hxj_sub : x ∈ U.carrier \ openSegment ℝ a b := by
            rw [SimplePolygon.carrier, haU, hbU, ← spliceHalf_carrier U.poly eU hca0 hcab hcb1]
            exact Set.mem_iUnion.2 ⟨⟨j.val, hjU⟩, by rw [← haU]; exact hxj⟩
          have hx_seg : x ∈ segment ℝ a b := hcar_inter ▸ ⟨hxj_sub.1, hxi_sub.1⟩
          have hx_end : x = b ∨ x = a := by
            by_contra h
            push Not at h
            have hopen : x ∈ openSegment ℝ a b := by
              rw [segment_eq_image ℝ] at hx_seg
              obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx_seg
              have ht0' : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; exact h.2 (by simp))
              have ht1' : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; exact h.1 (by simp))
              rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
            exact hxj_sub.2 hopen
          rw [hbQ] at hxi ⊢
          exact hcross_end Q.poly eQ hdb0 hdba hda1 (i.val - LU.length) hiQ' x hxi
            (hx_end.imp (fun h => h.trans hbQ) (fun h => h.trans haQ))
        · rw [hpi, hqi, hpj, hqj, hbQ]
          exact hsame_half Q.poly eQ hdb0 hdba hda1 (i.val - LU.length) (j.val - LU.length)
            hiQ' hjQ' (by omega) }
  -- Step 3: `pre.carrier = (U.carrier ∪ Q.carrier) \ openSegment ℝ a b`.
  have hpre_car : pre.carrier = (U.carrier ∪ Q.carrier) \ openSegment ℝ a b := by
    have hopen_symm : openSegment ℝ b a = openSegment ℝ a b := openSegment_symm ℝ b a
    ext x
    simp only [PreClosedPolygon.carrier, pre, Set.mem_iUnion, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      rcases hedge_eq i with ⟨hiU, hpi, hqi⟩ | ⟨_, hiQ', hpi, hqi⟩
      · rw [hpi, hqi] at hi
        have hx : x ∈ U.carrier \ openSegment ℝ a b := by
          rw [SimplePolygon.carrier, haU, hbU, ← spliceHalf_carrier U.poly eU hca0 hcab hcb1]
          exact Set.mem_iUnion.2 ⟨⟨i.val, hiU⟩, by rw [← haU]; exact hi⟩
        exact ⟨Or.inl hx.1, hx.2⟩
      · rw [hpi, hqi] at hi
        have hx : x ∈ Q.carrier \ openSegment ℝ b a := by
          rw [SimplePolygon.carrier, hbQ, haQ, ← spliceHalf_carrier Q.poly eQ hdb0 hdba hda1]
          exact Set.mem_iUnion.2 ⟨⟨i.val - LU.length, hiQ'⟩, by rw [← hbQ]; exact hi⟩
        exact ⟨Or.inr hx.1, hopen_symm ▸ hx.2⟩
    · rintro ⟨hxU | hxQ, hxnot⟩
      · have hx : x ∈ U.poly.carrier \ openSegment ℝ (U.poly.pt eU ca) (U.poly.pt eU cb) :=
          ⟨hxU, by rwa [← haU, ← hbU]⟩
        rw [← spliceHalf_carrier U.poly eU hca0 hcab hcb1, Set.mem_iUnion] at hx
        obtain ⟨⟨k, hk⟩, hxk⟩ := hx
        change k < LU.length at hk
        change x ∈ segment ℝ (LU[k]'hk) (chainNext LU (U.poly.pt eU ca) k) at hxk
        let i : ZMod L.length := (k : ZMod L.length)
        have hi_val : i.val = k := by
          simp only [i, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [L, List.length_append]; omega : k < L.length)]
        refine ⟨i, ?_⟩
        rcases hedge_eq i with ⟨hiU, hpi, hqi⟩ | ⟨hiQ, _, _, _⟩
        · rw [hpi, hqi, haU]; simpa [hi_val] using hxk
        · omega
      · have hx : x ∈ Q.poly.carrier \ openSegment ℝ (Q.poly.pt eQ db) (Q.poly.pt eQ da) :=
          ⟨hxQ, by rwa [← hbQ, ← haQ, hopen_symm]⟩
        rw [← spliceHalf_carrier Q.poly eQ hdb0 hdba hda1, Set.mem_iUnion] at hx
        obtain ⟨⟨k, hk⟩, hxk⟩ := hx
        change k < LQ.length at hk
        change x ∈ segment ℝ (LQ[k]'hk) (chainNext LQ (Q.poly.pt eQ db) k) at hxk
        let i : ZMod L.length := ((LU.length + k : ℕ) : ZMod L.length)
        have hi_val : i.val = LU.length + k := by
          simp only [i, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by simp only [L, List.length_append]; omega : LU.length + k < L.length)]
        refine ⟨i, ?_⟩
        rcases hedge_eq i with ⟨hiU, _, _⟩ | ⟨_, hiQ', hpi, hqi⟩
        · omega
        · rw [hpi, hqi, hbQ]
          have hsub : i.val - LU.length = k := by omega
          simpa [hsub] using hxk
  -- Step 4: Eliminate collinear vertices to obtain `W : SimplePolygon`.
  obtain ⟨W, hW_car⟩ := pre.toSimplePolygon
  rw [hpre_car] at hW_car
  -- Step 5: Identify `W.polyInt = interior (U.polyRegion ∪ Q.polyRegion)` via
  -- `polyInt_eq_of_open_connected_bounded`!
  set R := U.polyRegion ∪ Q.polyRegion
  set S := interior R
  have hopen_local : ∀ x ∈ openSegment ℝ a b, ∃ r > 0,
      ball x r ⊆ R ∧ (ball x r ∩ U.polyInt).Nonempty ∧ (ball x r ∩ Q.polyInt).Nonempty := by
    intro x hx
    rw [haU, hbU, mem_openSegment_pt_iff U.poly eU hcab] at hx
    obtain ⟨c₁, ⟨hc₁a, hc₁b⟩, rfl⟩ := hx
    have hxQ : U.poly.pt eU c₁ ∈ openSegment ℝ b a := by
      rw [openSegment_symm, haU, hbU, mem_openSegment_pt_iff U.poly eU hcab]
      exact ⟨c₁, ⟨hc₁a, hc₁b⟩, rfl⟩
    rw [hbQ, haQ, mem_openSegment_pt_iff Q.poly eQ hdba] at hxQ
    obtain ⟨c₂, ⟨hc₂b, hc₂a⟩, hpt_eq⟩ := hxQ
    obtain ⟨r₁, hr₁, _, hzero₁, hside₁⟩ :=
      ClosedPolygon.local_half_balls U.poly eU (lt_of_le_of_lt hca0 hc₁a) (lt_of_lt_of_le hc₁b hcb1)
    obtain ⟨r₂, hr₂, _, hzero₂, hside₂⟩ :=
      ClosedPolygon.local_half_balls Q.poly eQ (lt_of_le_of_lt hdb0 hc₂b) (lt_of_lt_of_le hc₂a hda1)
    have htang_neg : Q.poly.tang eQ = -U.poly.tang eU := by
      have h1 : b - a = (cb - ca) • U.poly.tang eU := by
        rw [haU, hbU]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
      have h2 : a - b = (da - db) • Q.poly.tang eQ := by
        rw [haQ, hbQ]; simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
      have h3 : (da - db) • Q.poly.tang eQ = -((cb - ca) • U.poly.tang eU) := by
        rw [← h1, ← h2]; abel
      have hnorm_eq : da - db = cb - ca := by
        have hn := congrArg norm h3
        rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 hdba), abs_of_pos (sub_pos.2 hcab),
          ClosedPolygon.isDirection_tang, ClosedPolygon.isDirection_tang,
          mul_one, mul_one] at hn
        exact hn
      rw [hnorm_eq, ← smul_neg] at h3
      exact smul_right_injective Plane (sub_pos.2 hcab).ne' h3
    have hcoord_neg : ∀ y : Plane,
        coordAcross (Q.poly.vertex eQ) (Q.poly.tang eQ) y =
        -coordAcross (U.poly.vertex eU) (U.poly.tang eU) y := by
      intro y
      have hpt1 : y - U.poly.vertex eU = (y - U.poly.pt eU c₁) + c₁ • U.poly.tang eU := by
        simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
      have hpt2 : y - Q.poly.vertex eQ = (y - Q.poly.pt eQ c₂) + c₂ • Q.poly.tang eQ := by
        simp only [ClosedPolygon.pt, ClosedPolygon.off, zero_smul, add_zero]; module
      simp only [coordAcross]
      rw [hpt1, hpt2, det_add_right, det_add_right, det_smul_right, det_smul_right,
        det_self, det_self, mul_zero, mul_zero, add_zero, add_zero, ← hpt_eq, htang_neg]
      simp only [det, PiLp.neg_apply]; ring
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    set x := U.poly.pt eU c₁
    set Hpos := ball x r ∩ {y | 0 < coordAcross (U.poly.vertex eU) (U.poly.tang eU) y}
    set Hneg := ball x r ∩ {y | coordAcross (U.poly.vertex eU) (U.poly.tang eU) y < 0}
    have hHpos_ne : Hpos.Nonempty := by
      refine ⟨U.poly.off eU c₁ (r / 2), ?_, ?_⟩
      · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_of_pos (by linarith)]; linarith
      · simp; linarith
    have hHneg_ne : Hneg.Nonempty := by
      refine ⟨U.poly.off eU c₁ (-(r / 2)), ?_, ?_⟩
      · rw [mem_ball, ClosedPolygon.dist_off_pt, abs_neg, abs_of_pos (by linarith)]; linarith
      · simp; linarith
    have hsub1 : ball x r ⊆ ball x r₁ := ball_subset_ball (min_le_left _ _)
    have hsub2 : ball x r ⊆ ball (Q.poly.pt eQ c₂) r₂ := by
      rw [← hpt_eq]; exact ball_subset_ball (min_le_right _ _)
    have hboth : (Hpos ⊆ U.polyInt ∧ Hneg ⊆ Q.polyInt) ∨ (Hneg ⊆ U.polyInt ∧ Hpos ⊆ Q.polyInt) := by
      rcases hside₁ with ⟨hUpos, _⟩ | ⟨hUneg, _⟩ <;> rcases hside₂ with ⟨hQpos, _⟩ | ⟨hQneg, _⟩
      · left
        refine ⟨fun y hy => hUpos ⟨hsub1 hy.1, hy.2⟩, fun y hy => hQpos ⟨hsub2 hy.1, ?_⟩⟩
        have hy2 : coordAcross (U.poly.vertex eU) (U.poly.tang eU) y < 0 := hy.2
        simp only [mem_setOf_eq, hcoord_neg]; linarith
      · exfalso
        obtain ⟨y, hy⟩ := hHpos_ne
        have hy2 : 0 < coordAcross (U.poly.vertex eU) (U.poly.tang eU) y := hy.2
        have hyU : y ∈ U.polyInt := hUpos ⟨hsub1 hy.1, hy2⟩
        have hyQ : y ∈ Q.polyInt := hQneg ⟨hsub2 hy.1, by simp only [mem_setOf_eq, hcoord_neg]; linarith⟩
        exact Set.disjoint_left.1 hdisj hyU hyQ
      · exfalso
        obtain ⟨y, hy⟩ := hHneg_ne
        have hy2 : coordAcross (U.poly.vertex eU) (U.poly.tang eU) y < 0 := hy.2
        have hyU : y ∈ U.polyInt := hUneg ⟨hsub1 hy.1, hy2⟩
        have hyQ : y ∈ Q.polyInt := hQpos ⟨hsub2 hy.1, by simp only [mem_setOf_eq, hcoord_neg]; linarith⟩
        exact Set.disjoint_left.1 hdisj hyU hyQ
      · right
        refine ⟨fun y hy => hUneg ⟨hsub1 hy.1, hy.2⟩, fun y hy => hQneg ⟨hsub2 hy.1, ?_⟩⟩
        have hy2 : 0 < coordAcross (U.poly.vertex eU) (U.poly.tang eU) y := hy.2
        simp only [mem_setOf_eq, hcoord_neg]; linarith
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · intro y hy
      rcases lt_trichotomy (coordAcross (U.poly.vertex eU) (U.poly.tang eU) y) 0 with h | h | h
      · rcases hboth with ⟨_, hQ⟩ | ⟨hU, _⟩
        · exact Or.inr (Q.polyInt_subset_polyRegion (hQ ⟨hy, h⟩))
        · exact Or.inl (U.polyInt_subset_polyRegion (hU ⟨hy, h⟩))
      · exact Or.inl (U.carrier_subset_polyRegion
          (ClosedPolygon.edge_subset_carrier (hzero₁ y (hsub1 hy) h)))
      · rcases hboth with ⟨hU, _⟩ | ⟨_, hQ⟩
        · exact Or.inl (U.polyInt_subset_polyRegion (hU ⟨hy, h⟩))
        · exact Or.inr (Q.polyInt_subset_polyRegion (hQ ⟨hy, h⟩))
    · rcases hboth with ⟨hU, _⟩ | ⟨hU, _⟩
      · obtain ⟨y, hy⟩ := hHpos_ne; exact ⟨y, hy.1, hU hy⟩
      · obtain ⟨y, hy⟩ := hHneg_ne; exact ⟨y, hy.1, hU hy⟩
    · rcases hboth with ⟨_, hQ⟩ | ⟨_, hQ⟩
      · obtain ⟨y, hy⟩ := hHneg_ne; exact ⟨y, hy.1, hQ hy⟩
      · obtain ⟨y, hy⟩ := hHpos_ne; exact ⟨y, hy.1, hQ hy⟩
  have hopen_sub_S : openSegment ℝ a b ⊆ S := by
    intro x hx
    obtain ⟨r, hr, hball, _, _⟩ := hopen_local x hx
    exact mem_interior.2 ⟨ball x r, hball, isOpen_ball, Metric.mem_ball_self hr⟩
  -- `S` is connected: bridge `U.polyInt` and `Q.polyInt` via the midpoint of `segment ℝ a b`.
  have hS_conn : IsConnected S := by
    set mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hmid_open : mid ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image ℝ]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [mid]; norm_num
    obtain ⟨r, hr, hball, ⟨yU, hyUb, hyUi⟩, ⟨yQ, hyQb, hyQi⟩⟩ := hopen_local mid hmid_open
    have hB_conn : IsConnected (ball mid r) :=
      (convex_ball mid r).isConnected ⟨mid, Metric.mem_ball_self hr⟩
    have hU_B : IsConnected (U.polyInt ∪ ball mid r) :=
      ⟨U.nonempty_polyInt.mono Set.subset_union_left,
        U.isConnected_polyInt.isPreconnected.union' ⟨yU, hyUi, hyUb⟩ hB_conn.isPreconnected⟩
    have hT_conn : IsConnected ((U.polyInt ∪ ball mid r) ∪ Q.polyInt) :=
      ⟨hU_B.nonempty.mono Set.subset_union_left,
        hU_B.isPreconnected.union' ⟨yQ, Or.inr hyQb, hyQi⟩ Q.isConnected_polyInt.isPreconnected⟩
    have hT_sub_S : (U.polyInt ∪ ball mid r) ∪ Q.polyInt ⊆ S :=
      Set.union_subset
        (Set.union_subset (interior_maximal (U.polyInt_subset_polyRegion.trans Set.subset_union_left)
          U.isOpen_polyInt) (interior_maximal hball isOpen_ball))
        (interior_maximal (Q.polyInt_subset_polyRegion.trans Set.subset_union_right) Q.isOpen_polyInt)
    have hS_sub_cl : S ⊆ closure ((U.polyInt ∪ ball mid r) ∪ Q.polyInt) := by
      calc S ⊆ R := interior_subset
        _ = closure U.polyInt ∪ closure Q.polyInt := rfl
        _ = closure (U.polyInt ∪ Q.polyInt) := closure_union.symm
        _ ⊆ closure ((U.polyInt ∪ ball mid r) ∪ Q.polyInt) :=
            closure_mono (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
              Set.subset_union_right)
    exact hT_conn.subset_closure hT_sub_S hS_sub_cl
  have hS_bdd : IsBounded S :=
    (U.isBounded_polyRegion.union Q.isBounded_polyRegion).subset interior_subset
  -- `Disjoint S W.carrier`:
  have hS_disj_W : Disjoint S W.carrier := by
    have hnot_out : ∀ y ∈ (U.carrier ∪ Q.carrier) \ segment ℝ a b, y ∉ S := by
      intro y ⟨hy_car, hy_not_seg⟩ hyS
      rcases hy_car with hyU | hyQ
      · have hy_notQ : y ∉ Q.polyRegion := fun h =>
          hy_not_seg (hinter ▸ ⟨U.carrier_subset_polyRegion hyU, h⟩)
        have hy_intU : y ∈ interior U.polyRegion := by
          refine mem_interior.2 ⟨S ∩ Q.polyRegionᶜ, ?_,
            isOpen_interior.inter Q.isClosed_polyRegion.isOpen_compl, ⟨hyS, hy_notQ⟩⟩
          intro z ⟨hzS, hzNotQ⟩
          exact (interior_subset hzS).resolve_right hzNotQ
        rw [U.interior_polyRegion_eq] at hy_intU
        exact Set.disjoint_left.1 U.disjoint_polyInt_carrier hy_intU hyU
      · have hy_notU : y ∉ U.polyRegion := fun h =>
          hy_not_seg (hinter ▸ ⟨h, Q.carrier_subset_polyRegion hyQ⟩)
        have hy_intQ : y ∈ interior Q.polyRegion := by
          refine mem_interior.2 ⟨S ∩ U.polyRegionᶜ, ?_,
            isOpen_interior.inter U.isClosed_polyRegion.isOpen_compl, ⟨hyS, hy_notU⟩⟩
          intro z ⟨hzS, hzNotU⟩
          exact (interior_subset hzS).resolve_left hzNotU
        rw [Q.interior_polyRegion_eq] at hy_intQ
        exact Set.disjoint_left.1 Q.disjoint_polyInt_carrier hy_intQ hyQ
    rw [Set.disjoint_left]
    intro x hxS hxW
    rw [hW_car] at hxW
    by_cases hxseg : x ∈ segment ℝ a b
    · -- `x ∈ {a, b}`, and `x ∈ W.carrier`, so some edge of `W` contains `x`, hence `ball x r ∩ W.carrier`
      -- is infinite and contains a point `y ∉ {a, b}`, contradicting `hnot_out`.
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hxS
      have hxW' : x ∈ W.carrier := by rwa [hW_car]
      rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hxW'
      obtain ⟨eW, hxeW⟩ := hxW'
      have hne_end : W.poly.vertex eW ≠ W.poly.vertex (eW + 1) := W.poly.vertex_ne eW
      have hinf_near : (ball x r ∩ W.poly.edge eW).Infinite := by
        -- Pick an endpoint `p` of `eW` distinct from `x`.
        have hexp : ∃ p ∈ W.poly.edge eW, p ≠ x := by
          by_cases h : x = W.poly.vertex eW
          · exact ⟨W.poly.vertex (eW + 1), right_mem_segment ℝ _ _, h ▸ hne_end.symm⟩
          · exact ⟨W.poly.vertex eW, left_mem_segment ℝ _ _, Ne.symm h⟩
        obtain ⟨p, hpe, hpx⟩ := hexp
        have hseg_sub : segment ℝ x p ⊆ W.poly.edge eW :=
          (convex_segment _ _).segment_subset hxeW hpe
        let t0 := min (1 : ℝ) (r / (2 * ‖p - x‖))
        have hpx_pos : 0 < ‖p - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hpx)
        have ht0_pos : 0 < t0 := lt_min one_pos (by positivity)
        have ht0_le : t0 ≤ 1 := min_le_left _ _
        let q := x + t0 • (p - x)
        have hxq_ne : x ≠ q := by
          intro h
          have : t0 • (p - x) = 0 := by
            have := congrArg (· - x) h; simpa [q] using this.symm
          rcases smul_eq_zero.1 this with h0 | h0
          · linarith
          · exact hpx (sub_eq_zero.1 h0)
        refine (infinite_segment_of_ne hxq_ne).mono ?_
        intro z hz
        rw [segment_eq_image' ℝ] at hz
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        refine ⟨?_, hseg_sub ?_⟩
        · rw [mem_ball, dist_eq_norm, show x + s • (q - x) - x = (s * t0) • (p - x) by
            simp only [q, add_sub_cancel_left, smul_smul], norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hs0 ht0_pos.le)]
          have ht0_r : t0 ≤ r / (2 * ‖p - x‖) := min_le_right _ _
          have h1 : t0 * ‖p - x‖ ≤ r / 2 := by
            have := mul_le_mul_of_nonneg_right ht0_r hpx_pos.le
            rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hpx_pos.ne'] at this
          nlinarith
        · rw [segment_eq_image' ℝ]
          refine ⟨s * t0, ⟨mul_nonneg hs0 ht0_pos.le, by nlinarith⟩, ?_⟩
          simp only [q, add_sub_cancel_left, smul_smul]
      obtain ⟨y, ⟨hyb, hye⟩, hynot⟩ := (hinf_near.sdiff (Set.toFinite ({a, b} : Set Plane))).nonempty
      have hyW : y ∈ (U.carrier ∪ Q.carrier) \ openSegment ℝ a b :=
        hW_car ▸ ClosedPolygon.edge_subset_carrier hye
      have hy_not_seg : y ∉ segment ℝ a b := by
        intro hyseg
        rw [segment_eq_image ℝ] at hyseg
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hyseg
        have ht0' : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; exact hynot (Or.inl (by simp)))
        have ht1' : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; exact hynot (Or.inr (by simp)))
        exact hyW.2 (by rw [openSegment_eq_image ℝ]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩)
      exact hnot_out y ⟨hyW.1, hy_not_seg⟩ (hball hyb)
    · exact hnot_out x ⟨hxW.1, hxseg⟩ hxS
  -- `frontier S ⊆ W.carrier`:
  have hfront_S : frontier S ⊆ W.carrier := by
    intro x hx
    rw [isOpen_interior.frontier_eq] at hx
    have hxR : x ∈ R :=
      closure_minimal interior_subset (U.isClosed_polyRegion.union Q.isClosed_polyRegion) hx.1
    have hx_notU : x ∉ U.polyInt := fun h =>
      hx.2 (interior_maximal (U.polyInt_subset_polyRegion.trans Set.subset_union_left) U.isOpen_polyInt h)
    have hx_notQ : x ∉ Q.polyInt := fun h =>
      hx.2 (interior_maximal (Q.polyInt_subset_polyRegion.trans Set.subset_union_right) Q.isOpen_polyInt h)
    have hx_notOpen : x ∉ openSegment ℝ a b := fun h => hx.2 (hopen_sub_S h)
    rw [hW_car]
    refine ⟨?_, hx_notOpen⟩
    rcases hxR with hxU | hxQ
    · rw [U.polyRegion_eq_union] at hxU; exact Or.inl (hxU.resolve_left hx_notU)
    · rw [Q.polyRegion_eq_union] at hxQ; exact Or.inr (hxQ.resolve_left hx_notQ)
  -- `closure S = R`:
  have hcl_S : closure S = R := by
    apply Set.Subset.antisymm
    · exact closure_minimal interior_subset (U.isClosed_polyRegion.union Q.isClosed_polyRegion)
    · calc R = closure U.polyInt ∪ closure Q.polyInt := rfl
        _ = closure (U.polyInt ∪ Q.polyInt) := closure_union.symm
        _ ⊆ closure S := closure_mono (Set.union_subset
            (interior_maximal (U.polyInt_subset_polyRegion.trans Set.subset_union_left) U.isOpen_polyInt)
            (interior_maximal (Q.polyInt_subset_polyRegion.trans Set.subset_union_right) Q.isOpen_polyInt))
  have ⟨hWi, hWr⟩ := polyInt_eq_of_open_connected_bounded W isOpen_interior hS_conn hS_bdd
    hS_disj_W hfront_S
  exact ⟨W, hWr.trans hcl_S, hWi⟩

/-! ## Part 3: Convex `SimplePolygon` to `ConvexPolygon` Bridge -/

/-- `p2c` as an `ℝ`-linear map `Plane →ₗ[ℝ] ℂ`. -/
noncomputable def p2cLinearMap : Plane →ₗ[ℝ] ℂ where
  toFun := p2c
  map_add' := p2c_add
  map_smul' := p2c_smul

/-- Every `SimplePolygon`'s closed region is contained in the convex hull of its vertices. -/
theorem polyRegion_subset_convexHull_vertices (P : SimplePolygon) :
    P.polyRegion ⊆ convexHull ℝ P.vertices := by
  set K : Set Plane := convexHull ℝ P.vertices
  have hK_conv : Convex ℝ K := convex_convexHull ℝ P.vertices
  have hK_compact : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) P.finite_vertices
  have hK_ne : K.Nonempty :=
    ⟨P.poly.vertex 0, subset_convexHull ℝ P.vertices ⟨0, rfl⟩⟩
  have hcar_sub : P.carrier ⊆ K := by
    intro x hx
    rw [SimplePolygon.carrier, ClosedPolygon.carrier, Set.mem_iUnion] at hx
    obtain ⟨e, he⟩ := hx
    exact hK_conv.segment_subset
      (subset_convexHull ℝ P.vertices ⟨e, rfl⟩)
      (subset_convexHull ℝ P.vertices ⟨e + 1, rfl⟩) he
  have hint_sub : P.polyInt ⊆ K := by
    intro x hx
    by_contra hxK
    -- Pick closest point `y₀ ∈ K` to `x`.
    obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_compact.exists_isMinOn hK_ne
      (continuous_const.dist continuous_id).continuousOn
    set w := x - y₀
    have hw_ne : w ≠ 0 := sub_ne_zero.2 fun h => hxK (h.symm ▸ hy₀K)
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    -- For all `y ∈ K`, `inner ℝ (y - y₀) w ≤ 0`.
    have hsep : ∀ y ∈ K, inner ℝ (y - y₀) w ≤ 0 := by
      intro y hyK
      by_contra hgt
      push Not at hgt
      set d := y - y₀
      set s := min (1 : ℝ) (inner ℝ d w / (‖d‖ ^ 2 + 1))
      have hs_pos : 0 < s := lt_min one_pos (div_pos hgt (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs_le : s ≤ inner ℝ d w / (‖d‖ ^ 2 + 1) := min_le_right _ _
      set ys := (1 - s) • y₀ + s • y
      have hysK : ys ∈ K := hK_conv hy₀K hyK (by linarith) hs_pos.le (by ring)
      have hmin_sq : ‖w‖ ^ 2 ≤ ‖x - ys‖ ^ 2 := by
        have h1 : dist x y₀ ≤ dist x ys := hy₀min hysK
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsub : x - ys = w - s • d := by
        simp only [ys, w, d]; module
      have hnorm_rhs : ‖w - s • d‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w (s • d) + ‖s • d‖ ^ 2 :=
        norm_sub_sq_real w (s • d)
      rw [hsub, hnorm_rhs, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
        inner_smul_right, real_inner_comm] at hmin_sq
      have hle1 : s * (‖d‖ ^ 2 + 1) ≤ inner ℝ d w :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < ‖d‖ ^ 2 + 1)).1 hs_le
      have hle2 : s * ‖d‖ ^ 2 < inner ℝ d w := by nlinarith
      nlinarith
    -- The ray `t ↦ x + t • w` (`t ≥ 0`) misses `K`, hence misses `P.carrier`, and is unbounded.
    let ray : Set Plane := (fun t : ℝ => x + t • w) '' Ici 0
    have hray_compl : ray ⊆ P.carrierᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      have hKmem : x + t • w ∈ K := hcar_sub hmem
      have hle := hsep (x + t • w) hKmem
      have hdiff : x + t • w - y₀ = (1 + t) • w := by simp only [w]; module
      rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
      have h1t : 0 < 1 + t := by linarith [Set.mem_Ici.1 ht]
      nlinarith
    have hray_conn : IsPreconnected ray :=
      (convex_Ici (0 : ℝ)).isPreconnected.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hx_ray : x ∈ ray := ⟨0, Set.self_mem_Ici, by simp⟩
    have hray_sub : ray ⊆ P.polyInt := by
      have hsub := hray_conn.subset_connectedComponentIn hx_ray hray_compl
      rw [SimplePolygon.carrier, P.poly.isSeparating_carrier.connectedComponentIn_eq_inside hx] at hsub
      exact hsub
    -- Contradicts boundedness of `P.polyInt`.
    obtain ⟨C, hC⟩ := P.isBounded_polyInt.subset_ball 0
    set t := (max C 0 + ‖x‖ + 1) / ‖w‖
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    have ht_nn : 0 ≤ t := div_nonneg (by linarith [le_max_right C 0, norm_nonneg x]) hw_norm_pos.le
    have hmem_int : x + t • w ∈ P.polyInt := hray_sub ⟨t, ht_nn, rfl⟩
    have hlt := mem_ball_zero_iff.1 (hC hmem_int)
    have htw : ‖t • w‖ = max C 0 + ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn,
        div_mul_cancel₀ _ hw_norm_pos.ne']
    have htri : ‖t • w‖ ≤ ‖x + t • w‖ + ‖x‖ := by
      have := norm_sub_le (x + t • w) x
      simpa using this
    linarith [le_max_left C 0]
  rw [P.polyRegion_eq_union]
  exact Set.union_subset hint_sub hcar_sub

/-- Coordinate identity: `inner u v ^ 2 + det u v ^ 2 = ‖u‖^2 * ‖v‖^2`. -/
private lemma inner_sq_add_det_sq (u v : Plane) :
    inner ℝ u v ^ 2 + det u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]; ring
  rw [hu, hv, hi, det]; ring

/-- Cauchy-Schwarz for `det`: `|det u v| ≤ ‖u‖ * ‖v‖`. -/
private lemma abs_det_le_norm_mul (u v : Plane) : |det u v| ≤ ‖u‖ * ‖v‖ := by
  have h := inner_sq_add_det_sq u v
  have hsq : det u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg (inner ℝ u v)]
  rw [← sq_abs] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Local-to-global vertex sector cone for a convex `SimplePolygon` at vertex `i`. -/
private theorem convex_simplePolygon_vertex_cone (P : SimplePolygon)
    (hconv : Convex ℝ P.polyRegion) (i : ZMod (P.m + 3)) :
    ∃ (uStart uEnd : Plane) (α r : ℝ),
      ‖uStart‖ = 1 ∧ ‖uEnd‖ = 1 ∧ 0 < α ∧ α < Real.pi ∧ 0 < r ∧
      (∀ z : Plane, p2c z ∈ sectorCone (p2c (P.poly.vertex i)) (p2c uStart) α ↔
        0 ≤ det uStart (z - P.poly.vertex i) ∧ 0 ≤ det (z - P.poly.vertex i) uEnd) ∧
      (p2c '' P.polyRegion ⊆ sectorCone (p2c (P.poly.vertex i)) (p2c uStart) α) ∧
      (p2c '' P.polyRegion ∩ Metric.ball (p2c (P.poly.vertex i)) r =
        sectorCone (p2c (P.poly.vertex i)) (p2c uStart) α ∩
          Metric.ball (p2c (P.poly.vertex i)) r) := by
  set v := P.poly.vertex i
  set vNext := P.poly.vertex (i + 1)
  set vPrev := P.poly.vertex (i - 1)
  set uNext := P.poly.tang i
  set uPrev := P.poly.rayIn i
  have huNext : ‖uNext‖ = 1 := ClosedPolygon.isDirection_tang
  have hprev_ne : vPrev - v ≠ 0 := by
    intro h
    have h1 : P.poly.vertex (i - 1) = P.poly.vertex i := sub_eq_zero.1 h
    have h2 : i - 1 = i := P.poly.vertex_inj h1
    exact ClosedPolygon.succ_ne_self (m := P.m) (i - 1) (by linear_combination -h2)
  have huPrev : ‖uPrev‖ = 1 := isDirection_dir hprev_ne
  have hLNext_pos : 0 < ‖vNext - v‖ := P.poly.len_pos
  have hLPrev_pos : 0 < ‖vPrev - v‖ := norm_pos_iff.2 hprev_ne
  have hvNext_eq : vNext - v = ‖vNext - v‖ • uNext := P.poly.len_smul_tang.symm
  have hvPrev_eq : vPrev - v = ‖vPrev - v‖ • uPrev := by
    change vPrev - v = ‖vPrev - v‖ • (‖vPrev - v‖⁻¹ • (vPrev - v))
    rw [smul_smul, mul_inv_cancel₀ hLPrev_pos.ne', one_smul]
  have hdet_ne : det uNext uPrev ≠ 0 := by
    intro h0
    apply P.poly.corner i
    change det (vPrev - v) (vNext - v) = 0
    rw [hvPrev_eq, hvNext_eq, det_smul_left, det_smul_right, det_antisymm, h0]
    ring
  -- Helper: any edge `e` incident to `v` with unit outgoing direction `u` keeps `P.polyRegion`
  -- on the same side of `e` as `wOther` (`0 ≤ det u (wOther - v) * det u (z - v)`).
  have hhalf_plane : ∀ (e : ZMod (P.m + 3)) (u wOther : Plane),
      P.poly.edge e = segment ℝ v (v + P.poly.len e • u) →
      (u = P.poly.tang e ∨ u = -P.poly.tang e) →
      wOther ∈ P.polyRegion →
      ∀ z ∈ P.polyRegion, 0 ≤ det u (wOther - v) * det u (z - v) := by
    intro e u wOther hedge hu_eq hwOther z hz
    by_contra hneg
    push Not at hneg
    set c := P.poly.len e / 2
    have hc0 : 0 < c := half_pos P.poly.len_pos
    have hc1 : c < P.poly.len e := half_lt_self P.poly.len_pos
    obtain ⟨r, hr, _, _, hside⟩ := ClosedPolygon.local_half_balls P.poly e hc0 hc1
    set m := P.poly.pt e c
    have hm_reg : m ∈ P.polyRegion :=
      P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (ClosedPolygon.pt_mem_edge ⟨hc0.le, hc1.le⟩))
    have hm_on_line : det u (m - v) = 0 := by
      have hm_seg : m ∈ segment ℝ v (v + P.poly.len e • u) := hedge ▸ ClosedPolygon.pt_mem_edge ⟨hc0.le, hc1.le⟩
      rw [segment_eq_image' ℝ] at hm_seg
      obtain ⟨t, _, hmeq⟩ := hm_seg
      rw [← hmeq, add_sub_cancel_left, add_sub_cancel_left, smul_smul, det_smul_right, det_self, mul_zero]
    have hve_on_line : det u (P.poly.vertex e - v) = 0 := by
      have hve_seg : P.poly.vertex e ∈ segment ℝ v (v + P.poly.len e • u) := hedge ▸ left_mem_segment ℝ _ _
      rw [segment_eq_image' ℝ] at hve_seg
      obtain ⟨t, _, hveq⟩ := hve_seg
      rw [← hveq, add_sub_cancel_left, add_sub_cancel_left, smul_smul, det_smul_right, det_self, mul_zero]
    have hcoord_rel : ∀ y : Plane,
        (u = P.poly.tang e → coordAcross (P.poly.vertex e) (P.poly.tang e) y = det u (y - v)) ∧
        (u = -P.poly.tang e → coordAcross (P.poly.vertex e) (P.poly.tang e) y = -det u (y - v)) := by
      intro y
      simp only [det, PiLp.sub_apply] at hve_on_line
      constructor
      · intro hu
        simp only [coordAcross, ← hu, det, PiLp.sub_apply]; linarith
      · intro hu
        have htang : P.poly.tang e = -u := by rw [hu, neg_neg]
        simp only [coordAcross, htang, det, PiLp.neg_apply, PiLp.sub_apply]; linarith
    let t₁ := min (1 : ℝ) (r / (2 * (dist wOther m + 1)))
    have ht₁_pos : 0 < t₁ := lt_min one_pos (div_pos hr (by positivity))
    have ht₁_le : t₁ ≤ 1 := min_le_left _ _
    let q₁ := (1 - t₁) • m + t₁ • wOther
    have hq₁_reg : q₁ ∈ P.polyRegion := hconv hm_reg hwOther (by linarith) ht₁_pos.le (by ring)
    have hq₁_ball : q₁ ∈ ball m r := by
      rw [mem_ball, dist_eq_norm, show q₁ - m = t₁ • (wOther - m) by simp only [q₁]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos, ← dist_eq_norm]
      have h1 : t₁ ≤ r / (2 * (dist wOther m + 1)) := min_le_right _ _
      have h2 : t₁ * (dist wOther m + 1) ≤ r / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (dist wOther m + 1))).1 h1
        linarith
      nlinarith [dist_nonneg (x := wOther) (y := m)]
    have hq₁_det : det u (q₁ - v) = t₁ * det u (wOther - v) := by
      rw [show q₁ - v = (1 - t₁) • (m - v) + t₁ • (wOther - v) by simp only [q₁]; module,
        det_add_right, det_smul_right, det_smul_right, hm_on_line, mul_zero, zero_add]
    let t₂ := min (1 : ℝ) (r / (2 * (dist z m + 1)))
    have ht₂_pos : 0 < t₂ := lt_min one_pos (div_pos hr (by positivity))
    have ht₂_le : t₂ ≤ 1 := min_le_left _ _
    let q₂ := (1 - t₂) • m + t₂ • z
    have hq₂_reg : q₂ ∈ P.polyRegion := hconv hm_reg hz (by linarith) ht₂_pos.le (by ring)
    have hq₂_ball : q₂ ∈ ball m r := by
      rw [mem_ball, dist_eq_norm, show q₂ - m = t₂ • (z - m) by simp only [q₂]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos, ← dist_eq_norm]
      have h1 : t₂ ≤ r / (2 * (dist z m + 1)) := min_le_right _ _
      have h2 : t₂ * (dist z m + 1) ≤ r / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (dist z m + 1))).1 h1
        linarith
      nlinarith [dist_nonneg (x := z) (y := m)]
    have hq₂_det : det u (q₂ - v) = t₂ * det u (z - v) := by
      rw [show q₂ - v = (1 - t₂) • (m - v) + t₂ • (z - v) by simp only [q₂]; module,
        det_add_right, det_smul_right, det_smul_right, hm_on_line, mul_zero, zero_add]
    have hnot_out : ∀ q ∈ P.polyRegion, q ∉ Schoenflies.outside P.poly.carrier := by
      intro q hq hqout
      rw [P.polyRegion_eq_union] at hq
      rcases hq with hqin | hqcar
      · exact Set.disjoint_left.1 Schoenflies.disjoint_inside_outside hqin hqout
      · exact hqout.1 hqcar
    have hopp : (0 < det u (q₁ - v) ∧ det u (q₂ - v) < 0) ∨
        (det u (q₁ - v) < 0 ∧ 0 < det u (q₂ - v)) := by
      rw [hq₁_det, hq₂_det]
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨mul_pos ht₁_pos h1, mul_neg_of_pos_of_neg ht₂_pos h2⟩
      · exact Or.inr ⟨mul_neg_of_pos_of_neg ht₁_pos h1, mul_pos ht₂_pos h2⟩
    rcases hopp with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩ <;> rcases hu_eq with hu | hu <;>
      rcases hside with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact hnot_out q₂ hq₂_reg (hout ⟨hq₂_ball, by simp only [mem_setOf_eq, (hcoord_rel q₂).1 hu]; exact hn2⟩)
    · exact hnot_out q₁ hq₁_reg (hout ⟨hq₁_ball, by simp only [mem_setOf_eq, (hcoord_rel q₁).1 hu]; exact hp1⟩)
    · exact hnot_out q₁ hq₁_reg (hout ⟨hq₁_ball, by simp only [mem_setOf_eq, (hcoord_rel q₁).2 hu]; linarith⟩)
    · exact hnot_out q₂ hq₂_reg (hout ⟨hq₂_ball, by simp only [mem_setOf_eq, (hcoord_rel q₂).2 hu]; linarith⟩)
    · exact hnot_out q₁ hq₁_reg (hout ⟨hq₁_ball, by simp only [mem_setOf_eq, (hcoord_rel q₁).1 hu]; exact hn1⟩)
    · exact hnot_out q₂ hq₂_reg (hout ⟨hq₂_ball, by simp only [mem_setOf_eq, (hcoord_rel q₂).1 hu]; exact hp2⟩)
    · exact hnot_out q₂ hq₂_reg (hout ⟨hq₂_ball, by simp only [mem_setOf_eq, (hcoord_rel q₂).2 hu]; linarith⟩)
    · exact hnot_out q₁ hq₁_reg (hout ⟨hq₁_ball, by simp only [mem_setOf_eq, (hcoord_rel q₁).2 hu]; linarith⟩)
  -- Helper proving the conclusion once `(uStart, uEnd, LStart, LEnd)` are oriented with `0 < det uStart uEnd`.
  have hbuild : ∀ (uStart uEnd : Plane) (LStart LEnd : ℝ),
      ‖uStart‖ = 1 → ‖uEnd‖ = 1 → 0 < LStart → 0 < LEnd → 0 < det uStart uEnd →
      v + LStart • uStart ∈ P.polyRegion → v + LEnd • uEnd ∈ P.polyRegion →
      (∀ z ∈ P.polyRegion, 0 ≤ det uStart (z - v) ∧ 0 ≤ det (z - v) uEnd) →
      ∃ (α r : ℝ),
        0 < α ∧ α < Real.pi ∧ 0 < r ∧
        (∀ z : Plane, p2c z ∈ sectorCone (p2c v) (p2c uStart) α ↔
          0 ≤ det uStart (z - v) ∧ 0 ≤ det (z - v) uEnd) ∧
        (p2c '' P.polyRegion ⊆ sectorCone (p2c v) (p2c uStart) α) ∧
        (p2c '' P.polyRegion ∩ Metric.ball (p2c v) r =
          sectorCone (p2c v) (p2c uStart) α ∩ Metric.ball (p2c v) r) := by
    intro uStart uEnd LStart LEnd huS huE hLS hLE hdet_pos hvS hvE hglobal
    set c := inner ℝ uStart uEnd
    set s := det uStart uEnd
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have h := inner_sq_add_det_sq uStart uEnd
      rw [huS, huE, one_pow, mul_one] at h
      exact h
    have hc_lt : -1 < c ∧ c < 1 := by
      have h1 : c ^ 2 < 1 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    set α := Real.arccos c
    have hα_pos : 0 < α := Real.arccos_pos.2 hc_lt.2
    have hα_lt : α < Real.pi := Real.arccos_lt_pi.2 hc_lt.1
    have hcos : Real.cos α = c := Real.cos_arccos hc_lt.1.le hc_lt.2.le
    have hsin : Real.sin α = s := by
      rw [Real.sin_arccos]
      have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hdet_pos.le]
    have huS_sq : uStart 0 ^ 2 + uStart 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) huS
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hcone_iff : ∀ z : Plane, p2c z ∈ sectorCone (p2c v) (p2c uStart) α ↔
        0 ≤ det uStart (z - v) ∧ 0 ≤ det (z - v) uEnd := by
      intro z
      have him : ((p2c z - p2c v) * star (p2c uStart)).im = det uStart (z - v) := by
        simp [p2c, det, Complex.mul_im]; ring
      have hre : ((p2c z - p2c v) * star (p2c uStart)).re = inner ℝ (z - v) uStart := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [p2c, Fin.sum_univ_two, dotProduct, Complex.mul_re]; ring
      have hside_eq : inner ℝ (z - v) uStart * s - det uStart (z - v) * c = det (z - v) uEnd := by
        have hi1 : inner ℝ (z - v) uStart = (z - v) 0 * uStart 0 + (z - v) 1 * uStart 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [Fin.sum_univ_two, dotProduct]; ring
        have hi2 : c = uStart 0 * uEnd 0 + uStart 1 * uEnd 1 := by
          simp only [c]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [Fin.sum_univ_two, dotProduct]; ring
        rw [hi1, hi2]
        simp only [s, det]
        linear_combination ((z - v) 0 * uEnd 1 - (z - v) 1 * uEnd 0) * huS_sq
      simp only [sectorCone, Set.mem_setOf_eq, him, hre, hcos, hsin, hside_eq]
    -- Local radius `r = s * min LStart LEnd / 2`.
    set r := s * min LStart LEnd / 2
    have hr_pos : 0 < r := by positivity
    refine ⟨α, r, hα_pos, hα_lt, hr_pos, hcone_iff, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hcone_iff z).2 (hglobal z hz)
    · apply Set.Subset.antisymm
      · intro w ⟨hw1, hw2⟩
        obtain ⟨z, hz, rfl⟩ := hw1
        exact ⟨(hcone_iff z).2 (hglobal z hz), hw2⟩
      · intro w ⟨hw1, hw2⟩
        set z := c2p w
        have hwz : p2c z = w := p2c_c2p w
        rw [← hwz] at hw1 hw2 ⊢
        refine ⟨⟨z, ?_, rfl⟩, hw2⟩
        obtain ⟨hd1, hd2⟩ := (hcone_iff z).1 hw1
        -- Decompose `z - v = (t₁ / LStart) • (LStart • uStart) + (t₂ / LEnd) • (LEnd • uEnd)`.
        set t₁ := det (z - v) uEnd / s
        set t₂ := det uStart (z - v) / s
        have ht₁_nn : 0 ≤ t₁ := div_nonneg hd2 hdet_pos.le
        have ht₂_nn : 0 ≤ t₂ := div_nonneg hd1 hdet_pos.le
        have hdecomp : z - v = t₁ • uStart + t₂ • uEnd := by
          ext k
          have hs_ne' : uStart 0 * uEnd 1 - uStart 1 * uEnd 0 ≠ 0 := hdet_pos.ne'
          fin_cases k
          · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              t₁, t₂, s, det, div_mul_eq_mul_div, ← add_div]
            rw [eq_div_iff hs_ne']; ring
          · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              t₁, t₂, s, det, div_mul_eq_mul_div, ← add_div]
            rw [eq_div_iff hs_ne']; ring
        have hzv_norm : ‖z - v‖ < r := by
          rw [Metric.mem_ball, dist_eq_norm, ← p2c_sub, norm_p2c] at hw2
          exact hw2
        have ht₁_lt : t₁ < r / s := by
          have h1 : det (z - v) uEnd ≤ ‖z - v‖ * ‖uEnd‖ :=
            le_trans (le_abs_self _) (abs_det_le_norm_mul (z - v) uEnd)
          rw [huE, mul_one] at h1
          exact (div_lt_div_iff_of_pos_right hdet_pos).2 (lt_of_le_of_lt h1 hzv_norm)
        have ht₂_lt : t₂ < r / s := by
          have h1 : det uStart (z - v) ≤ ‖uStart‖ * ‖z - v‖ :=
            le_trans (le_abs_self _) (abs_det_le_norm_mul uStart (z - v))
          rw [huS, one_mul] at h1
          exact (div_lt_div_iff_of_pos_right hdet_pos).2 (lt_of_le_of_lt h1 hzv_norm)
        have hrs : r / s = min LStart LEnd / 2 := by
          simp only [r]; field_simp [hdet_pos.ne']
        have ha1_le : t₁ / LStart ≤ 1 / 2 := by
          rw [div_le_iff₀ hLS]
          have hmin : min LStart LEnd ≤ LStart := min_le_left _ _
          linarith
        have ha2_le : t₂ / LEnd ≤ 1 / 2 := by
          rw [div_le_iff₀ hLE]
          have hmin : min LStart LEnd ≤ LEnd := min_le_right _ _
          linarith
        -- Write `z` as a convex combination of `v`, `v + LStart • uStart`, `v + LEnd • uEnd` ∈ `P.polyRegion`.
        set a₁ := t₁ / LStart
        set a₂ := t₂ / LEnd
        set a₀ := 1 - a₁ - a₂
        have ha₀_nn : 0 ≤ a₀ := by linarith
        have ha₁_nn : 0 ≤ a₁ := div_nonneg ht₁_nn hLS.le
        have ha₂_nn : 0 ≤ a₂ := div_nonneg ht₂_nn hLE.le
        have hv_reg : v ∈ P.polyRegion :=
          P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _))
        have hcomb : z = a₀ • v + a₁ • (v + LStart • uStart) + a₂ • (v + LEnd • uEnd) := by
          have h1 : z = v + t₁ • uStart + t₂ • uEnd := by
            have := congrArg (· + v) hdecomp
            rw [sub_add_cancel] at this
            rw [this]; abel
          rw [h1]
          have ha1L : a₁ * LStart = t₁ := div_mul_cancel₀ t₁ hLS.ne'
          have ha2L : a₂ * LEnd = t₂ := div_mul_cancel₀ t₂ hLE.ne'
          calc v + t₁ • uStart + t₂ • uEnd
              = (a₀ + a₁ + a₂) • v + (a₁ * LStart) • uStart + (a₂ * LEnd) • uEnd := by
                  rw [ha1L, ha2L, show a₀ + a₁ + a₂ = 1 by ring, one_smul]
            _ = a₀ • v + a₁ • (v + LStart • uStart) + a₂ • (v + LEnd • uEnd) := by module
        rw [hcomb]
        by_cases hsum : a₁ + a₂ = 0
        · have ha10 : a₁ = 0 := by linarith
          have ha20 : a₂ = 0 := by linarith
          simp [a₀, ha10, ha20, hv_reg]
        · have hpos12 : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
          let p12 := (a₁ / (a₁ + a₂)) • (v + LStart • uStart) +
                     (a₂ / (a₁ + a₂)) • (v + LEnd • uEnd)
          have hp12_reg : p12 ∈ P.polyRegion :=
            hconv hvS hvE (div_nonneg ha₁_nn hpos12.le) (div_nonneg ha₂_nn hpos12.le)
              (by field_simp [hpos12.ne'])
          have heq : a₀ • v + a₁ • (v + LStart • uStart) + a₂ • (v + LEnd • uEnd) =
              a₀ • v + (a₁ + a₂) • p12 := by
            simp only [p12, smul_add, smul_smul]
            have h1 : (a₁ + a₂) * (a₁ / (a₁ + a₂)) = a₁ := mul_div_cancel₀ a₁ hpos12.ne'
            have h2 : (a₁ + a₂) * (a₂ / (a₁ + a₂)) = a₂ := mul_div_cancel₀ a₂ hpos12.ne'
            have h3 : (a₁ + a₂) * (a₁ / (a₁ + a₂) * LStart) = a₁ * LStart := by
              rw [← mul_assoc, h1]
            have h4 : (a₁ + a₂) * (a₂ / (a₁ + a₂) * LEnd) = a₂ * LEnd := by
              rw [← mul_assoc, h2]
            rw [h1, h2, h3, h4]
            abel
          rw [heq]
          exact hconv hv_reg hp12_reg ha₀_nn hpos12.le (by ring)
  -- Now apply `hbuild` according to the sign of `det uNext uPrev`!
  have hvNext_reg : vNext ∈ P.polyRegion :=
    P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (right_mem_segment ℝ v vNext))
  have hvPrev_reg : vPrev ∈ P.polyRegion :=
    P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ vPrev (P.poly.vertex (i - 1 + 1))))
  have hedge_next : P.poly.edge i = segment ℝ v (v + P.poly.len i • uNext) := by
    rw [ClosedPolygon.edge, P.poly.len_smul_tang, add_sub_cancel]
  have hlen_prev : P.poly.len (i - 1) = ‖vPrev - v‖ := by
    simp only [ClosedPolygon.len, sub_add_cancel, v, vPrev, norm_sub_rev]
  have huPrev_neg_tang : uPrev = -P.poly.tang (i - 1) := by
    simp only [uPrev, ClosedPolygon.rayIn, ClosedPolygon.tang, sub_add_cancel, dir]
    rw [show v - vPrev = -(vPrev - v) by abel, norm_neg, smul_neg, neg_neg]
  have hedge_prev : P.poly.edge (i - 1) = segment ℝ v (v + P.poly.len (i - 1) • uPrev) := by
    rw [ClosedPolygon.edge, sub_add_cancel, segment_symm, hlen_prev, ← hvPrev_eq, add_sub_cancel]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · -- `det uPrev uNext > 0`: `uStart = uPrev`, `uEnd = uNext`.
    have hpos' : 0 < det uPrev uNext := by rw [det_antisymm]; linarith
    have hglobal : ∀ z ∈ P.polyRegion, 0 ≤ det uPrev (z - v) ∧ 0 ≤ det (z - v) uNext := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have h1 := hhalf_plane (i - 1) uPrev vNext hedge_prev (Or.inr huPrev_neg_tang) hvNext_reg z hz
        have h2 : 0 < det uPrev (vNext - v) := by rw [hvNext_eq, det_smul_right]; exact mul_pos hLNext_pos hpos'
        exact nonneg_of_mul_nonneg_right h1 h2
      · have h1 := hhalf_plane i uNext vPrev hedge_next (Or.inl rfl) hvPrev_reg z hz
        have h2 : det uNext (vPrev - v) < 0 := by rw [hvPrev_eq, det_smul_right]; exact mul_neg_of_pos_of_neg hLPrev_pos hneg
        have h3 : det uNext (z - v) ≤ 0 := nonpos_of_mul_nonneg_right h1 h2
        rw [det_antisymm]; linarith
    have hvPrev_eq' : v + ‖vPrev - v‖ • uPrev = vPrev := by rw [← hvPrev_eq, add_sub_cancel]
    have hvNext_eq' : v + ‖vNext - v‖ • uNext = vNext := by rw [← hvNext_eq, add_sub_cancel]
    obtain ⟨α, r, hα0, hαpi, hr, hiff, hsub, hloc⟩ :=
      hbuild uPrev uNext ‖vPrev - v‖ ‖vNext - v‖ huPrev huNext hLPrev_pos hLNext_pos hpos'
        (by rwa [hvPrev_eq']) (by rwa [hvNext_eq']) hglobal
    exact ⟨uPrev, uNext, α, r, huPrev, huNext, hα0, hαpi, hr, hiff, hsub, hloc⟩
  · -- `det uNext uPrev > 0`: `uStart = uNext`, `uEnd = uPrev`.
    have hglobal : ∀ z ∈ P.polyRegion, 0 ≤ det uNext (z - v) ∧ 0 ≤ det (z - v) uPrev := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have h1 := hhalf_plane i uNext vPrev hedge_next (Or.inl rfl) hvPrev_reg z hz
        have h2 : 0 < det uNext (vPrev - v) := by rw [hvPrev_eq, det_smul_right]; exact mul_pos hLPrev_pos hpos
        exact nonneg_of_mul_nonneg_right h1 h2
      · have h1 := hhalf_plane (i - 1) uPrev vNext hedge_prev (Or.inr huPrev_neg_tang) hvNext_reg z hz
        have hneg' : det uPrev uNext < 0 := by rw [det_antisymm]; linarith
        have h2 : det uPrev (vNext - v) < 0 := by rw [hvNext_eq, det_smul_right]; exact mul_neg_of_pos_of_neg hLNext_pos hneg'
        have h3 : det uPrev (z - v) ≤ 0 := nonpos_of_mul_nonneg_right h1 h2
        rw [det_antisymm]; linarith
    have hvPrev_eq' : v + ‖vPrev - v‖ • uPrev = vPrev := by rw [← hvPrev_eq, add_sub_cancel]
    have hvNext_eq' : v + ‖vNext - v‖ • uNext = vNext := by rw [← hvNext_eq, add_sub_cancel]
    obtain ⟨α, r, hα0, hαpi, hr, hiff, hsub, hloc⟩ :=
      hbuild uNext uPrev ‖vNext - v‖ ‖vPrev - v‖ huNext huPrev hLNext_pos hLPrev_pos hpos
        (by rwa [hvNext_eq']) (by rwa [hvPrev_eq']) hglobal
    exact ⟨uNext, uPrev, α, r, huNext, huPrev, hα0, hαpi, hr, hiff, hsub, hloc⟩

/-- Convert a convex `SimplePolygon` into a `ConvexPolygon` (from `ConnLean.Consequences`),
preserving the point set via `p2c`. -/
noncomputable def SimplePolygon.toConvexPolygon (P : SimplePolygon)
    (hconv : Convex ℝ P.polyRegion) : ConvexPolygon := by
  classical
  -- Choose the cone data `(u_i, α_i, r_i)` for each vertex `i : ZMod (P.m + 3)`.
  let coneData := fun i : ZMod (P.m + 3) =>
    Classical.choose (convex_simplePolygon_vertex_cone P hconv i)
  have hcone_spec : ∀ i : ZMod (P.m + 3),
      ∃ (uStart : Plane) (α r : ℝ),
        ‖uStart‖ = 1 ∧ 0 < α ∧ α < Real.pi ∧ 0 < r ∧
        (p2c '' P.polyRegion ⊆ sectorCone (p2c (P.poly.vertex i)) (p2c uStart) α) ∧
        (p2c '' P.polyRegion ∩ Metric.ball (p2c (P.poly.vertex i)) r =
          sectorCone (p2c (P.poly.vertex i)) (p2c uStart) α ∩
            Metric.ball (p2c (P.poly.vertex i)) r) := by
    intro i
    obtain ⟨uStart, _, α, r, huS, _, hα0, hαpi, hr, _, hsub, hloc⟩ :=
      convex_simplePolygon_vertex_cone P hconv i
    exact ⟨uStart, α, r, huS, hα0, hαpi, hr, hsub, hloc⟩
  let uAt : ZMod (P.m + 3) → Plane := fun i => (hcone_spec i).choose
  let αAt : ZMod (P.m + 3) → ℝ := fun i => (hcone_spec i).choose_spec.choose
  let rAt : ZMod (P.m + 3) → ℝ := fun i => (hcone_spec i).choose_spec.choose_spec.choose
  have hspec : ∀ i : ZMod (P.m + 3),
      ‖uAt i‖ = 1 ∧ 0 < αAt i ∧ αAt i < Real.pi ∧ 0 < rAt i ∧
      (p2c '' P.polyRegion ⊆ sectorCone (p2c (P.poly.vertex i)) (p2c (uAt i)) (αAt i)) ∧
      (p2c '' P.polyRegion ∩ Metric.ball (p2c (P.poly.vertex i)) (rAt i) =
        sectorCone (p2c (P.poly.vertex i)) (p2c (uAt i)) (αAt i) ∩
          Metric.ball (p2c (P.poly.vertex i)) (rAt i)) :=
    fun i => (hcone_spec i).choose_spec.choose_spec.choose_spec
  let V : Finset ℂ := Finset.univ.image (fun i : ZMod (P.m + 3) => p2c (P.poly.vertex i))
  have hV_eq : (V : Set ℂ) = p2c '' P.vertices := by
    ext z
    simp only [V, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_image, SimplePolygon.vertices]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨P.poly.vertex i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  -- Pick the vertex `iMin` minimizing `αAt`.
  have hne_univ : (Finset.univ : Finset (ZMod (P.m + 3))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let minAng : ℝ := Finset.univ.inf' hne_univ αAt
  have hmin_le : ∀ i : ZMod (P.m + 3), minAng ≤ αAt i :=
    fun i => Finset.inf'_le αAt (Finset.mem_univ i)
  have hex_min : ∃ i₀ : ZMod (P.m + 3), αAt i₀ = minAng := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ αAt hne_univ
    refine ⟨i₀, le_antisymm ?_ (hmin_le i₀)⟩
    exact Finset.le_inf' hne_univ αAt fun j hj => hi₀ j hj
  have hmin_pos : 0 < minAng := by
    obtain ⟨i₀, hi₀⟩ := hex_min; rw [← hi₀]; exact (hspec i₀).2.1
  have hmin_lt_pi : minAng < Real.pi := by
    obtain ⟨i₀, hi₀⟩ := hex_min; rw [← hi₀]; exact (hspec i₀).2.2.1
  -- Interior of `p2c '' P.polyRegion` is `p2c '' P.polyInt`.
  have hint_eq : interior (p2c '' P.polyRegion) = p2c '' P.polyInt := by
    rw [← P.interior_polyRegion_eq]
    exact (c2pHomeo.symm.image_interior P.polyRegion).symm
  -- `p2c '' P.polyRegion ⊆ convexHull ℝ (V : Set ℂ)`.
  have hsub_hull : p2c '' P.polyRegion ⊆ convexHull ℝ (V : Set ℂ) := by
    rw [hV_eq]
    have h1 : p2c '' P.polyRegion ⊆ p2c '' convexHull ℝ P.vertices :=
      Set.image_mono (polyRegion_subset_convexHull_vertices P)
    have h2 : p2c '' convexHull ℝ P.vertices = convexHull ℝ (p2c '' P.vertices) :=
      LinearMap.image_convexHull p2cLinearMap P.vertices
    exact h2 ▸ h1
  exact
    { pts := p2c '' P.polyRegion
      isCompact := P.isCompact_polyRegion.image isometry_p2c.continuous
      isConvex := hconv.linear_image p2cLinearMap
      interior_nonempty := by rw [hint_eq]; exact P.nonempty_polyInt.image p2c
      regularClosed := by
        rw [hint_eq]
        have hcl : closure (p2c '' P.polyInt) = p2c '' closure P.polyInt :=
          (c2pHomeo.symm.image_closure P.polyInt).symm
        rw [hcl]; rfl
      verts := V
      verts_sub := by
        rw [hV_eq]
        exact Set.image_mono (by
          rintro _ ⟨i, rfl⟩
          exact P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _)))
      sub_hull := hsub_hull
      minAngle := minAng
      minAngle_pos := hmin_pos
      minAngle_lt_pi := hmin_lt_pi
      minAngle_witness := by
        obtain ⟨i₀, hi₀⟩ := hex_min
        refine ⟨p2c (P.poly.vertex i₀), p2c (uAt i₀), rAt i₀,
          Finset.mem_image.2 ⟨i₀, Finset.mem_univ i₀, rfl⟩,
          by rw [norm_p2c, (hspec i₀).1], (hspec i₀).2.2.2.1, ?_, ?_⟩
        · rw [← hi₀]; exact (hspec i₀).2.2.2.2.1
        · rw [← hi₀]; exact (hspec i₀).2.2.2.2.2
      extreme_cone := by
        intro d w hmin
        -- Any unique linear minimizer of `p2c '' P.polyRegion ⊆ convexHull ℝ V` must be in `V`!
        have hwV : w ∈ V := by
          by_contra hwNotV
          have hwH : w ∈ convexHull ℝ (V : Set ℂ) := hsub_hull hmin.2.1
          rw [Finset.convexHull_eq] at hwH
          obtain ⟨wt, hwt_nn, hwt_sum, hw_eq⟩ := hwH
          have hcm : V.centerMass wt id = ∑ x ∈ V, wt x • x := by
            simp [Finset.centerMass, hwt_sum]
          rw [hcm] at hw_eq
          have hlin_sum : linProj d w = ∑ x ∈ V, wt x * linProj d x := by
            rw [← hw_eq]
            have h1 : ∀ (s : Finset ℂ), linProj d (∑ x ∈ s, wt x • x) =
                ∑ x ∈ s, wt x * linProj d x := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [linProj]
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
                simp [linProj, add_mul, Complex.real_smul, mul_assoc]
            exact h1 V
          have hVsub : ∀ x ∈ V, x ∈ p2c '' P.polyRegion := by
            intro x hx
            rw [← Finset.mem_coe, hV_eq] at hx
            obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
            exact ⟨P.poly.vertex i,
              P.carrier_subset_polyRegion (ClosedPolygon.edge_subset_carrier (left_mem_segment ℝ _ _)), rfl⟩
          have hex_pos : ∃ x₀ ∈ V, 0 < wt x₀ := by
            by_contra hall
            push Not at hall
            have h0 : ∑ x ∈ V, wt x = 0 :=
              Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (hwt_nn x hx)
            linarith
          obtain ⟨x₀, hx₀V, hx₀pos⟩ := hex_pos
          have hlt : ∑ x ∈ V, wt x * linProj d w < ∑ x ∈ V, wt x * linProj d x := by
            apply Finset.sum_lt_sum
            · intro x hx
              have hne : x ≠ w := fun h => hwNotV (h ▸ hx)
              exact mul_le_mul_of_nonneg_left (le_of_lt (hmin.2.2 x (hVsub x hx) hne)) (hwt_nn x hx)
            · refine ⟨x₀, hx₀V, mul_lt_mul_of_pos_left ?_ hx₀pos⟩
              exact hmin.2.2 x₀ (hVsub x₀ hx₀V) (fun h => hwNotV (h ▸ hx₀V))
          rw [← Finset.sum_mul, hwt_sum, one_mul, ← hlin_sum] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hwV
        exact ⟨p2c (uAt i), αAt i, rAt i,
          by rw [norm_p2c, (hspec i).1], hmin_le i, (hspec i).2.2.1, (hspec i).2.2.2.1,
          (hspec i).2.2.2.2.2⟩ }

theorem SimplePolygon.toConvexPolygon_pts (P : SimplePolygon) (hconv : Convex ℝ P.polyRegion) :
    (P.toConvexPolygon hconv).pts = p2c '' P.polyRegion := rfl

/-! ## Part 4: Upgraded Theorem 22 (Convex Pieces Always Connect into a Simple Polygon) -/

/-- Convert a complex `RigidMotion` (from `ConnLean.Consequences`) to a `PlaneRigidMotion`. -/
noncomputable def RigidMotion.toPlaneRigid (M : RigidMotion) : PlaneRigidMotion where
  rot := c2p M.rot
  rot_unit := by
    have h := Complex.sq_norm M.rot
    rw [M.rot_unit, one_pow, Complex.normSq_apply] at h
    simp only [c2p_zero_coord, c2p_one_coord]
    linarith
  trans := c2p M.trans

lemma RigidMotion.toPlaneRigid_apply_c2p (M : RigidMotion) (z : ℂ) :
    M.toPlaneRigid.apply (c2p z) = c2p (M.apply z) := by
  ext i
  fin_cases i
  · simp [RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply,
      RigidMotion.apply, c2p]
  · simp [RigidMotion.toPlaneRigid, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply,
      RigidMotion.apply, c2p]; ring

lemma RigidMotion.toPlaneRigid_image_eq (M : RigidMotion) (S : Set Plane) :
    M.toPlaneRigid.apply '' S = c2p '' (M.apply '' (p2c '' S)) := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨M.apply (p2c y), ⟨p2c y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← M.toPlaneRigid_apply_c2p, c2p_p2c]
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [← M.toPlaneRigid_apply_c2p, c2p_p2c]⟩

/-- **Theorem 22 (Convex pieces always connect into a simple polygon)**:
Every finite nonempty family of convex simple polygons admits a permutation `σ` and proper rigid
motions `M` placing them with pairwise disjoint interiors so that:
1. their union is a `SimplePolygon` `U` (`U.polyRegion = ⋃ i, (M i).apply '' (P (σ i)).polyRegion`),
2. their interiors are pairwise disjoint, and
3. adding the pieces one at a time, each new piece meets the preceding union in a single
   positive-length line segment `segment ℝ a b` (`a ≠ b`). -/
theorem theorem_22_convex_simple_polygons {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SimplePolygon) (hconv : ∀ i, Convex ℝ (P i).polyRegion) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : Fin n → PlaneRigidMotion) (U : SimplePolygon),
      U.polyRegion = (⋃ i : Fin n, (M i).apply '' (P (σ i)).polyRegion) ∧
      (∀ i j : Fin n, i ≠ j →
        Disjoint ((M i).apply '' (P (σ i)).polyInt)
                 ((M j).apply '' (P (σ j)).polyInt)) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        ∃ (a b : Plane), a ≠ b ∧
          (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).polyRegion) ∩
            ((M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, hk⟩)).polyRegion) =
          segment ℝ a b) := by
  let PC : Fin n → ConvexPolygon := fun i => (P i).toConvexPolygon (hconv i)
  obtain ⟨σ, MC, hdisjC, _, hsegC⟩ := thm_convex_pieces hn PC
  let M : Fin n → PlaneRigidMotion := fun i => (MC i).toPlaneRigid
  have himg_reg : ∀ i : Fin n,
      (M i).apply '' (P (σ i)).polyRegion = c2p '' ((MC i).apply '' (PC (σ i)).pts) := fun i =>
    (MC i).toPlaneRigid_image_eq (P (σ i)).polyRegion
  have himg_int : ∀ i : Fin n,
      (M i).apply '' (P (σ i)).polyInt = c2p '' interior ((MC i).apply '' (PC (σ i)).pts) := by
    intro i
    have h1 : (M i).apply '' (P (σ i)).polyInt = interior ((M i).apply '' (P (σ i)).polyRegion) := by
      rw [← (P (σ i)).interior_polyRegion_eq]
      exact (M i).toHomeomorph.image_interior (P (σ i)).polyRegion
    rw [h1, himg_reg i]
    exact (c2pHomeo.image_interior _).symm
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint ((M i).apply '' (P (σ i)).polyInt) ((M j).apply '' (P (σ j)).polyInt) := by
    intro i j hij
    rw [himg_int i, himg_int j]
    exact Set.disjoint_image_of_injective c2p_injective (hdisjC i j hij)
  have hseg : ∀ (k : ℕ) (hk : k + 1 < n),
      ∃ (a b : Plane), a ≠ b ∧
        (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).polyRegion) ∩
          ((M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, hk⟩)).polyRegion) =
        segment ℝ a b := by
    intro k hk
    obtain ⟨v, u, ε, hu, hε, hinterC⟩ := hsegC k hk
    refine ⟨c2p v, c2p (v + (ε : ℂ) * u), ?_, ?_⟩
    · intro heq
      have h1 := c2p_injective heq
      have h2 : (ε : ℂ) * u = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h0 | hu0
      · exact hε.ne' (Complex.ofReal_eq_zero.1 h0)
      · rw [hu0, norm_zero] at hu; norm_num at hu
    · have hunion : (⋃ j : Fin (k + 1),
            (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).polyRegion) =
          c2p '' (⋃ j : Fin (k + 1),
            (MC ⟨j.1, by omega⟩).apply '' (PC (σ ⟨j.1, by omega⟩)).pts) := by
        rw [Set.image_iUnion]
        exact Set.iUnion_congr fun j => himg_reg ⟨j.1, by omega⟩
      rw [hunion, himg_reg ⟨k + 1, hk⟩, ← Set.image_inter c2p_injective, hinterC, c2p_image_segment]
  -- Inductively glue the placed polygons into a single `SimplePolygon`!
  have hglue_pref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n),
      ∃ U : SimplePolygon,
        U.polyRegion = ⋃ j : Fin m, (M ⟨j.1, lt_of_lt_of_le j.2 hmn⟩).apply ''
          (P (σ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).polyRegion := by
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro hm1 hmn
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨(M ⟨0, hmn⟩).mapSimplePolygon (P (σ ⟨0, hmn⟩)), ?_⟩
        rw [PlaneRigidMotion.polyRegion_mapSimplePolygon]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hx; exact ⟨⟨0, Nat.zero_lt_one⟩, hx⟩
        · rintro ⟨⟨j, hj⟩, hx⟩
          have : j = 0 := by omega
          subst this; exact hx
      · have hm1' : 1 ≤ m := by omega
        obtain ⟨Uprev, hUprev⟩ := ih hm1' (Nat.le_of_succ_le hmn)
        let Q := (M ⟨m, hmn⟩).mapSimplePolygon (P (σ ⟨m, hmn⟩))
        have hQ_reg : Q.polyRegion = (M ⟨m, hmn⟩).apply '' (P (σ ⟨m, hmn⟩)).polyRegion :=
          PlaneRigidMotion.polyRegion_mapSimplePolygon _ _
        obtain ⟨a, b, hab, hinter_ab⟩ := hseg (m - 1) (by omega)
        have hprev_eq : Uprev.polyRegion =
            ⋃ j : Fin ((m - 1) + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).polyRegion := by
          rw [hUprev]
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨⟨j, hj⟩, hx⟩; exact ⟨⟨j, by omega⟩, hx⟩
          · rintro ⟨⟨j, hj⟩, hx⟩; exact ⟨⟨j, by omega⟩, hx⟩
        have hQ_eq : Q.polyRegion =
            (M ⟨(m - 1) + 1, by omega⟩).apply '' (P (σ ⟨(m - 1) + 1, by omega⟩)).polyRegion := by
          rw [hQ_reg]
          have hm_eq : (⟨m, hmn⟩ : Fin n) = ⟨(m - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hm_eq]
        have hinter : Uprev.polyRegion ∩ Q.polyRegion = segment ℝ a b := by
          rw [hprev_eq, hQ_eq]; exact hinter_ab
        have hdisj_UQ : Disjoint Uprev.polyInt Q.polyInt := by
          rw [Set.disjoint_iff_inter_eq_empty, ← Uprev.interior_polyRegion_eq,
            ← Q.interior_polyRegion_eq, ← interior_inter, hinter]
          -- `interior (segment ℝ a b) = ∅`
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
          have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
          let u := dir (b - a)
          have hu_norm : ‖u‖ = 1 := isDirection_dir hba
          let y := x + (r / 2) • perp u
          have hy_ball : y ∈ ball x r := by
            rw [mem_ball, dist_eq_norm, show y - x = (r / 2) • perp u by simp only [y]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_perp, hu_norm, mul_one]
            linarith
          have hy_seg : y ∈ segment ℝ a b := interior_subset (hball hy_ball)
          have hx_seg : x ∈ segment ℝ a b := interior_subset hx
          have hdet_seg : ∀ z ∈ segment ℝ a b, det u (z - a) = 0 := by
            intro z hz
            rw [segment_eq_image' ℝ] at hz
            obtain ⟨t, _, rfl⟩ := hz
            have hba_eq : b - a = ‖b - a‖ • u := by
              simp only [u, dir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.2 hba).ne', one_smul]
            rw [add_sub_cancel_left, hba_eq, smul_smul, det_smul_right, det_self, mul_zero]
          have hx0 := hdet_seg x hx_seg
          have hy0 := hdet_seg y hy_seg
          have hdet_perp : det u (perp u) = 1 := by
            have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
              have h := congrArg (· ^ 2) hu_norm
              rw [EuclideanSpace.norm_sq_eq, one_pow] at h
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
            simp only [det, perp, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith
          have hdiff : y - a = (x - a) + (r / 2) • perp u := by simp only [y]; abel
          rw [hdiff, det_add_right, hx0, zero_add, det_smul_right, hdet_perp, mul_one] at hy0
          linarith
        obtain ⟨W, hW_reg, _⟩ := glue_simplePolygon_along_segment Uprev Q hab hdisj_UQ hinter
        refine ⟨W, ?_⟩
        rw [hW_reg, hUprev, hQ_reg]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨⟨j, hj⟩, hx⟩ | hx)
          · exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, hx⟩
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, hx⟩
        · rintro ⟨⟨j, hj⟩, hx⟩
          by_cases hlt : j < m
          · exact Or.inl ⟨⟨j, hlt⟩, hx⟩
          · have hjm : j = m := by omega
            subst hjm
            exact Or.inr hx
  obtain ⟨U, hU_reg⟩ := hglue_pref n hn le_rfl
  exact ⟨σ, M, U, hU_reg, hdisj, hseg⟩

end ConnLean
