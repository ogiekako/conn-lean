import ConnLean.Variants.StrictPLLETR
import ConnLean.Variants.ReflLower
import ConnLean.Variants.HoleFreeLower
import ConnLean.Variants.LowerInstance
import ConnLean.Main
import ConnLean.TM2Main

/-!
# Lower Bound Reductions for All CONN Variants (`ConnLean.Variants.LowerMain`)

Integrates the lower-bound reductions from `PLL-ETR` to all five `CONN` variants
(`CONNRefl`, `CONNSimple`, `CONNSimpleRefl`, `CONNHoleFree`, `CONNHoleFreeRefl`):
1. Unmodified `plletrToConn` already reduces `PLLETR.Accepted` to `CONNRefl.Accepted`
   (`plletrToConn_refl_iff`, `plletr_le_connRefl_unmodified_tm`).
2. Modified v2 reduction `plletrToConnV2` simultaneously achieves simple-polygon / hole-free
   completeness by sequential single-segment disk gluing AND soundness under arbitrary planar
   isometries (`plletr_le_connRefl_tm`, `plletr_le_connSimple_tm`, `plletr_le_connSimpleRefl_tm`,
   `plletr_le_connHoleFree_tm`, `plletr_le_connHoleFreeRefl_tm`), together with the Theorem 3 /
   Theorem 20 piece-count and vertex-count bounds (`theorem_variants_moreover`,
   `theorem_variants_tm_moreover`, `plletrToConnV2_diskGluing`).
-/

open Schoenflies

namespace ConnLean

/-! ## 1. Unmodified `plletrToConn` Reduction to `CONNRefl` -/

/-- Unmodified `plletrToConn` already reduces `PLL-ETR` to `CONNRefl` (Lemma `lem:refl-lower`). -/
theorem plletrToConn_refl_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNRefl.Accepted (plletrToConn X) := by
  constructor
  · intro h
    exact CONN.to_refl ((plletr_le_conn.correct X).mp h)
  · intro h_refl
    have h_acc :=
      pairedWordToConn_refl_sound (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X)) h_refl
    exact (normalForm_accepted_iff X).mp ((pairedWord_accepted_iff (toWeakRowSystem X)).mp h_acc)

/-- Polynomial-time Turing-machine reduction from `PLL-ETR` to `CONNRefl`
using the unmodified `plletrToConn` map. -/
noncomputable def plletr_le_connRefl_unmodified_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNRefl.Accepted where
  map := plletrToConn
  correct := plletrToConn_refl_iff
  polyTime := Classical.choice plletr_le_conn_polyTM_std

/-! ## 2. Modified v2 Lower-Bound Reduction `plletrToConnV2` -/

/-- Strictified paired return word compiled from `X`. -/
def plletrToPairedWordV2 (X : PLLETRInstance) : PairedReturnWord :=
  plletrToPairedWord (strictifyPLLETR X)

/-- Modified v2 `CONN` instance for `X` (strictified `PLL-ETR` + $\eta$-inset terminal probes):
simultaneously simple-polygon / hole-free complete and reflection-sound. -/
def plletrToConnV2 (X : PLLETRInstance) : ConnInstance :=
  pairedWordToConnEta (plletrToPairedWordV2 X)
    (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X)))

/-- `plletrToConnV2` is computable in polynomial time by a Mathlib `TM2` Turing machine. -/
theorem plletrToConnV2_polyTM_std :
    PolyTM encodePLLETRStd encodeConn plletrToConnV2 := by
  let encW : { W : PairedReturnWord // PairedDataSetting W } → List Bool :=
    fun W => encodePairedReturnWord W.1
  have hAlg0 : PolyTM encodePLLETRStd encW
      (fun Y => ⟨plletrToPairedWord Y, pairedWord_setting (toWeakRowSystem Y)⟩) := by
    obtain ⟨m⟩ := plletrToPairedWord_polyTM_std
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun Y => m.outputsFun Y⟩⟩
  have hAlg : PolyTM encodePLLETRStd encW
      (fun X => ⟨plletrToPairedWordV2 X, pairedWord_setting (toWeakRowSystem (strictifyPLLETR X))⟩) :=
    PolyTM.of_eq (fun _ => rfl) (strictifyPLLETR_polyTM_std.comp hAlg0)
  exact PolyTM.of_eq (fun _ => rfl) (hAlg.comp pairedWordToConnEta_polyTM)

/-- Simple-polygon completeness of `plletrToConnV2`. -/
theorem plletrToConnV2_simple_complete (X : PLLETRInstance) (h : PLLETR.Accepted X) :
    CONNSimple.Accepted (plletrToConnV2 X) := by
  obtain ⟨b, hacc, hmark, hturn⟩ := (compileStrictPLLETR_strict_marks X).2 h
  exact pairedWordToConnEta_simple_complete (plletrToPairedWordV2 X)
    (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X))) b hacc hmark hturn

/-- Reflection soundness of `plletrToConnV2`. -/
theorem plletrToConnV2_refl_sound (X : PLLETRInstance)
    (h : CONNRefl.Accepted (plletrToConnV2 X)) :
    PLLETR.Accepted X := by
  have hW := pairedWordToConnEta_refl_sound (plletrToPairedWordV2 X)
    (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X))) h
  exact (compileStrictPLLETR_strict_marks X).1.mp hW

theorem plletrToConnV2_conn_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONN.Accepted (plletrToConnV2 X) :=
  ⟨fun h => CONNSimple.to_conn (plletrToConnV2_simple_complete X h),
   fun h => plletrToConnV2_refl_sound X (CONN.to_refl h)⟩

theorem plletrToConnV2_connRefl_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNRefl.Accepted (plletrToConnV2 X) :=
  ⟨fun h => CONN.to_refl (CONNSimple.to_conn (plletrToConnV2_simple_complete X h)),
   plletrToConnV2_refl_sound X⟩

theorem plletrToConnV2_connSimple_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNSimple.Accepted (plletrToConnV2 X) :=
  ⟨plletrToConnV2_simple_complete X,
   fun h => plletrToConnV2_refl_sound X (CONN.to_refl (CONNSimple.to_conn h))⟩

theorem plletrToConnV2_connSimpleRefl_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNSimpleRefl.Accepted (plletrToConnV2 X) :=
  ⟨fun h => CONNSimple.to_simpleRefl (plletrToConnV2_simple_complete X h),
   fun h => plletrToConnV2_refl_sound X
     (CONNHoleFreeRefl.to_connRefl (CONNSimpleRefl.to_holeFreeRefl h))⟩

theorem plletrToConnV2_connHoleFree_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNHoleFree.Accepted (plletrToConnV2 X) :=
  ⟨fun h => CONNSimple.to_holeFree (plletrToConnV2_simple_complete X h),
   fun h => plletrToConnV2_refl_sound X (CONN.to_refl (CONNHoleFree.to_conn h))⟩

theorem plletrToConnV2_connHoleFreeRefl_iff (X : PLLETRInstance) :
    PLLETR.Accepted X ↔ CONNHoleFreeRefl.Accepted (plletrToConnV2 X) :=
  ⟨fun h => CONNSimpleRefl.to_holeFreeRefl
     (CONNSimple.to_simpleRefl (plletrToConnV2_simple_complete X h)),
   fun h => plletrToConnV2_refl_sound X (CONNHoleFreeRefl.to_connRefl h)⟩

/-- Polynomial-time TM reduction `PLL-ETR ⪯ₚ CONNRefl` via `plletrToConnV2`. -/
noncomputable def plletr_le_connRefl_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connRefl_iff
  polyTime := Classical.choice plletrToConnV2_polyTM_std

/-- Polynomial-time TM reduction `PLL-ETR ⪯ₚ CONNSimple` via `plletrToConnV2`. -/
noncomputable def plletr_le_connSimple_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNSimple.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connSimple_iff
  polyTime := Classical.choice plletrToConnV2_polyTM_std

/-- Polynomial-time TM reduction `PLL-ETR ⪯ₚ CONNSimpleRefl` via `plletrToConnV2`. -/
noncomputable def plletr_le_connSimpleRefl_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNSimpleRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connSimpleRefl_iff
  polyTime := Classical.choice plletrToConnV2_polyTM_std

/-- Polynomial-time TM reduction `PLL-ETR ⪯ₚ CONNHoleFree` via `plletrToConnV2`. -/
noncomputable def plletr_le_connHoleFree_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNHoleFree.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connHoleFree_iff
  polyTime := Classical.choice plletrToConnV2_polyTM_std

/-- Polynomial-time TM reduction `PLL-ETR ⪯ₚ CONNHoleFreeRefl` via `plletrToConnV2`. -/
noncomputable def plletr_le_connHoleFreeRefl_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONNHoleFreeRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connHoleFreeRefl_iff
  polyTime := Classical.choice plletrToConnV2_polyTM_std

/-! ## 3. Sequential Single-Segment Disk Gluing & Piece/Vertex Bounds -/

/-- **Sequential Single-Segment Disk Gluing** (Theorem 20 "Moreover"):
For every accepted `PLL-ETR` instance `X`, the polygons of `inst := plletrToConnV2 X` admit
proper rigid motions `M` and a linear ordering `ord` such that open interiors are pairwise
disjoint, every prefix union is a `SimplePolygon`, and each newly added piece meets the union
of preceding pieces in a single positive-length boundary segment `segment ℝ a b` (`a ≠ b`). -/
theorem plletrToConnV2_diskGluing (X : PLLETRInstance) (h : PLLETR.Accepted X) :
    let inst := plletrToConnV2 X
    ∃ (M : Fin inst.n → PlaneRigidMotion) (ord : Fin inst.n ≃ Fin inst.n),
      let Q : Fin inst.n → SimplePolygon := fun r =>
        (M (ord r)).mapSimplePolygon ((inst.pieces (ord r)).toSimplePolygon)
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).apply '' (inst.pieces i).interior)
                 ((M j).apply '' (inst.pieces j).interior)) ∧
      (∀ (k : ℕ) (_hk : k < inst.n),
        ∃ U : SimplePolygon,
          U.polyRegion = ⋃ (r : Fin inst.n) (_ : r.1 ≤ k), (Q r).polyRegion) ∧
      (∀ (k : ℕ) (hk : k + 1 < inst.n),
        ∃ a b : Plane, a ≠ b ∧
          (⋃ (r : Fin inst.n) (_ : r.1 ≤ k), (Q r).polyRegion) ∩
            (Q ⟨k + 1, hk⟩).polyRegion = segment ℝ a b) := by
  obtain ⟨b, hacc, hmark, hturn⟩ := (compileStrictPLLETR_strict_marks X).2 h
  obtain ⟨M, ord, h1, h2, h3⟩ := pairedWordToConnEta_diskGluing_complete (plletrToPairedWordV2 X)
    (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X))) b hacc hmark hturn
  exact ⟨M, ord, h1, h2, fun k hk => h3 k (by
    change k + 1 < 2 * (plletrToPairedWordV2 X).n + 3 at hk
    omega)⟩

/-- Frame vertex count bound for `plletrToConnV2 X` (`O(P²)`). -/
theorem plletrToConnV2_frame_vertex_count (X : PLLETRInstance) :
    let inst := plletrToConnV2 X
    (inst.pieces ⟨0, inst.hn⟩).m + 3 ≤ 65 * 10 ^ 23 * (inst.n - 1) ^ 2 := by
  have hn : (plletrToConnV2 X).n - 1 = 2 * (plletrToPairedWordV2 X).n + 2 := by
    simp [plletrToConnV2, pairedWordToConnEta]
  dsimp only
  rw [hn]
  simpa [plletrToConnV2, pairedWordToConnEta] using
    framePoly_vertex_count_le (plletrToPairedWordV2 X)
      (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X)))

/-- Non-frame vertex count bound (`≤ 560`) for `plletrToConnV2 X`. -/
theorem plletrToConnV2_nonframe_vertex_count (X : PLLETRInstance)
    (i : Fin (plletrToConnV2 X).n) (hi : i.1 ≠ 0) :
    ((plletrToConnV2 X).pieces i).m + 3 ≤ 560 := by
  simpa [plletrToConnV2, pairedWordToConnEta, hi] using
    cardPolyEta_vertex_count_le_560 (plletrToPairedWordV2 X)
      (pairedWord_setting (toWeakRowSystem (strictifyPLLETR X)))
      (pieceOfFin (plletrToPairedWordV2 X) i) (pieceOfFin_ne_frame hi)

/-- Polynomial piece count bound for `plletrToConnV2 X` in `Sized.bitSize X`. -/
theorem plletrToConnV2_piece_count_poly :
    ∃ C d : ℕ, ∀ X : PLLETRInstance,
      (plletrToConnV2 X).n - 1 ≤ C * (Sized.bitSize X + 1) ^ d := by
  rcases strictifyPLLETR_size_bound with ⟨C₁, d₁, h₁⟩
  rcases plletr_to_pairedWord_poly.sizeBound with ⟨C₂, d₂, h₂⟩
  refine ⟨2 * C₂ * (C₁ + 1) ^ d₂ + 2, d₁ * d₂, fun X => ?_⟩
  have hWn : (plletrToConnV2 X).n - 1 = 2 * (plletrToPairedWordV2 X).n + 2 := by
    simp [plletrToConnV2, pairedWordToConnEta]
  have hn_le : ∀ W : PairedReturnWord, W.n ≤ Sized.bitSize W := fun W => by
    dsimp only [Sized.bitSize]
    omega
  have hY : Sized.bitSize (strictifyPLLETR X) + 1 ≤ (C₁ + 1) * (Sized.bitSize X + 1) ^ d₁ := by
    have hpow : 1 ≤ (Sized.bitSize X + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
    have := h₁ X
    nlinarith
  have hW : (plletrToPairedWordV2 X).n ≤
      C₂ * (C₁ + 1) ^ d₂ * (Sized.bitSize X + 1) ^ (d₁ * d₂) := by
    calc (plletrToPairedWordV2 X).n
        ≤ Sized.bitSize (plletrToPairedWordV2 X) := hn_le (plletrToPairedWordV2 X)
      _ ≤ C₂ * (Sized.bitSize (strictifyPLLETR X) + 1) ^ d₂ := h₂ (strictifyPLLETR X)
      _ ≤ C₂ * ((C₁ + 1) * (Sized.bitSize X + 1) ^ d₁) ^ d₂ :=
          Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hY d₂)
      _ = C₂ * (C₁ + 1) ^ d₂ * (Sized.bitSize X + 1) ^ (d₁ * d₂) := by
          rw [mul_pow, ← pow_mul]; ring
  have hpow2 : 1 ≤ (Sized.bitSize X + 1) ^ (d₁ * d₂) :=
    Nat.one_le_pow (d₁ * d₂) _ (Nat.succ_pos _)
  rw [hWn]
  nlinarith

/-- Combined piece-count and vertex-count bounds for `plletrToConnV2` (`Sized.bitSize` form). -/
theorem theorem_variants_moreover :
    ∃ C_frame C_P d_P : ℕ, ∀ X : PLLETRInstance,
      let inst := plletrToConnV2 X
      let P := inst.n - 1
      P ≤ C_P * (Sized.bitSize X + 1) ^ d_P ∧
      (inst.pieces ⟨0, inst.hn⟩).m + 3 ≤ C_frame * P ^ 2 ∧
      ∀ i : Fin inst.n, i.1 ≠ 0 → (inst.pieces i).m + 3 ≤ 560 := by
  rcases plletrToConnV2_piece_count_poly with ⟨C_P, d_P, hP⟩
  exact ⟨65 * 10 ^ 23, C_P, d_P, fun X =>
    ⟨hP X, plletrToConnV2_frame_vertex_count X, plletrToConnV2_nonframe_vertex_count X⟩⟩

/-- Combined piece-count and vertex-count bounds for `plletrToConnV2` (`encodePLLETRStd` form). -/
theorem theorem_variants_tm_moreover :
    ∃ C_frame C_P d_P : ℕ, ∀ X : PLLETRInstance,
      let inst := plletrToConnV2 X
      let P := inst.n - 1
      P ≤ C_P * ((encodePLLETRStd X).length + 1) ^ d_P ∧
      (inst.pieces ⟨0, inst.hn⟩).m + 3 ≤ C_frame * P ^ 2 ∧
      ∀ i : Fin inst.n, i.1 ≠ 0 → (inst.pieces i).m + 3 ≤ 560 := by
  rcases PolyTM.output_poly plletrToConnV2_polyTM_std with ⟨Q, hQ⟩
  refine ⟨65 * 10 ^ 23, Q.eval 1 + Q.natDegree + 1, Q.eval 1 + Q.natDegree + 1, fun X => ?_⟩
  refine ⟨?_, plletrToConnV2_frame_vertex_count X, plletrToConnV2_nonframe_vertex_count X⟩
  set L := (encodePLLETRStd X).length
  have hP_le_enc : (plletrToConnV2 X).n - 1 ≤ (encodeConn (plletrToConnV2 X)).length := by
    have h1 := encList_length_ge encRatSimplePolygon (List.ofFn (plletrToConnV2 X).pieces)
    simp only [List.length_ofFn] at h1
    unfold encodeConn encFinFun
    rw [List.length_append]
    omega
  have hQ_le : Q.eval L ≤ (Q.eval 1 + 1) * (L + 1) ^ Q.natDegree := by
    have h1 : Q.eval 1 = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i := by
      rw [Polynomial.eval_eq_sum_range]; simp
    calc Q.eval L
        = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * L ^ i :=
          Polynomial.eval_eq_sum_range L
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (L + 1) ^ i :=
          Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) i)
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (L + 1) ^ Q.natDegree :=
          Finset.sum_le_sum fun i hi =>
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos L) (by simpa [Nat.lt_succ_iff] using hi))
      _ = Q.eval 1 * (L + 1) ^ Q.natDegree := by rw [h1, Finset.sum_mul]
      _ ≤ (Q.eval 1 + 1) * (L + 1) ^ Q.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  set d := Q.eval 1 + Q.natDegree + 1
  have hdeg : Q.natDegree ≤ d := by omega
  have hpow : (L + 1) ^ Q.natDegree ≤ (L + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos L) hdeg
  have hc : Q.eval 1 + 1 ≤ d := by omega
  calc (plletrToConnV2 X).n - 1
      ≤ (encodeConn (plletrToConnV2 X)).length := hP_le_enc
    _ ≤ Q.eval L := hQ X
    _ ≤ (Q.eval 1 + 1) * (L + 1) ^ Q.natDegree := hQ_le
    _ ≤ d * (L + 1) ^ d := Nat.mul_le_mul hc hpow

end ConnLean
