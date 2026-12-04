import ConnLean.Variants.VariantUpperTM2Align
import ConnLean.Variants.VariantUpperTM2FormA

/-!
# Formula-List Encoding Alignment (Part A)

Proves exact bit-level agreement between the typed formula lists
`boolSignFs`, `reflFs`, `oneHotFs`, `treeFs`, `zFs`, `matrixRowsFs`
and `variantNormToPLLETR.pairs` from `VariantUpperFormula.lean`
and their raw TM2-computable counterparts in `VariantUpperTM2FormA.lean`.
-/

namespace ConnLean

/-! ## Local Helpers -/

private lemma finRange_two_map_val : (List.finRange 2).map Fin.val = [0, 1] := rfl
private lemma finRange_three_map_val : (List.finRange 3).map Fin.val = [0, 1, 2] := rfl
private lemma finRange_five_map_val : (List.finRange 5).map Fin.val = [0, 1, 2, 3, 4] := rfl

private lemma encAnd_eq_raw {n : ℕ} (φ ψ : QFFormula n) :
    encQFFormula (.and φ ψ) = rawAndBits (encQFFormula φ) (encQFFormula ψ) :=
  rfl

private lemma encConst_eq_raw {n : ℕ} (b : Bool) :
    encQFFormula (.const (n := n) b) = rawConstBits b :=
  rfl

private lemma vfPolys_edges_len (N : NormalizedConnInstance) (j : Fin N.n) :
    ((vfPolys (rawParamsOf N)).getD j.1 ([], [])).1.length = (N.pieces j).edges.length := by
  rw [vfPolys_eq, List.getD_eq_getElem _ _ (by simp [j.2])]
  simp [vfNormPolyToRaw]

private lemma filter_nonZero_finRange (n : ℕ) :
    ((List.range n).filter fun j => decide (j ≠ 0)) =
      ((List.finRange n).filter fun j => decide (j.1 ≠ 0)).map Fin.val := by
  rw [← vf_finRange_map_val n, List.filter_map]
  rfl

/-! ## 1. `boolSignFs` -/

theorem enc_boolSignFs_eq_raw (N : NormalizedConnInstance) :
    (boolSignFs N).map encQFFormula = rawBoolSignFs (rawParamsOf N) := by
  unfold boolSignFs rawBoolSignFs
  rw [vfBoolRange_eq, vfVarRange_eq, ← vf_finRange_map_val (boolVarCount N),
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_apply]
  rw [encAtomEqZero_eq_raw]
  have hsq := spToRaw_smSq (n := varCount N) 1 ⟨v.1, lt_of_lt_of_le v.2 (boolVarCount_le_varCount N)⟩
  have hcon := spToRaw_smConst (n := varCount N) (-1)
  simp only [spToRaw, List.map_cons, List.map_nil, List.singleton_inj] at hsq hcon ⊢
  rw [hsq, hcon]

/-! ## 2. `reflFs` -/

theorem enc_reflFs_eq_raw (allowRefl : Bool) (N : NormalizedConnInstance) :
    (reflFs allowRefl N).map encQFFormula = rawReflFs allowRefl (rawParamsOf N) := by
  cases allowRefl
  · unfold reflFs rawReflFs
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vfNRange_eq, vfVarRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    rw [encVarEqBool_eq_raw, rawTauVar_eq]
  · rfl

/-! ## 3. `oneHotFs` -/

theorem enc_oneHotFs_eq_raw (N : NormalizedConnInstance) :
    (oneHotFs N).map encQFFormula = rawOneHotFs (rawParamsOf N) := by
  unfold oneHotFs rawOneHotFs
  simp only [List.map_append]
  rw [vfNRange_eq, vfERange_eq, vfE1Range_eq, vfPRange_eq, vfDRange_eq, vfRRange_eq, vfVarRange_eq]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
      ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [List.map_map]
    apply List.map_congr_left; intro p _
    exact (rawParentVar_eq N j p).symm
  · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [List.map_map]
    apply List.map_congr_left; intro d _
    exact (rawDepthVar_eq N j d).symm
  · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← vf_finRange_map_val N.numEdges, List.map_map]
    apply List.map_congr_left; intro α _
    exact (rawPEdgeVar_eq N j α).symm
  · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← vf_finRange_map_val N.numEdges, List.map_map]
    apply List.map_congr_left; intro α _
    exact (rawCEdgeVar_eq N j α).symm
  · rw [← vf_finRange_map_val N.triPairs.length, List.map_map, List.map_map]
    apply List.map_congr_left; intro pIdx _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← finRange_three_map_val, List.map_map]
    apply List.map_congr_left; intro s _
    exact (rawSideIdxVar_eq N pIdx s).symm
  · rw [← finRange_five_map_val, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro tag _
    rw [← vf_finRange_map_val N.numEdges, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro α _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro β _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← finRange_three_map_val, List.map_map]
    apply List.map_congr_left; intro s _
    exact (rawSignVar_eq N tag α β s).symm
  · rw [← vf_finRange_map_val (2 * N.n - 1), List.map_map, List.map_map]
    apply List.map_congr_left; intro k _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← vf_finRange_map_val (refinedNumRows N), List.map_map]
    apply List.map_congr_left; intro r _
    exact (rawSelectIVar_eq N k r).symm
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [← vf_finRange_map_val (N.numEdges + 1), List.map_map]
    apply List.map_congr_left; intro ℓ _
    exact (rawCycLenVar_eq N ℓ).symm
  · rw [← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
    apply List.map_congr_left; intro k _
    dsimp only [Function.comp_apply]
    rw [encOneHot_eq_raw]
    apply congrArg (rawOneHotBits (List.range (varCount N)))
    rw [List.map_map]
    apply List.map_congr_left; intro α _
    exact (rawCycVar_eq N k α).symm

/-! ## 4. `treeFs` -/

theorem enc_treeFs_eq_raw (N : NormalizedConnInstance) :
    (treeFs N).map encQFFormula = rawTreeFs (rawParamsOf N) := by
  unfold treeFs rawTreeFs
  simp only [List.map_append]
  rw [vfNRange_eq, vfERange_eq, vfVarRange_eq, filter_nonZero_finRange N.n]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · simp only [List.map_cons, List.map_nil, encVarEqBool_eq_raw]
    rw [rawDepthVar_eq N ⟨0, N.hn⟩ ⟨0, N.hn⟩]
  · rw [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro j _
    rw [← vf_finRange_map_val N.n, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro p _
    rw [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro dp _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro dj _
    dsimp only [Function.comp_apply]
    by_cases h : dp.1 < dj.1
    · rw [if_pos h, if_pos h, encConst_eq_raw]
    · rw [if_neg h, if_neg h, encImp3_eq_raw, encConst_eq_raw,
        rawParentVar_eq N j p, rawDepthVar_eq N p dp, rawDepthVar_eq N j dj]
  · rw [← vf_finRange_map_val N.n, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro j _
    rw [← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
    apply List.map_congr_left; intro α _
    dsimp only [Function.comp_apply]
    rw [encImp1_eq_raw, encVarEqBool_eq_raw, rawPEdgeVar_eq N j α,
      vfOwners_getD N α, rawParentVar_eq N j (ownerPiece N α)]
  · rw [← vf_finRange_map_val N.n, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro j _
    rw [← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
    apply List.map_congr_left; intro α _
    dsimp only [Function.comp_apply]
    rw [vfOwners_getD N α]
    by_cases h : ownerPiece N α = j
    · have h' : ((ownerPiece N α).1 == j.1) = true := beq_iff_eq.mpr (congrArg Fin.val h)
      rw [if_pos h, if_pos h', encConst_eq_raw]
    · have h' : ((ownerPiece N α).1 == j.1) = false :=
        beq_false_of_ne (fun he => h (Fin.ext he))
      rw [if_neg h, if_neg (by simp only [h', Bool.false_eq_true, not_false_eq_true]),
        encVarEqBool_eq_raw, rawCEdgeVar_eq N j α]

/-! ## 5. `zFs` -/

private lemma enc_zFs_midZ_eq (N : NormalizedConnInstance) :
    (((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
      (List.finRange N.numEdges).flatMap fun αp =>
        [false, true].map fun b =>
          let p := ownerPiece N αp
          let eP := condReflectEdge N αp b
          imp2 (pEdgeVar N j αp) true (tauVar N p) b
            (.and
              (slotLinEq (one_le_variantIntWidth N) (zMidReSlot N j)
                [(eP.vec.re, zReSlot N p), (-eP.vec.im, zImSlot N p)] 0)
              (slotLinEq (one_le_variantIntWidth N) (zMidImSlot N j)
                [(eP.vec.re, zImSlot N p), (eP.vec.im, zReSlot N p)] 0))).map encQFFormula =
    ((vfNRange (rawParamsOf N)).filter fun j => decide (j ≠ 0)).flatMap fun j =>
      (vfERange (rawParamsOf N)).flatMap fun αp =>
        [false, true].map fun b =>
          let p := (vfOwners (rawParamsOf N)).getD αp 0
          let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges (rawParamsOf N)) αp b)
          rawImp2Bits (vfVarRange (rawParamsOf N)) (rawPEdgeVar (rawParamsOf N) j αp) true
            (rawTauVar (rawParamsOf N) p) b
            (rawAndBits
              (rawSlotLinEqP (rawParamsOf N) (rawZMidReBase (rawParamsOf N) j)
                [(v.re, rawZReBase (rawParamsOf N) p), (-v.im, rawZImBase (rawParamsOf N) p)] 0)
              (rawSlotLinEqP (rawParamsOf N) (rawZMidImBase (rawParamsOf N) j)
                [(v.re, rawZImBase (rawParamsOf N) p), (v.im, rawZReBase (rawParamsOf N) p)] 0)) := by
  rw [vfNRange_eq, vfERange_eq, vfVarRange_eq, filter_nonZero_finRange N.n]
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro j _
  rw [← vf_finRange_map_val N.numEdges, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro αp _
  rw [List.map_map]
  apply List.map_congr_left; intro b _
  dsimp only [Function.comp_apply]
  rw [vfOwners_getD N αp, rawEdgeVec_condReflectEdge_eq N αp b,
    encImp2_eq_raw, rawPEdgeVar_eq N j αp, rawTauVar_eq N (ownerPiece N αp),
    encAnd_eq_raw]
  apply congrArg (rawImp2Bits (List.range (varCount N)) (pEdgeVar N j αp).1 true
    (tauVar N (ownerPiece N αp)).1 b)
  refine congrArg₂ rawAndBits ?_ ?_
  · exact encQFFormula_slotLinEq N (zMidReSlot N j) (rawZMidReBase (rawParamsOf N) j.1)
      (zMidReSlot_val N j) _ _
      (List.Forall₂.cons ⟨rfl, zReSlot_val N (ownerPiece N αp)⟩
        (List.Forall₂.cons ⟨rfl, zImSlot_val N (ownerPiece N αp)⟩ List.Forall₂.nil)) 0
  · exact encQFFormula_slotLinEq N (zMidImSlot N j) (rawZMidImBase (rawParamsOf N) j.1)
      (zMidImSlot_val N j) _ _
      (List.Forall₂.cons ⟨rfl, zImSlot_val N (ownerPiece N αp)⟩
        (List.Forall₂.cons ⟨rfl, zReSlot_val N (ownerPiece N αp)⟩ List.Forall₂.nil)) 0

private lemma enc_zFs_stepZ_eq (N : NormalizedConnInstance) :
    (((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
      (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
        [false, true].map fun b =>
          let αc := globalEdgeIdxC N j kc
          let eC := condReflectEdge N αc b
          let u := -eC.vec.conj
          imp2 (cEdgeVar N j αc) true (tauVar N j) b
            (.and
              (slotLinEq (one_le_variantIntWidth N) (zReSlot N j)
                [(u.re, zMidReSlot N j), (-u.im, zMidImSlot N j)] 0)
              (slotLinEq (one_le_variantIntWidth N) (zImSlot N j)
                [(u.re, zMidImSlot N j), (u.im, zMidReSlot N j)] 0))).map encQFFormula =
    ((vfNRange (rawParamsOf N)).filter fun j => decide (j ≠ 0)).flatMap fun j =>
      (List.range ((vfPolys (rawParamsOf N)).getD j ([], [])).1.length).flatMap fun kc =>
        [false, true].map fun b =>
          let αc := (vfEdgeOffs (rawParamsOf N)).getD j 0 + kc
          let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges (rawParamsOf N)) αc b)
          let u := -v.conj
          rawImp2Bits (vfVarRange (rawParamsOf N)) (rawCEdgeVar (rawParamsOf N) j αc) true
            (rawTauVar (rawParamsOf N) j) b
            (rawAndBits
              (rawSlotLinEqP (rawParamsOf N) (rawZReBase (rawParamsOf N) j)
                [(u.re, rawZMidReBase (rawParamsOf N) j), (-u.im, rawZMidImBase (rawParamsOf N) j)] 0)
              (rawSlotLinEqP (rawParamsOf N) (rawZImBase (rawParamsOf N) j)
                [(u.re, rawZMidImBase (rawParamsOf N) j), (u.im, rawZMidReBase (rawParamsOf N) j)] 0)) := by
  rw [vfNRange_eq, vfVarRange_eq, filter_nonZero_finRange N.n]
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro j _
  rw [vfPolys_edges_len N j, ← vf_finRange_map_val (N.pieces j).edges.length,
    List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro kc _
  rw [List.map_map]
  apply List.map_congr_left; intro b _
  dsimp only [Function.comp_apply]
  rw [vfGlobalEdgeIdxC_eq N j kc, rawEdgeVec_condReflectEdge_eq N (globalEdgeIdxC N j kc) b,
    encImp2_eq_raw, rawCEdgeVar_eq N j (globalEdgeIdxC N j kc), rawTauVar_eq N j,
    encAnd_eq_raw]
  apply congrArg (rawImp2Bits (List.range (varCount N)) (cEdgeVar N j (globalEdgeIdxC N j kc)).1 true
    (tauVar N j).1 b)
  refine congrArg₂ rawAndBits ?_ ?_
  · exact encQFFormula_slotLinEq N (zReSlot N j) (rawZReBase (rawParamsOf N) j.1)
      (zReSlot_val N j) _ _
      (List.Forall₂.cons ⟨rfl, zMidReSlot_val N j⟩
        (List.Forall₂.cons ⟨rfl, zMidImSlot_val N j⟩ List.Forall₂.nil)) 0
  · exact encQFFormula_slotLinEq N (zImSlot N j) (rawZImBase (rawParamsOf N) j.1)
      (zImSlot_val N j) _ _
      (List.Forall₂.cons ⟨rfl, zMidImSlot_val N j⟩
        (List.Forall₂.cons ⟨rfl, zMidReSlot_val N j⟩ List.Forall₂.nil)) 0

private lemma enc_zFs_prodZ_eq (N : NormalizedConnInstance) :
    ((List.finRange N.n).flatMap fun i =>
      (List.finRange N.n).flatMap fun j =>
        let imLhs := polySub
          (polyMul (twoIntPoly (one_le_variantIntWidth N) (zReSlot N i))
            (twoIntPoly (one_le_variantIntWidth N) (zImSlot N j)))
          (polyMul (twoIntPoly (one_le_variantIntWidth N) (zImSlot N i))
            (twoIntPoly (one_le_variantIntWidth N) (zReSlot N j)))
        let imRhs := polyScale 2 (twoIntPoly (one_le_variantIntWidth N) (zProdImSlot N i j))
        [ intSumMulEq (one_le_variantIntWidth N) [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)]
            true (zProdReSlot N i j),
          .atom (.eqZero (polySub imLhs imRhs)) ]).map encQFFormula =
    (vfNRange (rawParamsOf N)).flatMap fun i =>
      (vfNRange (rawParamsOf N)).flatMap fun j =>
        let imLhs := rawPolySub
          (rawPolyMulR (vfVarRange (rawParamsOf N))
            (rawTwoIntPolyP (rawParamsOf N) (rawZReBase (rawParamsOf N) i))
            (rawTwoIntPolyP (rawParamsOf N) (rawZImBase (rawParamsOf N) j)))
          (rawPolyMulR (vfVarRange (rawParamsOf N))
            (rawTwoIntPolyP (rawParamsOf N) (rawZImBase (rawParamsOf N) i))
            (rawTwoIntPolyP (rawParamsOf N) (rawZReBase (rawParamsOf N) j)))
        let imRhs := rawPolyScale 2 (rawTwoIntPolyP (rawParamsOf N) (rawZProdImBase (rawParamsOf N) i j))
        [ rawIntSumMulEqP (rawParamsOf N)
            [(rawZReBase (rawParamsOf N) i, rawZReBase (rawParamsOf N) j),
             (rawZImBase (rawParamsOf N) i, rawZImBase (rawParamsOf N) j)]
            true (rawZProdReBase (rawParamsOf N) i j),
          rawAtomEqZeroBits (rawPolySub imLhs imRhs) ] := by
  rw [vfNRange_eq, vfVarRange_eq, ← vf_finRange_map_val N.n, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro i _
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro j _
  simp only [List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · exact encQFFormula_intSumMulEq N
      [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)]
      [(rawZReBase (rawParamsOf N) i.1, rawZReBase (rawParamsOf N) j.1),
       (rawZImBase (rawParamsOf N) i.1, rawZImBase (rawParamsOf N) j.1)]
      (List.Forall₂.cons ⟨zReSlot_val N i, zReSlot_val N j⟩
        (List.Forall₂.cons ⟨zImSlot_val N i, zImSlot_val N j⟩ List.Forall₂.nil))
      true (zProdReSlot N i j) (rawZProdReBase (rawParamsOf N) i.1 j.1)
      (zProdReSlot_val N i j)
  · rw [encAtomEqZero_eq_raw, spToRaw_polySub, spToRaw_polySub, spToRaw_polyMul, spToRaw_polyMul,
      spToRaw_polyScale, spToRaw_twoIntPoly N (zReSlot N i) _ (zReSlot_val N i),
      spToRaw_twoIntPoly N (zImSlot N j) _ (zImSlot_val N j),
      spToRaw_twoIntPoly N (zImSlot N i) _ (zImSlot_val N i),
      spToRaw_twoIntPoly N (zReSlot N j) _ (zReSlot_val N j),
      spToRaw_twoIntPoly N (zProdImSlot N i j) _ (zProdImSlot_val N i j)]

theorem enc_zFs_eq_raw (N : NormalizedConnInstance) :
    (zFs N).map encQFFormula = rawZFs (rawParamsOf N) := by
  unfold zFs rawZFs
  simp only [List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
      ?_ (enc_zFs_midZ_eq N)) (enc_zFs_stepZ_eq N)) (enc_zFs_prodZ_eq N)) ?_) ?_) ?_) ?_) ?_
  · simp only [List.map_cons, List.map_nil]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
    · exact encQFFormula_slotLinEq N (zReSlot N ⟨0, N.hn⟩)
        (rawZReBase (rawParamsOf N) 0) (zReSlot_val N ⟨0, N.hn⟩) [] [] List.Forall₂.nil 1
    · exact encQFFormula_slotLinEq N (zImSlot N ⟨0, N.hn⟩)
        (rawZImBase (rawParamsOf N) 0) (zImSlot_val N ⟨0, N.hn⟩) [] [] List.Forall₂.nil 0
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact encQFFormula_slotLinEq N (prefNsSlot N 0) (rawPrefNsBase (rawParamsOf N) 0)
      (prefNsSlot_val N 0) [] [] List.Forall₂.nil 1
  · rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intMulEq N (prefNsSlot N m.castSucc) (zProdReSlot N m m) (prefNsSlot N m.succ)
      (rawPrefNsBase (rawParamsOf N) m.1) (rawZProdReBase (rawParamsOf N) m.1 m.1)
      (rawPrefNsBase (rawParamsOf N) (m.1 + 1))
      (prefNsSlot_val N m.castSucc) (zProdReSlot_val N m m) (prefNsSlot_val N m.succ)
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [vfN_eq]
    exact encQFFormula_slotLinEq N (suffNsSlot N ⟨N.n, Nat.lt_succ_self N.n⟩)
      (rawSuffNsBase (rawParamsOf N) N.n) (suffNsSlot_val N ⟨N.n, Nat.lt_succ_self N.n⟩)
      [] [] List.Forall₂.nil 1
  · rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intMulEq N (zProdReSlot N m m) (suffNsSlot N m.succ) (suffNsSlot N m.castSucc)
      (rawZProdReBase (rawParamsOf N) m.1 m.1) (rawSuffNsBase (rawParamsOf N) (m.1 + 1))
      (rawSuffNsBase (rawParamsOf N) m.1)
      (zProdReSlot_val N m m) (suffNsSlot_val N m.succ) (suffNsSlot_val N m.castSucc)
  · rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intMulEq N (prefNsSlot N m.castSucc) (suffNsSlot N m.succ) (otherNsSlot N m)
      (rawPrefNsBase (rawParamsOf N) m.1) (rawSuffNsBase (rawParamsOf N) (m.1 + 1))
      (rawOtherNsBase (rawParamsOf N) m.1)
      (prefNsSlot_val N m.castSucc) (suffNsSlot_val N m.succ) (otherNsSlot_val N m)

/-! ## 6. `matrixRowsFs` -/

private lemma rawMatrixRowsFs_unfold (P : RawVFParams) :
    rawMatrixRowsFs P =
      ((vfN1Range P).flatMap fun idx =>
        let j := idx + 1
        (vfERange P).flatMap fun αp =>
          let p := (vfOwners P).getD αp 0
          (List.range ((vfPolys P).getD j ([], [])).1.length).flatMap fun kc =>
            let αc := (vfEdgeOffs P).getD j 0 + kc
            [false, true].flatMap fun bp =>
              [false, true].map fun bc =>
                let eP := rawCondReflectEdge (vfAllEdges P) αp bp
                let eC := rawCondReflectEdge (vfAllEdges P) αc bc
                let vP := rawEdgeVec eP
                let ivP := GaussianInt.I * vP
                let r0 := 4 * idx
                let r1 := 4 * idx + 1
                let r2 := 4 * idx + 2
                let r3 := 4 * idx + 3
                rawImp4Bits (vfVarRange P) (rawPEdgeVar P j αp) true (rawCEdgeVar P j αc) true
                  (rawTauVar P p) bp (rawTauVar P j) bc
                  (rawAndBits (rawDiffDotRowLinEqP P p ((r0, ivP), ((p, eP.1), ((j, eC.1), 0))))
                  (rawAndBits (rawDiffDotRowLinEqP P p ((r1, ivP), ((j, eC.1), ((p, eP.1), 0))))
                  (rawAndBits (rawDiffDotRowLinEqP P p ((r2, vP), ((j, eC.1), ((p, eP.1), -1))))
                              (rawDiffDotRowLinEqP P p ((r3, vP), ((p, eP.2), ((j, eC.2), -1)))))))) ++
      ((vfPRange P).flatMap fun pIdx =>
        let tp := (vfTriPairs P).getD pIdx ((0, 0), (0, 0))
        [false, true].flatMap fun owner =>
          [0, 1, 2].flatMap fun sideIdx =>
            [false, true].flatMap fun bi =>
              [false, true].map fun bj =>
                let Δi := rawCondReflectTri (vfPolys P) tp.1.1 tp.1.2 bi
                let Δj := rawCondReflectTri (vfPolys P) tp.2.1 tp.2.2 bj
                rawImp4Bits (vfVarRange P) (rawSideOwnerVar P pIdx) owner (rawSideIdxVar P pIdx sideIdx) true
                  (rawTauVar P tp.1.1) bi (rawTauVar P tp.2.1) bj
                  (rawBigAndBits ([0, 1, 2].map fun q =>
                    let r := 4 * (vfN P - 1) + 3 * pIdx + q
                    if !owner then
                      rawDiffDotRowLinEqP P tp.1.1
                        ((r, -GaussianInt.I * rawTriSideVec Δi sideIdx),
                          ((tp.2.1, vfRawTriVert Δj q), ((tp.1.1, vfRawTriVert Δi sideIdx), 0)))
                    else
                      rawDiffDotRowLinEqP P tp.2.1
                        ((r, -GaussianInt.I * rawTriSideVec Δj sideIdx),
                          ((tp.1.1, vfRawTriVert Δi q), ((tp.2.1, vfRawTriVert Δj sideIdx), 0)))))) ++
      (let d := vfD P
       let rLow := 4 * (vfN P - 1) + 3 * vfP P
       ((vfDRange P).map fun k =>
         rawSlotLinEqP P (rawABase P rLow k) [] (if k == d - 1 then 1 else 0)) ++
       ((vfNRange P).map fun m =>
         rawSlotLinEqP P (rawBBase P rLow m) [] 0)) ++
      (let d := vfD P
       let rHigh := 4 * (vfN P - 1) + 3 * vfP P + 1
       ((vfDRange P).map fun k =>
         rawSlotLinEqP P (rawABase P rHigh k) [] (if k == d - 1 then -1 else 0)) ++
       ((vfNRange P).map fun m =>
         if m == 0 then rawSlotLinEqP P (rawBBase P rHigh m) [(-1, rawZProdReBase P m m)] 0
         else rawSlotLinEqP P (rawBBase P rHigh m) [] 0)) ++
      ((vfERange P).flatMap fun α =>
        (vfERange P).flatMap fun β =>
          let iα := (vfOwners P).getD α 0
          let iβ := (vfOwners P).getD β 0
          [false, true].flatMap fun bα =>
            [false, true].flatMap fun bβ =>
              let eα := rawCondReflectEdge (vfAllEdges P) α bα
              let eβ := rawCondReflectEdge (vfAllEdges P) β bβ
              let vβ := rawEdgeVec eβ
              [0, 1, 2, 3, 4].flatMap fun tag =>
                [0, 1, 2].flatMap fun sFin =>
                  [0, 1].map fun q =>
                    let r := vfPolyRows P + 10 * (α * vfM P + β) + (2 * tag + q)
                    let p2b := if tag == 4 then eβ.2 else eβ.1
                    let tail : (ℕ × GaussianInt) × ((ℕ × GaussianInt) × ℤ) :=
                      if sFin == 1 then
                        if q == 0 then ((iα, eα.1), ((iβ, p2b), 0)) else ((iβ, p2b), ((iα, eα.1), 0))
                      else if sFin == 2 then ((iα, eα.1), ((iβ, p2b), -1))
                      else ((iβ, p2b), ((iα, eα.1), -1))
                    let body : List Bool :=
                      if tag == 0 then rawDiffDotRowConstsEqP P ((r, 1), tail)
                      else if tag == 1 then rawDiffDotRowConstsEqP P ((r, GaussianInt.I), tail)
                      else if tag == 2 then rawDiffDotRowLinEqP P iβ ((r, -GaussianInt.I * vβ), tail)
                      else rawDiffDotRowLinEqP P iβ ((r, vβ), tail)
                    rawImp3Bits (vfVarRange P) (rawTauVar P iα) bα (rawTauVar P iβ) bβ
                      (rawSignVar P tag α β sFin) true body) :=
  rfl

private lemma enc_contactFs_eq (N : NormalizedConnInstance) :
    ((List.finRange (N.n - 1)).flatMap fun idx =>
      let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
      (List.finRange N.numEdges).flatMap fun αp =>
        let p := ownerPiece N αp
        (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
          let αc := globalEdgeIdxC N j kc
          [false, true].flatMap fun bp =>
            [false, true].map fun bc =>
              let eP := condReflectEdge N αp bp
              let eC := condReflectEdge N αc bc
              let r0 : Fin (refinedNumRows N) := ⟨4 * idx.1, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r1 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 1, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r2 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 2, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r3 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 3, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              imp4 (pEdgeVar N j αp) true (cEdgeVar N j αc) true (tauVar N p) bp (tauVar N j) bc
                (.and (diffDotRowLinEq N r0 (GaussianInt.I * eP.vec) p p eP.a j eC.a 0)
                (.and (diffDotRowLinEq N r1 (GaussianInt.I * eP.vec) p j eC.a p eP.a 0)
                (.and (diffDotRowLinEq N r2 eP.vec p j eC.a p eP.a (-1))
                      (diffDotRowLinEq N r3 eP.vec p p eP.b j eC.b (-1)))))).map encQFFormula =
    (vfN1Range (rawParamsOf N)).flatMap fun idx =>
      let j := idx + 1
      (vfERange (rawParamsOf N)).flatMap fun αp =>
        let p := (vfOwners (rawParamsOf N)).getD αp 0
        (List.range ((vfPolys (rawParamsOf N)).getD j ([], [])).1.length).flatMap fun kc =>
          let αc := (vfEdgeOffs (rawParamsOf N)).getD j 0 + kc
          [false, true].flatMap fun bp =>
            [false, true].map fun bc =>
              let eP := rawCondReflectEdge (vfAllEdges (rawParamsOf N)) αp bp
              let eC := rawCondReflectEdge (vfAllEdges (rawParamsOf N)) αc bc
              let vP := rawEdgeVec eP
              let ivP := GaussianInt.I * vP
              let r0 := 4 * idx
              let r1 := 4 * idx + 1
              let r2 := 4 * idx + 2
              let r3 := 4 * idx + 3
              rawImp4Bits (vfVarRange (rawParamsOf N)) (rawPEdgeVar (rawParamsOf N) j αp) true
                (rawCEdgeVar (rawParamsOf N) j αc) true
                (rawTauVar (rawParamsOf N) p) bp (rawTauVar (rawParamsOf N) j) bc
                (rawAndBits (rawDiffDotRowLinEqP (rawParamsOf N) p ((r0, ivP), ((p, eP.1), ((j, eC.1), 0))))
                (rawAndBits (rawDiffDotRowLinEqP (rawParamsOf N) p ((r1, ivP), ((j, eC.1), ((p, eP.1), 0))))
                (rawAndBits (rawDiffDotRowLinEqP (rawParamsOf N) p ((r2, vP), ((j, eC.1), ((p, eP.1), -1))))
                            (rawDiffDotRowLinEqP (rawParamsOf N) p ((r3, vP), ((p, eP.2), ((j, eC.2), -1))))))) := by
  rw [vfN1Range_eq, vfERange_eq, vfVarRange_eq,
    ← vf_finRange_map_val (N.n - 1), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro idx _
  rw [← vf_finRange_map_val N.numEdges, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro αp _
  dsimp only [Function.comp_apply]
  let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
  rw [vfOwners_getD N αp, vfPolys_edges_len N j,
    ← vf_finRange_map_val (N.pieces j).edges.length, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro kc _
  rw [List.map_flatMap]
  apply List.flatMap_congr; intro bp _
  rw [List.map_map]
  apply List.map_congr_left; intro bc _
  dsimp only [Function.comp_apply]
  rw [vfGlobalEdgeIdxC_eq N j kc,
    rawCondReflectEdge_eq N αp bp, rawCondReflectEdge_eq N (globalEdgeIdxC N j kc) bc,
    rawEdgeVec_eq, encImp4_eq_raw,
    rawPEdgeVar_eq N j αp, rawCEdgeVar_eq N j (globalEdgeIdxC N j kc),
    rawTauVar_eq N (ownerPiece N αp), rawTauVar_eq N j,
    encAnd_eq_raw, encAnd_eq_raw, encAnd_eq_raw]
  simp only [vfIntEdgeToRaw]
  apply congrArg (rawImp4Bits (List.range (varCount N)) (pEdgeVar N j αp).1 true
    (cEdgeVar N j (globalEdgeIdxC N j kc)).1 true (tauVar N (ownerPiece N αp)).1 bp (tauVar N j).1 bc)
  refine congrArg₂ rawAndBits (encQFFormula_diffDotRowLinEq N _ _ _ _ _ _ _ _)
    (congrArg₂ rawAndBits (encQFFormula_diffDotRowLinEq N _ _ _ _ _ _ _ _)
      (congrArg₂ rawAndBits (encQFFormula_diffDotRowLinEq N _ _ _ _ _ _ _ _)
        (encQFFormula_diffDotRowLinEq N _ _ _ _ _ _ _ _)))

private lemma enc_sepFs_eq (N : NormalizedConnInstance) :
    ((List.finRange N.triPairs.length).flatMap fun pIdx =>
      let tp := N.triPairs.get pIdx
      [false, true].flatMap fun owner =>
        (List.finRange 3).flatMap fun sideIdx =>
          [false, true].flatMap fun bi =>
            [false, true].map fun bj =>
              let Δi := condReflectTri N tp.i tp.ti bi
              let Δj := condReflectTri N tp.j tp.tj bj
              imp4 (sideOwnerVar N pIdx) owner (sideIdxVar N pIdx sideIdx) true
                (tauVar N tp.i) bi (tauVar N tp.j) bj
                (vfBigAnd ((List.finRange 3).map fun q =>
                  let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
                    unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
                  if !owner then
                    diffDotRowLinEq N r (-GaussianInt.I * Δi.sideVec sideIdx) tp.i
                      tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
                  else
                    diffDotRowLinEq N r (-GaussianInt.I * Δj.sideVec sideIdx) tp.j
                      tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0))).map encQFFormula =
    (vfPRange (rawParamsOf N)).flatMap fun pIdx =>
      let tp := (vfTriPairs (rawParamsOf N)).getD pIdx ((0, 0), (0, 0))
      [false, true].flatMap fun owner =>
        [0, 1, 2].flatMap fun sideIdx =>
          [false, true].flatMap fun bi =>
            [false, true].map fun bj =>
              let Δi := rawCondReflectTri (vfPolys (rawParamsOf N)) tp.1.1 tp.1.2 bi
              let Δj := rawCondReflectTri (vfPolys (rawParamsOf N)) tp.2.1 tp.2.2 bj
              rawImp4Bits (vfVarRange (rawParamsOf N)) (rawSideOwnerVar (rawParamsOf N) pIdx) owner
                (rawSideIdxVar (rawParamsOf N) pIdx sideIdx) true
                (rawTauVar (rawParamsOf N) tp.1.1) bi (rawTauVar (rawParamsOf N) tp.2.1) bj
                (rawBigAndBits ([0, 1, 2].map fun q =>
                  let r := 4 * (vfN (rawParamsOf N) - 1) + 3 * pIdx + q
                  if !owner then
                    rawDiffDotRowLinEqP (rawParamsOf N) tp.1.1
                      ((r, -GaussianInt.I * rawTriSideVec Δi sideIdx),
                        ((tp.2.1, vfRawTriVert Δj q), ((tp.1.1, vfRawTriVert Δi sideIdx), 0)))
                  else
                    rawDiffDotRowLinEqP (rawParamsOf N) tp.2.1
                      ((r, -GaussianInt.I * rawTriSideVec Δj sideIdx),
                        ((tp.1.1, vfRawTriVert Δi q), ((tp.2.1, vfRawTriVert Δj sideIdx), 0))))) := by
  rw [vfPRange_eq, vfVarRange_eq, vfN_eq,
    ← vf_finRange_map_val N.triPairs.length, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro pIdx _
  dsimp only [Function.comp_apply]
  rw [vfTriPairs_getD N pIdx, List.map_flatMap]
  apply List.flatMap_congr; intro owner _
  rw [← finRange_three_map_val, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro sideIdx _
  rw [List.map_flatMap]
  apply List.flatMap_congr; intro bi _
  rw [List.map_map]
  apply List.map_congr_left; intro bj _
  dsimp only [Function.comp_apply]
  rw [rawCondReflectTri_eq N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi,
    rawCondReflectTri_eq N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj,
    encImp4_eq_raw, rawSideOwnerVar_eq N pIdx, rawSideIdxVar_eq N pIdx sideIdx,
    rawTauVar_eq N (N.triPairs.get pIdx).i, rawTauVar_eq N (N.triPairs.get pIdx).j,
    rawBigAndBits_eq_vfBigAnd]
  apply congrArg (rawImp4Bits (List.range (varCount N)) (sideOwnerVar N pIdx).1 owner
    (sideIdxVar N pIdx sideIdx).1 true (tauVar N (N.triPairs.get pIdx).i).1 bi
    (tauVar N (N.triPairs.get pIdx).j).1 bj)
  apply congrArg rawBigAndBits
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro q _
  dsimp only [Function.comp_apply]
  cases owner
  · simp only [Bool.not_false, ↓reduceIte]
    rw [rawTriSideVec_eq, vfRawTriVert_eq, vfRawTriVert_eq]
    exact encQFFormula_diffDotRowLinEq N ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
        unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
      (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).sideVec sideIdx)
      (N.triPairs.get pIdx).i (N.triPairs.get pIdx).j
      ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v q)
      (N.triPairs.get pIdx).i
      ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v sideIdx) 0
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [rawTriSideVec_eq, vfRawTriVert_eq, vfRawTriVert_eq]
    exact encQFFormula_diffDotRowLinEq N ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
        unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
      (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).sideVec sideIdx)
      (N.triPairs.get pIdx).j (N.triPairs.get pIdx).i
      ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v q)
      (N.triPairs.get pIdx).j
      ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v sideIdx) 0

private lemma signFs_tuple_eq (N : NormalizedConnInstance) (iα iβ : Fin N.n)
    (eα eβ : IntEdge) (tag : Fin 5) (sFin : Fin 3) (q : Fin 2) :
    (let p :=
      match tag with
      | ⟨4, _⟩ =>
        match fin3ToSign3 sFin with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, (0 : ℤ)) else (iβ, eβ.b, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.b, -1)
        | .neg  => (iβ, eβ.b, iα, eα.a, -1)
      | _ =>
        match fin3ToSign3 sFin with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, (0 : ℤ)) else (iβ, eβ.a, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.a, -1)
        | .neg  => (iβ, eβ.a, iα, eα.a, -1)
     ((p.1.1, p.2.1), ((p.2.2.1.1, p.2.2.2.1), p.2.2.2.2))) =
    (let eα' := vfIntEdgeToRaw eα
     let eβ' := vfIntEdgeToRaw eβ
     let p2b := if tag.1 == 4 then eβ'.2 else eβ'.1
     if sFin.1 == 1 then
       if q.1 == 0 then ((iα.1, eα'.1), ((iβ.1, p2b), (0 : ℤ)))
       else ((iβ.1, p2b), ((iα.1, eα'.1), 0))
     else if sFin.1 == 2 then ((iα.1, eα'.1), ((iβ.1, p2b), -1))
     else ((iβ.1, p2b), ((iα.1, eα'.1), -1))) := by
  fin_cases tag <;> fin_cases sFin <;> fin_cases q <;> rfl

private lemma signFs_body_eq (N : NormalizedConnInstance) (r : Fin (refinedNumRows N))
    (iβ : Fin N.n) (eβ : IntEdge)
    (j₁ : Fin N.n) (p₁ : GaussianInt) (j₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ)
    (tag : Fin 5) :
    encQFFormula (match tag with
      | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
      | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
      | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
      | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ) =
    (let tail : (ℕ × GaussianInt) × ((ℕ × GaussianInt) × ℤ) := ((j₁.1, p₁), ((j₂.1, p₂), cζ))
     if tag.1 == 0 then rawDiffDotRowConstsEqP (rawParamsOf N) ((r.1, 1), tail)
     else if tag.1 == 1 then rawDiffDotRowConstsEqP (rawParamsOf N) ((r.1, GaussianInt.I), tail)
     else if tag.1 == 2 then rawDiffDotRowLinEqP (rawParamsOf N) iβ.1 ((r.1, -GaussianInt.I * eβ.vec), tail)
     else rawDiffDotRowLinEqP (rawParamsOf N) iβ.1 ((r.1, eβ.vec), tail)) := by
  fin_cases tag
  · simp only [beq_iff_eq, ↓reduceIte]
    exact encQFFormula_diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
  · simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
    exact encQFFormula_diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
  · simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
    exact encQFFormula_diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
  · simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
    exact encQFFormula_diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
  · simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
    exact encQFFormula_diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ

private lemma enc_signFs_item_eq (N : NormalizedConnInstance)
    (α β : Fin N.numEdges) (bα bβ : Bool) (tag : Fin 5) (sFin : Fin 3) (q : Fin 2) :
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * tag.1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match tag with
      | ⟨4, _⟩ =>
        match s with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.b, -1)
        | .neg  => (iβ, eβ.b, iα, eα.a, -1)
      | _ =>
        match s with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.a, -1)
        | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    let body : QFFormula (varCount N) :=
      match tag with
      | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
      | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
      | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
      | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
    encQFFormula (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body) =
      rawImp3Bits (vfVarRange (rawParamsOf N))
        (rawTauVar (rawParamsOf N) ((vfOwners (rawParamsOf N)).getD α.1 0)) bα
        (rawTauVar (rawParamsOf N) ((vfOwners (rawParamsOf N)).getD β.1 0)) bβ
        (rawSignVar (rawParamsOf N) tag.1 α.1 β.1 sFin.1) true
        (let r' := vfPolyRows (rawParamsOf N) + 10 * (α.1 * vfM (rawParamsOf N) + β.1) + (2 * tag.1 + q.1)
         let eα' := rawCondReflectEdge (vfAllEdges (rawParamsOf N)) α.1 bα
         let eβ' := rawCondReflectEdge (vfAllEdges (rawParamsOf N)) β.1 bβ
         let vβ' := rawEdgeVec eβ'
         let iα' := (vfOwners (rawParamsOf N)).getD α.1 0
         let iβ' := (vfOwners (rawParamsOf N)).getD β.1 0
         let p2b := if tag.1 == 4 then eβ'.2 else eβ'.1
         let tail : (ℕ × GaussianInt) × ((ℕ × GaussianInt) × ℤ) :=
           if sFin.1 == 1 then
             if q.1 == 0 then ((iα', eα'.1), ((iβ', p2b), 0)) else ((iβ', p2b), ((iα', eα'.1), 0))
           else if sFin.1 == 2 then ((iα', eα'.1), ((iβ', p2b), -1))
           else ((iβ', p2b), ((iα', eα'.1), -1))
         if tag.1 == 0 then rawDiffDotRowConstsEqP (rawParamsOf N) ((r', 1), tail)
         else if tag.1 == 1 then rawDiffDotRowConstsEqP (rawParamsOf N) ((r', GaussianInt.I), tail)
         else if tag.1 == 2 then rawDiffDotRowLinEqP (rawParamsOf N) iβ' ((r', -GaussianInt.I * vβ'), tail)
         else rawDiffDotRowLinEqP (rawParamsOf N) iβ' ((r', vβ'), tail)) := by
  dsimp only
  rw [encImp3_eq_raw, vfVarRange_eq, vfOwners_getD N α, vfOwners_getD N β,
    rawTauVar_eq N (ownerPiece N α), rawTauVar_eq N (ownerPiece N β),
    rawSignVar_eq N tag α β sFin, vfPolyRows_eq, vfM_eq,
    rawCondReflectEdge_eq N α bα, rawCondReflectEdge_eq N β bβ, rawEdgeVec_eq]
  apply congrArg (rawImp3Bits (List.range (varCount N)) (tauVar N (ownerPiece N α)).1 bα
    (tauVar N (ownerPiece N β)).1 bβ (signVar N tag α β sFin).1 true)
  rw [signFs_body_eq, signFs_tuple_eq]

theorem enc_matrixRowsFs_eq_raw (N : NormalizedConnInstance) :
    (matrixRowsFs N).map encQFFormula = rawMatrixRowsFs (rawParamsOf N) := by
  unfold matrixRowsFs
  rw [rawMatrixRowsFs_unfold]
  simp only [List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (enc_contactFs_eq N) (enc_sepFs_eq N)) ?_) ?_) ?_
  · rw [vfDRange_eq, vfNRange_eq, vfN_eq, vfP_eq, vfD_eq]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [← vf_finRange_map_val (2 * N.n - 1), List.map_map, List.map_map]
      apply List.map_congr_left; intro k _
      have hc : (if k.1 = 2 * N.n - 1 - 1 then (1 : ℤ) else 0) =
          if k.1 == 2 * N.n - 1 - 1 then 1 else 0 := by simp only [beq_iff_eq]
      rw [Function.comp_apply, hc]
      exact encQFFormula_slotLinEq N _ _ (aSlot_val N _ k) [] [] List.Forall₂.nil _
    · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
      apply List.map_congr_left; intro m _
      exact encQFFormula_slotLinEq N _ _ (bSlot_val N _ m) [] [] List.Forall₂.nil 0
  · rw [vfDRange_eq, vfNRange_eq, vfN_eq, vfP_eq, vfD_eq]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [← vf_finRange_map_val (2 * N.n - 1), List.map_map, List.map_map]
      apply List.map_congr_left; intro k _
      have hc : (if k.1 = 2 * N.n - 1 - 1 then (-1 : ℤ) else 0) =
          if k.1 == 2 * N.n - 1 - 1 then -1 else 0 := by simp only [beq_iff_eq]
      rw [Function.comp_apply, hc]
      exact encQFFormula_slotLinEq N _ _ (aSlot_val N _ k) [] [] List.Forall₂.nil _
    · rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
      apply List.map_congr_left; intro m _
      dsimp only [Function.comp_apply]
      by_cases hm : m = ⟨0, N.hn⟩
      · have hm' : (m.1 == 0) = true := beq_iff_eq.mpr (congrArg Fin.val hm)
        rw [if_pos hm, if_pos hm']
        exact encQFFormula_slotLinEq N _ _ (bSlot_val N _ m) _ _
          (List.Forall₂.cons ⟨rfl, zProdReSlot_val N m m⟩ List.Forall₂.nil) 0
      · have hm' : (m.1 == 0) = false := beq_false_of_ne (fun he => hm (Fin.ext he))
        rw [if_neg hm, if_neg (by simp only [hm', Bool.false_eq_true, not_false_eq_true])]
        exact encQFFormula_slotLinEq N _ _ (bSlot_val N _ m) [] [] List.Forall₂.nil 0
  · rw [vfERange_eq, ← vf_finRange_map_val N.numEdges, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro α _
    rw [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro β _
    rw [List.map_flatMap]
    apply List.flatMap_congr; intro bα _
    rw [List.map_flatMap]
    apply List.flatMap_congr; intro bβ _
    rw [← finRange_five_map_val, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro tag _
    rw [← finRange_three_map_val, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro sFin _
    rw [← finRange_two_map_val, List.map_map, List.map_map]
    apply List.map_congr_left; intro q _
    exact enc_signFs_item_eq N α β bα bβ tag sFin q

/-! ## 7. `pairs` Encoding -/

theorem enc_variantNormPairs_eq_raw (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) :
    encFinFun encIntVec2 (variantNormToPLLETR allowRefl reqSimple N).pairs =
      encList encGaussianInt ((⟨1, 0⟩ : GaussianInt) :: (vfAllEdges (rawParamsOf N)).map rawEdgeVec) := by
  unfold encFinFun
  have hlist : List.ofFn (variantNormToPLLETR allowRefl reqSimple N).pairs =
      ⟨1, 0, Or.inl one_ne_zero⟩ :: N.allEdges.map IntEdge.toIntVec2 := by
    apply List.ext_getElem
    · simp [variantNormToPLLETR, Nat.add_comm]; rfl
    · intro i hi1 _
      simp only [variantNormToPLLETR, List.length_ofFn] at hi1
      cases i with
      | zero => simp [variantNormToPLLETR]
      | succ k => simp [variantNormToPLLETR, NormalizedConnInstance.edgeVec]
  rw [hlist, vfAllEdges_eq, List.map_map]
  have h1 := encList_map_eq (fun e : IntEdge => encGaussianInt e.vec) encIntVec2
    IntEdge.toIntVec2 (fun _ => rfl) N.allEdges
  have h2 := encList_map_eq (fun e : IntEdge => encGaussianInt e.vec) encGaussianInt
    (fun e => rawEdgeVec (vfIntEdgeToRaw e)) (fun _ => rfl) N.allEdges
  have htail := h1.symm.trans h2
  change true :: (encIntVec2 ⟨1, 0, Or.inl one_ne_zero⟩ ++
      encList encIntVec2 (N.allEdges.map IntEdge.toIntVec2)) =
    true :: (encGaussianInt ⟨1, 0⟩ ++
      encList encGaussianInt (N.allEdges.map (rawEdgeVec ∘ vfIntEdgeToRaw)))
  rw [htail]
  rfl

end ConnLean
