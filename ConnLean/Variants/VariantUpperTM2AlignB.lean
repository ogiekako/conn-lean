import ConnLean.Variants.VariantUpperTM2Align
import ConnLean.Variants.VariantUpperTM2FormB

/-!
# Bit-for-Bit Alignment of `certLinearFs`, `yTreeFs`, `ineqFs`, and `cycleFs`

Proves exact equality between `encQFFormula` mapped over the typed formula blocks
(`certLinearFs`, `yTreeFs`, `ineqFs`, `cycleFs`) in `VariantUpperFormula` and the raw
`PolyTM` builders (`rawCertLinearFs`, `rawYTreeFs`, `rawIneqFs`, `rawCycleFs`) evaluated at
`rawParamsOf N`.
-/

namespace ConnLean

/-! ## Section 0: Local List & Monomial Helpers -/

section Helpers

private lemma forall₂_finRange_map {α β : Type*} {R : α → β → Prop} (k : ℕ)
    (f : Fin k → α) (g : ℕ → β) (h : ∀ i : Fin k, R (f i) (g i.1)) :
    List.Forall₂ R ((List.finRange k).map f) (((List.finRange k).map Fin.val).map g) := by
  rw [vf_finRange_map_val]
  exact forall₂_finRange_range k f g h

private lemma map_finVal_filter {k : ℕ} (p : ℕ → Bool) :
    (List.range k).filter p = ((List.finRange k).filter (fun i : Fin k => p i.1)).map Fin.val := by
  rw [← vf_finRange_map_val k, List.filter_map]
  rfl

private lemma spToRaw_cons_smLinear_smConst {n : ℕ} (c₁ : ℤ) (v : Fin n) (c₂ : ℤ) :
    spToRaw [smLinear c₁ v, smConst c₂] =
      [rawSmLinearR (List.range n) c₁ v.1, rawSmConstR (List.range n) c₂] := by
  have h1 := spToRaw_smLinear (n := n) c₁ v
  have h2 := spToRaw_smConst (n := n) c₂
  simp only [spToRaw, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

private lemma spToRaw_cons_smLinear_smLinear {n : ℕ} (c₁ : ℤ) (v₁ : Fin n) (c₂ : ℤ) (v₂ : Fin n) :
    spToRaw [smLinear c₁ v₁, smLinear c₂ v₂] =
      [rawSmLinearR (List.range n) c₁ v₁.1, rawSmLinearR (List.range n) c₂ v₂.1] := by
  have h1 := spToRaw_smLinear (n := n) c₁ v₁
  have h2 := spToRaw_smLinear (n := n) c₂ v₂
  simp only [spToRaw, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

private lemma spToRaw_cons_smSq_smConst {n : ℕ} (c₁ : ℤ) (v : Fin n) (c₂ : ℤ) :
    spToRaw [smSq c₁ v, smConst c₂] =
      [rawSmSqR (List.range n) c₁ v.1, rawSmConstR (List.range n) c₂] := by
  have h1 := spToRaw_smSq (n := n) c₁ v
  have h2 := spToRaw_smConst (n := n) c₂
  simp only [spToRaw, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

private lemma rawAllEdges_normSq_cast_eq (N : NormalizedConnInstance) (α : Fin N.numEdges) :
    ((rawEdgeVec ((vfAllEdges (rawParamsOf N)).getD α.1 (0, 0))).normSq : ℤ) =
      ((N.edgeVec α).normSq : ℤ) := by
  rw [GaussianInt.normSq_cast_int]
  exact rawAllEdges_normSq_eq N α

end Helpers

/-! ## Section 1: `enc_certLinearFs_eq_raw` -/

theorem enc_certLinearFs_eq_raw (N : NormalizedConnInstance) :
    (certLinearFs N).map encQFFormula = rawCertLinearFs (rawParamsOf N) := by
  unfold certLinearFs rawCertLinearFs
  simp only [List.map_append]
  have hai : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange (2 * N.n - 1)).flatMap fun l =>
        (List.finRange (refinedNumRows N)).map fun r =>
          imp1 (selectIVar N k r) true
            (slotLinEq (one_le_variantIntWidth N) (aiSlot N k l) [(1, aSlot N r l)] 0)).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfDRange (rawParamsOf N)).flatMap fun l =>
          (vfRRange (rawParamsOf N)).map fun r =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawSelectIVar (rawParamsOf N) k r) true
              (rawSlotLinEqP (rawParamsOf N) (rawAIBase (rawParamsOf N) k l)
                [(1, rawABase (rawParamsOf N) r l)] 0)) := by
    rw [vfDRange_eq, vfRRange_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro l _
    rw [← vf_finRange_map_val (refinedNumRows N), List.map_map, List.map_map]
    apply List.map_congr_left; intro r _
    dsimp only [Function.comp_apply]
    rw [encImp1_eq_raw, vfVarRange_eq, rawSelectIVar_eq]
    congr 1
    exact encQFFormula_slotLinEq N (aiSlot N k l) (rawAIBase (rawParamsOf N) k.1 l.1) (aiSlot_val N k l)
      [(1, aSlot N r l)] [(1, rawABase (rawParamsOf N) r.1 l.1)]
      (List.Forall₂.cons ⟨rfl, aSlot_val N r l⟩ List.Forall₂.nil) 0
  have hbi : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange N.n).flatMap fun m =>
        (List.finRange (refinedNumRows N)).map fun r =>
          imp1 (selectIVar N k r) true
            (slotLinEq (one_le_variantIntWidth N) (biSlot N k m) [(1, bSlot N r m)] 0)).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfNRange (rawParamsOf N)).flatMap fun m =>
          (vfRRange (rawParamsOf N)).map fun r =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawSelectIVar (rawParamsOf N) k r) true
              (rawSlotLinEqP (rawParamsOf N) (rawBIBase (rawParamsOf N) k m)
                [(1, rawBBase (rawParamsOf N) r m)] 0)) := by
    rw [vfDRange_eq, vfNRange_eq, vfRRange_eq,
      ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [← vf_finRange_map_val N.n, List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro m _
    rw [← vf_finRange_map_val (refinedNumRows N), List.map_map, List.map_map]
    apply List.map_congr_left; intro r _
    dsimp only [Function.comp_apply]
    rw [encImp1_eq_raw, vfVarRange_eq, rawSelectIVar_eq]
    congr 1
    exact encQFFormula_slotLinEq N (biSlot N k m) (rawBIBase (rawParamsOf N) k.1 m.1) (biSlot_val N k m)
      [(1, bSlot N r m)] [(1, rawBBase (rawParamsOf N) r.1 m.1)]
      (List.Forall₂.cons ⟨rfl, bSlot_val N r m⟩ List.Forall₂.nil) 0
  have hdelta : ([intBounds (one_le_variantIntWidth N) 1
      ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) (deltaSlot N)]).map encQFFormula =
      [rawIntBoundsP (rawParamsOf N) 1 (vfDetBnd (rawParamsOf N)) (rawDeltaBase (rawParamsOf N))] := by
    simp only [List.map_singleton]
    rw [vfDetBnd_eq, encQFFormula_intBounds N 1 _ (deltaSlot N) (rawDeltaBase (rawParamsOf N)) (deltaSlot_val N)]
  have hcBnd : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange (2 * N.n - 1)).map fun l =>
        intBounds (one_le_variantIntWidth N)
          (-((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)))
          ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) (cSlot N k l)).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfDRange (rawParamsOf N)).map fun l =>
          rawIntBoundsP (rawParamsOf N) (-(vfDetBnd (rawParamsOf N))) (vfDetBnd (rawParamsOf N))
            (rawCBase (rawParamsOf N) k l)) := by
    rw [vfDRange_eq, vfDetBnd_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro l _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intBounds N _ _ (cSlot N k l) (rawCBase (rawParamsOf N) k.1 l.1) (cSlot_val N k l)
  have hcAi : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange (2 * N.n - 1)).map fun l =>
        let pairs := (List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l)
        if k = l then intSumMulEq (one_le_variantIntWidth N) pairs true (deltaSlot N)
        else
          .atom (.eqZero (polySum (pairs.map fun (sA, sB) =>
            polyMul (twoIntPoly (one_le_variantIntWidth N) sA)
              (twoIntPoly (one_le_variantIntWidth N) sB))))).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfDRange (rawParamsOf N)).map fun l =>
          let pairs := (vfDRange (rawParamsOf N)).map fun s =>
            (rawCBase (rawParamsOf N) k s, rawAIBase (rawParamsOf N) s l)
          if k == l then rawIntSumMulEqP (rawParamsOf N) pairs true (rawDeltaBase (rawParamsOf N))
          else
            rawAtomEqZeroBits (rawPolySum (pairs.map fun (sA, sB) =>
              rawPolyMulR (vfVarRange (rawParamsOf N))
                (rawTwoIntPolyP (rawParamsOf N) sA) (rawTwoIntPolyP (rawParamsOf N) sB)))) := by
    rw [vfDRange_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro l _
    dsimp only [Function.comp_apply]
    by_cases hkl : k = l
    · have hkl' : (k.1 == l.1) = true := beq_iff_eq.mpr (congrArg Fin.val hkl)
      rw [if_pos hkl, if_pos hkl']
      refine encQFFormula_intSumMulEq N _ _ ?_ true (deltaSlot N) (rawDeltaBase (rawParamsOf N))
        (deltaSlot_val N)
      exact forall₂_finRange_map (2 * N.n - 1)
        (fun s => (cSlot N k s, aiSlot N s l))
        (fun s => (rawCBase (rawParamsOf N) k.1 s, rawAIBase (rawParamsOf N) s l.1))
        (fun s => ⟨cSlot_val N k s, aiSlot_val N s l⟩)
    · have hkl' : (k.1 == l.1) = false := beq_false_of_ne (fun h => hkl (Fin.ext h))
      rw [if_neg hkl, if_neg (by simp [hkl'])]
      rw [encAtomEqZero_eq_raw, spToRaw_polySum, vfVarRange_eq]
      congr 1; congr 1
      rw [List.map_map, List.map_map, List.map_map, List.map_map]
      apply List.map_congr_left; intro s _
      dsimp only [Function.comp_apply]
      rw [spToRaw_polyMul, spToRaw_twoIntPoly N (cSlot N k s) _ (cSlot_val N k s),
        spToRaw_twoIntPoly N (aiSlot N s l) _ (aiSlot_val N s l)]
  have hcb : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange N.n).map fun m =>
        let pairs := (List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, biSlot N s m)
        intSumMulEq (one_le_variantIntWidth N) pairs true (cbSlot N k m)).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfNRange (rawParamsOf N)).map fun m =>
          let pairs := (vfDRange (rawParamsOf N)).map fun s =>
            (rawCBase (rawParamsOf N) k s, rawBIBase (rawParamsOf N) s m)
          rawIntSumMulEqP (rawParamsOf N) pairs true (rawCBBase (rawParamsOf N) k m)) := by
    rw [vfDRange_eq, vfNRange_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    refine encQFFormula_intSumMulEq N _ _ ?_ true (cbSlot N k m) (rawCBBase (rawParamsOf N) k.1 m.1)
      (cbSlot_val N k m)
    exact forall₂_finRange_map (2 * N.n - 1)
      (fun s => (cSlot N k s, biSlot N s m))
      (fun s => (rawCBase (rawParamsOf N) k.1 s, rawBIBase (rawParamsOf N) s m.1))
      (fun s => ⟨cSlot_val N k s, biSlot_val N s m⟩)
  have hx : (((List.finRange (2 * N.n - 1)).flatMap fun k =>
      (List.finRange N.n).map fun m =>
        intMulEq (one_le_variantIntWidth N) (cbSlot N k m) (otherNsSlot N m) (xSlot N k m)).map encQFFormula) =
      ((vfDRange (rawParamsOf N)).flatMap fun k =>
        (vfNRange (rawParamsOf N)).map fun m =>
          rawIntMulEqP (rawParamsOf N) (rawCBBase (rawParamsOf N) k m) (rawOtherNsBase (rawParamsOf N) m)
            (rawXBase (rawParamsOf N) k m)) := by
    rw [vfDRange_eq, vfNRange_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro k _
    rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intMulEq N _ _ _ _ _ _ (cbSlot_val N k m) (otherNsSlot_val N m) (xSlot_val N k m)
  have hdb : (((List.finRange (refinedNumRows N)).flatMap fun r =>
      (List.finRange N.n).map fun m =>
        intMulEq (one_le_variantIntWidth N) (deltaSlot N) (bSlot N r m) (dbSlot N r m)).map encQFFormula) =
      ((vfRRange (rawParamsOf N)).flatMap fun r =>
        (vfNRange (rawParamsOf N)).map fun m =>
          rawIntMulEqP (rawParamsOf N) (rawDeltaBase (rawParamsOf N)) (rawBBase (rawParamsOf N) r m)
            (rawDBBase (rawParamsOf N) r m)) := by
    rw [vfRRange_eq, vfNRange_eq, ← vf_finRange_map_val (refinedNumRows N), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro r _
    rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    exact encQFFormula_intMulEq N _ _ _ _ _ _ (deltaSlot_val N) (bSlot_val N r m) (dbSlot_val N r m)
  have hw : (((List.finRange (refinedNumRows N)).flatMap fun r =>
      (List.finRange N.n).map fun m =>
        let pairs := (List.finRange (2 * N.n - 1)).map fun k => (aSlot N r k, xSlot N k m)
        intSumMulSubProdEq (one_le_variantIntWidth N) pairs (dbSlot N r m) (otherNsSlot N m)
          (wSlot N r m)).map encQFFormula) =
      ((vfRRange (rawParamsOf N)).flatMap fun r =>
        (vfNRange (rawParamsOf N)).map fun m =>
          let pairs := (vfDRange (rawParamsOf N)).map fun k =>
            (rawABase (rawParamsOf N) r k, rawXBase (rawParamsOf N) k m)
          rawIntSumMulSubProdEqP (rawParamsOf N) pairs (rawDBBase (rawParamsOf N) r m)
            (rawOtherNsBase (rawParamsOf N) m) (rawWBase (rawParamsOf N) r m)) := by
    rw [vfRRange_eq, vfNRange_eq, vfDRange_eq,
      ← vf_finRange_map_val (refinedNumRows N), List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro r _
    rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro m _
    dsimp only [Function.comp_apply]
    refine encQFFormula_intSumMulSubProdEq N _ _ ?_ _ _ _ _ _ _
      (dbSlot_val N r m) (otherNsSlot_val N m) (wSlot_val N r m)
    exact forall₂_finRange_range (2 * N.n - 1)
      (fun k => (aSlot N r k, xSlot N k m))
      (fun k => (rawABase (rawParamsOf N) r.1 k, rawXBase (rawParamsOf N) k m.1))
      (fun k => ⟨aSlot_val N r k, xSlot_val N k m⟩)
  rw [hai, hbi, hdelta, hcBnd, hcAi, hcb, hx, hdb, hw]

/-! ## Section 2: `enc_yTreeFs_eq_raw` -/

private lemma yTree_nonRoot_k_eq_raw (N : NormalizedConnInstance) (m : Fin N.n) (k : Fin (N.n - 1)) :
    (let dFin : Fin N.n := ⟨k.1 + 1, by omega⟩
     let prefixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
       fun t => (List.finRange N.n).map fun p =>
         imp2 (depthVar N m dFin) true (parentVar N m p) true
           (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))
     let pEdgeFs := (List.finRange N.numEdges).map fun αp =>
       imp2 (depthVar N m dFin) true (pEdgeVar N m αp) true
         (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
           smConst (-((N.edgeVec αp).normSq : ℤ))]))
     let cEdgeFs := (List.finRange N.numEdges).map fun αc =>
       imp2 (depthVar N m dFin) true (cEdgeVar N m αc) true
         (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
           smConst (-((N.edgeVec αc).normSq : ℤ))]))
     let suffixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
       fun t => imp1 (depthVar N m dFin) true
         (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))
     prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs).map encQFFormula =
    (let dVal := k.1 + 1
     let prefixFs := ((vfTRange (rawParamsOf N)).filter fun t => decide (t < 2 * k.1)).flatMap fun t =>
       (vfNRange (rawParamsOf N)).map fun p =>
         rawImp2Bits (vfVarRange (rawParamsOf N)) (rawDepthVar (rawParamsOf N) m.1 dVal) true
           (rawParentVar (rawParamsOf N) m.1 p) true
           (rawAtomEqZeroBits [rawSmLinearR (vfVarRange (rawParamsOf N)) 1 (rawYVar (rawParamsOf N) m.1 t),
             rawSmLinearR (vfVarRange (rawParamsOf N)) (-1) (rawYVar (rawParamsOf N) p t)])
     let pEdgeFs := (vfERange (rawParamsOf N)).map fun αp =>
       let nsq : ℤ := ((rawEdgeVec ((vfAllEdges (rawParamsOf N)).getD αp (0, 0))).normSq : ℤ)
       rawImp2Bits (vfVarRange (rawParamsOf N)) (rawDepthVar (rawParamsOf N) m.1 dVal) true
         (rawPEdgeVar (rawParamsOf N) m.1 αp) true
         (rawAtomEqZeroBits [rawSmSqR (vfVarRange (rawParamsOf N)) 1 (rawYVar (rawParamsOf N) m.1 (2 * k.1)),
           rawSmConstR (vfVarRange (rawParamsOf N)) (-nsq)])
     let cEdgeFs := (vfERange (rawParamsOf N)).map fun αc =>
       let nsq : ℤ := ((rawEdgeVec ((vfAllEdges (rawParamsOf N)).getD αc (0, 0))).normSq : ℤ)
       rawImp2Bits (vfVarRange (rawParamsOf N)) (rawDepthVar (rawParamsOf N) m.1 dVal) true
         (rawCEdgeVar (rawParamsOf N) m.1 αc) true
         (rawAtomEqZeroBits [rawSmSqR (vfVarRange (rawParamsOf N)) 1 (rawYVar (rawParamsOf N) m.1 (2 * k.1 + 1)),
           rawSmConstR (vfVarRange (rawParamsOf N)) (-nsq)])
     let suffixFs := ((vfTRange (rawParamsOf N)).filter fun t => decide (2 * k.1 + 2 ≤ t)).map fun t =>
       rawImp1Bits (vfVarRange (rawParamsOf N)) (rawDepthVar (rawParamsOf N) m.1 dVal) true
         (rawAtomEqZeroBits [rawSmLinearR (vfVarRange (rawParamsOf N)) 1 (rawYVar (rawParamsOf N) m.1 t),
           rawSmConstR (vfVarRange (rawParamsOf N)) (-1)])
     prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs) := by
  dsimp only
  rw [List.map_append, List.map_append, List.map_append,
    vfTRange_eq, vfNRange_eq, vfERange_eq, vfVarRange_eq]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · rw [map_finVal_filter (k := 2 * (N.n - 1)) (fun t => decide (t < 2 * k.1)),
      List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro t _
    rw [← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro p _
    dsimp only [Function.comp_apply]
    rw [encImp2_eq_raw, rawDepthVar_eq N m ⟨k.1 + 1, by omega⟩, rawParentVar_eq N m p,
      encAtomEqZero_eq_raw, spToRaw_cons_smLinear_smLinear, rawYVar_eq N m t, rawYVar_eq N p t]
  · rw [← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
    apply List.map_congr_left; intro αp _
    dsimp only [Function.comp_apply]
    rw [encImp2_eq_raw, rawDepthVar_eq N m ⟨k.1 + 1, by omega⟩, rawPEdgeVar_eq N m αp,
      encAtomEqZero_eq_raw, spToRaw_cons_smSq_smConst,
      rawYVar_eq N m ⟨2 * k.1, by omega⟩, rawAllEdges_normSq_cast_eq N αp]
  · rw [← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
    apply List.map_congr_left; intro αc _
    dsimp only [Function.comp_apply]
    rw [encImp2_eq_raw, rawDepthVar_eq N m ⟨k.1 + 1, by omega⟩, rawCEdgeVar_eq N m αc,
      encAtomEqZero_eq_raw, spToRaw_cons_smSq_smConst,
      rawYVar_eq N m ⟨2 * k.1 + 1, by omega⟩, rawAllEdges_normSq_cast_eq N αc]
  · rw [map_finVal_filter (k := 2 * (N.n - 1)) (fun t => decide (2 * k.1 + 2 ≤ t)),
      List.map_map, List.map_map]
    apply List.map_congr_left; intro t _
    dsimp only [Function.comp_apply]
    rw [encImp1_eq_raw, rawDepthVar_eq N m ⟨k.1 + 1, by omega⟩,
      encAtomEqZero_eq_raw, spToRaw_cons_smLinear_smConst, rawYVar_eq N m t]

theorem enc_yTreeFs_eq_raw (N : NormalizedConnInstance) :
    (yTreeFs N).map encQFFormula = rawYTreeFs (rawParamsOf N) := by
  unfold yTreeFs rawYTreeFs
  rw [List.map_append, List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · rw [vfNRange_eq, vfTRange_eq, vfVarRange_eq, ← vf_finRange_map_val N.n, List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro m _
    rw [← vf_finRange_map_val (2 * (N.n - 1)), List.map_map, List.map_map]
    apply List.map_congr_left; intro t _
    dsimp only [Function.comp_apply]
    rw [encAtomGeZero_eq_raw, spToRaw_smLinear, rawYVar_eq]
  · rw [vfTRange_eq, vfVarRange_eq, ← vf_finRange_map_val (2 * (N.n - 1)), List.map_map, List.map_map]
    apply List.map_congr_left; intro t _
    dsimp only [Function.comp_apply]
    rw [encAtomEqZero_eq_raw, spToRaw_cons_smLinear_smConst, rawYVar_eq N ⟨0, N.hn⟩ t]
  · have hmRange : (vfNRange (rawParamsOf N)).filter (fun m => decide (m ≠ 0)) =
        ((List.finRange N.n).filter fun m => decide (m.1 ≠ 0)).map Fin.val := by
      rw [vfNRange_eq, map_finVal_filter]
    rw [hmRange, vfN1Range_eq, List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro m _
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [vfVarRange_eq]
      simp only [List.map_singleton, encVarEqBool_eq_raw, rawDepthVar_eq N m ⟨0, N.hn⟩]
    · rw [← vf_finRange_map_val (N.n - 1), List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro k _
      dsimp only [Function.comp_apply]
      exact yTree_nonRoot_k_eq_raw N m k

/-! ## Section 3: `enc_ineqFs_eq_raw` -/

theorem enc_ineqFs_eq_raw (N : NormalizedConnInstance) :
    (ineqFs N).map encQFFormula = rawIneqFs (rawParamsOf N) := by
  unfold ineqFs rawIneqFs
  rw [List.map_append]
  congr 1
  · rw [vfRRange_eq, ← vf_finRange_map_val (refinedNumRows N), List.map_map, List.map_map]
    apply List.map_congr_left; intro r _
    dsimp only [Function.comp_apply]
    rw [encAtomGeZero_eq_raw]
    congr 1
    have hbase : rawWBase (rawParamsOf N) r.1 0 =
        vfOff 32 (rawParamsOf N) + r.1 * vfN (rawParamsOf N) * vfW (rawParamsOf N) := by
      unfold rawWBase
      simp only [Nat.add_zero, Nat.mul_assoc]
    rw [← hbase]
    exact spToRaw_rowLenProdPoly N (wSlot N r) (rawWBase (rawParamsOf N) r.1 0) (wSlot_val_row N r)
  · simp only [List.map_singleton, List.singleton_inj]
    change rawAndBits (encQFFormula (.atom (.geZero (rowLenProdPoly N (xSlot N ⟨2 * N.n - 2, _⟩)))))
        (rawNotBits (encQFFormula (.atom (.eqZero (rowLenProdPoly N (xSlot N ⟨2 * N.n - 2, _⟩)))))) = _
    rw [encAtomGeZero_eq_raw, encAtomEqZero_eq_raw]
    have hbase : rawXBase (rawParamsOf N) (2 * N.n - 2) 0 =
        vfOff 30 (rawParamsOf N) + (vfD (rawParamsOf N) - 1) * vfN (rawParamsOf N) * vfW (rawParamsOf N) := by
      unfold rawXBase
      rw [vfD_eq]
      simp only [Nat.add_zero]
      have hd : 2 * N.n - 1 - 1 = 2 * N.n - 2 := by omega
      rw [hd]
    have hsp : spToRaw (rowLenProdPoly N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩)) =
        rawRowLenProdPolyP (rawParamsOf N)
          (vfOff 30 (rawParamsOf N) + (vfD (rawParamsOf N) - 1) * vfN (rawParamsOf N) * vfW (rawParamsOf N)) := by
      rw [← hbase]
      exact spToRaw_rowLenProdPoly N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩)
        (rawXBase (rawParamsOf N) (2 * N.n - 2) 0) (xSlot_val_row N ⟨2 * N.n - 2, by have := N.hn; omega⟩)
    rw [hsp]

/-! ## Section 4: `enc_cycleFs_eq_raw` -/

section CycleAlign

lemma enc_signIsF_eq_raw (N : NormalizedConnInstance) (tag : Fin 5) (α β : Fin N.numEdges) (s : Sign3) :
    encQFFormula (signIsF N tag α β s) = rawSignIsF (rawParamsOf N) tag.1 α.1 β.1 s.toFin3.1 := by
  unfold signIsF rawSignIsF
  rw [encVarEqBool_eq_raw, vfVarRange_eq, rawSignVar_eq]

lemma enc_samePtF_eq_raw (N : NormalizedConnInstance) (α γ : Fin N.numEdges) :
    encQFFormula (samePtF N α γ) = rawSamePtF (rawParamsOf N) α.1 γ.1 := by
  unfold samePtF rawSamePtF
  change rawAndBits (encQFFormula (signIsF N 0 α γ .zero)) (encQFFormula (signIsF N 1 α γ .zero)) = _
  rw [enc_signIsF_eq_raw, enc_signIsF_eq_raw]
  rfl

lemma enc_onEdgeF_eq_raw (N : NormalizedConnInstance) (α β : Fin N.numEdges) :
    encQFFormula (onEdgeF N α β) = rawOnEdgeF (rawParamsOf N) α.1 β.1 := by
  unfold onEdgeF rawOnEdgeF
  change rawAndBits (encQFFormula (signIsF N 2 α β .zero))
      (rawAndBits (rawNotBits (encQFFormula (signIsF N 3 α β .neg)))
        (rawNotBits (encQFFormula (signIsF N 4 α β .pos)))) = _
  rw [enc_signIsF_eq_raw, enc_signIsF_eq_raw, enc_signIsF_eq_raw]
  rfl

lemma enc_betweenF_eq_raw (N : NormalizedConnInstance) (α γ δ : Fin N.numEdges) :
    encQFFormula (betweenF N α γ δ) = rawBetweenF (rawParamsOf N) α.1 γ.1 δ.1 := by
  unfold betweenF rawBetweenF
  change rawOrBits
      (rawOrBits (rawAndBits (encQFFormula (signIsF N 0 α γ .neg)) (encQFFormula (signIsF N 0 γ δ .neg)))
                 (rawAndBits (encQFFormula (signIsF N 0 α γ .pos)) (encQFFormula (signIsF N 0 γ δ .pos))))
      (rawAndBits (rawAndBits (encQFFormula (signIsF N 0 α γ .zero)) (encQFFormula (signIsF N 0 γ δ .zero)))
        (rawOrBits (rawAndBits (encQFFormula (signIsF N 1 α γ .neg)) (encQFFormula (signIsF N 1 γ δ .neg)))
                   (rawAndBits (encQFFormula (signIsF N 1 α γ .pos)) (encQFFormula (signIsF N 1 γ δ .pos))))) = _
  simp only [enc_signIsF_eq_raw]
  rfl

lemma enc_onEdgeElemF_eq_raw (N : NormalizedConnInstance) (α δ β : Fin N.numEdges) :
    encQFFormula (onEdgeElemF N α δ β) = rawOnEdgeElemF (rawParamsOf N) α.1 δ.1 β.1 := by
  unfold onEdgeElemF rawOnEdgeElemF
  change rawAndBits (rawNotBits (encQFFormula (samePtF N α δ)))
      (rawAndBits (encQFFormula (onEdgeF N α β))
        (rawAndBits (encQFFormula (onEdgeF N δ β))
          (encQFFormula (vfBigAnd ((List.finRange N.numEdges).map fun γ =>
            .not (.and (onEdgeF N γ β) (betweenF N α γ δ))))))) = _
  rw [enc_samePtF_eq_raw, enc_onEdgeF_eq_raw, enc_onEdgeF_eq_raw, rawBigAndBits_eq_vfBigAnd]
  congr 1; congr 1; congr 1; congr 1
  rw [vfERange_eq, ← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
  apply List.map_congr_left; intro γ _
  dsimp only [Function.comp_apply]
  change rawNotBits (rawAndBits (encQFFormula (onEdgeF N γ β)) (encQFFormula (betweenF N α γ δ))) = _
  rw [enc_onEdgeF_eq_raw, enc_betweenF_eq_raw]

lemma enc_onPieceElemF_eq_raw (N : NormalizedConnInstance) (α δ : Fin N.numEdges) (i : Fin N.n) :
    encQFFormula (onPieceElemF N α δ i) = rawOnPieceElemF (rawParamsOf N) α.1 δ.1 i.1 := by
  unfold onPieceElemF rawOnPieceElemF
  rw [vfRawBigOrBits_eq_vfBigOr]
  congr 1
  rw [vfERange_eq, ← vf_finRange_map_val N.numEdges, List.filter_map, List.map_map, List.map_map]
  have hfilt : (List.finRange N.numEdges).filter (fun β => ownerPiece N β == i) =
      (List.finRange N.numEdges).filter ((fun β => (vfOwners (rawParamsOf N)).getD β 0 == i.1) ∘ Fin.val) := by
    apply List.filter_congr; intro β _
    dsimp only [Function.comp_apply]
    rw [vfOwners_getD N β]
    by_cases h : ownerPiece N β = i
    · have h1 : (ownerPiece N β == i) = true := beq_iff_eq.mpr h
      have h2 : ((ownerPiece N β).1 == i.1) = true := beq_iff_eq.mpr (congrArg Fin.val h)
      rw [h1, h2]
    · have h1 : (ownerPiece N β == i) = false := beq_false_of_ne h
      have h2 : ((ownerPiece N β).1 == i.1) = false := beq_false_of_ne (fun he => h (Fin.ext he))
      rw [h1, h2]
  rw [← hfilt]
  apply List.map_congr_left; intro β _
  dsimp only [Function.comp_apply]
  exact enc_onEdgeElemF_eq_raw N α δ β

lemma enc_exposedElemF_eq_raw (N : NormalizedConnInstance) (α δ : Fin N.numEdges) :
    encQFFormula (exposedElemF N α δ) = rawExposedElemF (rawParamsOf N) α.1 δ.1 := by
  unfold exposedElemF rawExposedElemF
  change rawAndBits
      (encQFFormula (vfBigOr ((List.finRange N.n).map fun i => onPieceElemF N α δ i)))
      (encQFFormula (vfBigAnd ((List.finRange N.n).flatMap fun i₁ =>
        ((List.finRange N.n).filter fun i₂ => decide (i₁.1 < i₂.1)).map fun i₂ =>
          .not (.and (onPieceElemF N α δ i₁) (onPieceElemF N α δ i₂))))) = _
  rw [vfRawBigOrBits_eq_vfBigOr, rawBigAndBits_eq_vfBigAnd]
  congr 1
  · congr 1
    rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left; intro i _
    exact enc_onPieceElemF_eq_raw N α δ i
  · congr 1
    rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr; intro i₁ _
    rw [List.filter_map, List.map_map, List.map_map]
    apply List.map_congr_left; intro i₂ _
    dsimp only [Function.comp_apply]
    change rawNotBits (rawAndBits (encQFFormula (onPieceElemF N α δ i₁))
        (encQFFormula (onPieceElemF N α δ i₂))) = _
    rw [enc_onPieceElemF_eq_raw, enc_onPieceElemF_eq_raw]

theorem enc_cycleFs_eq_raw (reqSimple : Bool) (N : NormalizedConnInstance) :
    (cycleFs reqSimple N).map encQFFormula = rawCycleFs reqSimple (rawParamsOf N) := by
  cases reqSimple with
  | false => rfl
  | true =>
    unfold cycleFs rawCycleFs
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_append]
    have hlenMin : (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (ℓ.1 < 3)).map fun ℓ =>
        varEqBool (cycLenVar N ℓ) false).map encQFFormula =
        (((vfE1Range (rawParamsOf N)).filter fun ℓ => decide (ℓ < 3)).map fun ℓ =>
          rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycLenVar (rawParamsOf N) ℓ) false) := by
      rw [vfE1Range_eq, vfVarRange_eq,
        map_finVal_filter (k := N.numEdges + 1) (fun ℓ => decide (ℓ < 3)), List.map_map, List.map_map]
      apply List.map_congr_left; intro ℓ _
      dsimp only [Function.comp_apply]
      rw [encVarEqBool_eq_raw, rawCycLenVar_eq]
    have hprefFwd : ((List.finRange N.numEdges).map fun k =>
        imp1 (inCycPrefixVar N k) true
          (vfBigOr (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
            varEqBool (cycLenVar N ℓ) true))).map encQFFormula =
        ((vfERange (rawParamsOf N)).map fun k =>
          rawImp1Bits (vfVarRange (rawParamsOf N)) (rawInCycPrefixVar (rawParamsOf N) k) true
            (vfRawBigOrBits (((vfE1Range (rawParamsOf N)).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
              rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycLenVar (rawParamsOf N) ℓ) true))) := by
      rw [vfERange_eq, vfE1Range_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges, List.map_map, List.map_map]
      apply List.map_congr_left; intro k _
      dsimp only [Function.comp_apply]
      rw [encImp1_eq_raw, rawInCycPrefixVar_eq, vfRawBigOrBits_eq_vfBigOr]
      congr 1; congr 1
      rw [map_finVal_filter (k := N.numEdges + 1) (fun ℓ => decide (k.1 < ℓ)), List.map_map, List.map_map]
      apply List.map_congr_left; intro ℓ _
      dsimp only [Function.comp_apply]
      rw [encVarEqBool_eq_raw, rawCycLenVar_eq]
    have hprefBwd : ((List.finRange N.numEdges).flatMap fun k =>
        ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
          imp1 (cycLenVar N ℓ) true (varEqBool (inCycPrefixVar N k) true)).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun k =>
          ((vfE1Range (rawParamsOf N)).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawCycLenVar (rawParamsOf N) ℓ) true
              (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawInCycPrefixVar (rawParamsOf N) k) true)) := by
      rw [vfERange_eq, vfE1Range_eq, vfVarRange_eq,
        ← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro k _
      rw [map_finVal_filter (k := N.numEdges + 1) (fun ℓ => decide (k.1 < ℓ)), List.map_map, List.map_map]
      apply List.map_congr_left; intro ℓ _
      dsimp only [Function.comp_apply]
      rw [encImp1_eq_raw, rawCycLenVar_eq, encVarEqBool_eq_raw, rawInCycPrefixVar_eq]
    have hdistinct : ((List.finRange N.numEdges).flatMap fun k₁ =>
        ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1)).flatMap fun k₂ =>
          (List.finRange N.numEdges).flatMap fun γ₁ =>
            (List.finRange N.numEdges).map fun γ₂ =>
              imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
                (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂))).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun k₁ =>
          ((vfERange (rawParamsOf N)).filter fun k₂ => decide (k₁ ≠ k₂)).flatMap fun k₂ =>
            (vfERange (rawParamsOf N)).flatMap fun γ₁ =>
              (vfERange (rawParamsOf N)).map fun γ₂ =>
                rawImp4Bits (vfVarRange (rawParamsOf N)) (rawInCycPrefixVar (rawParamsOf N) k₁) true
                  (rawInCycPrefixVar (rawParamsOf N) k₂) true (rawCycVar (rawParamsOf N) k₁ γ₁) true
                  (rawCycVar (rawParamsOf N) k₂ γ₂) true
                  (rawNotBits (rawSamePtF (rawParamsOf N) γ₁ γ₂))) := by
      rw [vfERange_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro k₁ _
      rw [List.filter_map, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro k₂ _
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro γ₁ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro γ₂ _
      dsimp only [Function.comp_apply]
      rw [encImp4_eq_raw, rawInCycPrefixVar_eq, rawInCycPrefixVar_eq, rawCycVar_eq, rawCycVar_eq]
      change rawImp4Bits _ _ _ _ _ _ _ _ _ (rawNotBits (encQFFormula (samePtF N γ₁ γ₂))) = _
      rw [enc_samePtF_eq_raw]
    have hexpIff : ((List.finRange N.numEdges).flatMap fun α =>
        (List.finRange N.numEdges).flatMap fun δ =>
          [ imp1 (expVar N α δ) true (exposedElemF N α δ),
            .or (.not (exposedElemF N α δ)) (varEqBool (expVar N α δ) true) ]).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun α =>
          (vfERange (rawParamsOf N)).flatMap fun δ =>
            [ rawImp1Bits (vfVarRange (rawParamsOf N)) (rawExpVar (rawParamsOf N) α δ) true
                (rawExposedElemF (rawParamsOf N) α δ),
              rawOrBits (rawNotBits (rawExposedElemF (rawParamsOf N) α δ))
                (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawExpVar (rawParamsOf N) α δ) true) ]) := by
      rw [vfERange_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro α _
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro δ _
      simp only [List.map_cons, List.map_nil, encImp1_eq_raw, rawExpVar_eq, enc_exposedElemF_eq_raw,
        List.cons.injEq, and_true, true_and]
      change rawOrBits (rawNotBits (encQFFormula (exposedElemF N α δ)))
          (encQFFormula (varEqBool (expVar N α δ) true)) = _
      rw [enc_exposedElemF_eq_raw, encVarEqBool_eq_raw]
    have hadjFwd : ((List.finRange N.numEdges).flatMap fun γ₁ =>
        (List.finRange N.numEdges).map fun γ₂ =>
          imp1 (cycAdjVar N γ₁ γ₂) true
            (vfBigOr (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
              ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  .and (varEqBool (cycLenVar N ℓ) true)
                    (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
                else .const false))).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun γ₁ =>
          (vfERange (rawParamsOf N)).map fun γ₂ =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawCycAdjVar (rawParamsOf N) γ₁ γ₂) true
              (vfRawBigOrBits (((vfE1Range (rawParamsOf N)).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
                ((vfERange (rawParamsOf N)).filter fun k => decide (k < ℓ)).map fun k =>
                  if 0 < ℓ then
                    let kNext := (k + 1) % ℓ
                    rawAndBits (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycLenVar (rawParamsOf N) ℓ) true)
                      (rawAndBits (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycVar (rawParamsOf N) k γ₁) true)
                        (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycVar (rawParamsOf N) kNext γ₂) true))
                  else rawConstBits false))) := by
      rw [vfERange_eq, vfE1Range_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges,
        List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro γ₁ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro γ₂ _
      dsimp only [Function.comp_apply]
      rw [encImp1_eq_raw, rawCycAdjVar_eq, vfRawBigOrBits_eq_vfBigOr]
      congr 1; congr 1
      rw [map_finVal_filter (k := N.numEdges + 1) (fun ℓ => decide (3 ≤ ℓ)),
        List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro ℓ _
      rw [List.filter_map, List.map_map, List.map_map]
      apply List.map_congr_left; intro k _
      dsimp only [Function.comp_apply]
      by_cases hL0 : 0 < ℓ.1
      · rw [dif_pos hL0, if_pos hL0]
        change rawAndBits (encQFFormula (varEqBool (cycLenVar N ℓ) true))
            (rawAndBits (encQFFormula (varEqBool (cycVar N k γ₁) true))
              (encQFFormula (varEqBool (cycVar N ⟨(k.1 + 1) % ℓ.1, _⟩ γ₂) true))) = _
        rw [encVarEqBool_eq_raw, encVarEqBool_eq_raw, encVarEqBool_eq_raw,
          ← rawCycLenVar_eq N ℓ, ← rawCycVar_eq N k γ₁,
          ← rawCycVar_eq N ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩ γ₂]
      · rw [dif_neg hL0, if_neg hL0]
        rfl
    have hadjBwd : (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
        ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).flatMap fun k =>
          (List.finRange N.numEdges).flatMap fun γ₁ =>
            (List.finRange N.numEdges).map fun γ₂ =>
              if hL0 : 0 < ℓ.1 then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                  (varEqBool (cycAdjVar N γ₁ γ₂) true)
              else .const true).map encQFFormula =
        (((vfE1Range (rawParamsOf N)).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
          ((vfERange (rawParamsOf N)).filter fun k => decide (k < ℓ)).flatMap fun k =>
            (vfERange (rawParamsOf N)).flatMap fun γ₁ =>
              (vfERange (rawParamsOf N)).map fun γ₂ =>
                if 0 < ℓ then
                  let kNext := (k + 1) % ℓ
                  rawImp3Bits (vfVarRange (rawParamsOf N)) (rawCycLenVar (rawParamsOf N) ℓ) true
                    (rawCycVar (rawParamsOf N) k γ₁) true (rawCycVar (rawParamsOf N) kNext γ₂) true
                    (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycAdjVar (rawParamsOf N) γ₁ γ₂) true)
                else rawConstBits true) := by
      rw [vfE1Range_eq, vfERange_eq, vfVarRange_eq,
        map_finVal_filter (k := N.numEdges + 1) (fun ℓ => decide (3 ≤ ℓ)),
        List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro ℓ _
      rw [map_finVal_filter (k := N.numEdges) (fun k => decide (k < ℓ.1)),
        List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro k _
      rw [← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro γ₁ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro γ₂ _
      dsimp only [Function.comp_apply]
      by_cases hL0 : 0 < ℓ.1
      · rw [dif_pos hL0, if_pos hL0, encImp3_eq_raw, encVarEqBool_eq_raw,
          ← rawCycLenVar_eq N ℓ, ← rawCycVar_eq N k γ₁,
          ← rawCycVar_eq N ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩ γ₂,
          ← rawCycAdjVar_eq N γ₁ γ₂]
      · rw [dif_neg hL0, if_neg hL0]
        rfl
    have hadjExp : ((List.finRange N.numEdges).flatMap fun γ₁ =>
        (List.finRange N.numEdges).map fun γ₂ =>
          imp1 (cycAdjVar N γ₁ γ₂) true (varEqBool (expVar N γ₁ γ₂) true)).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun γ₁ =>
          (vfERange (rawParamsOf N)).map fun γ₂ =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawCycAdjVar (rawParamsOf N) γ₁ γ₂) true
              (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawExpVar (rawParamsOf N) γ₁ γ₂) true)) := by
      rw [vfERange_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro γ₁ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro γ₂ _
      dsimp only [Function.comp_apply]
      rw [encImp1_eq_raw, encVarEqBool_eq_raw, rawCycAdjVar_eq, rawExpVar_eq]
    have hcov : ((List.finRange N.numEdges).flatMap fun α =>
        (List.finRange N.numEdges).map fun δ =>
          imp1 (expVar N α δ) true
            (vfBigOr ((List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                .and (varEqBool (cycAdjVar N γ₁ γ₂) true)
                  (.or (.and (samePtF N α γ₁) (samePtF N δ γ₂))
                       (.and (samePtF N δ γ₁) (samePtF N α γ₂)))))).map encQFFormula =
        ((vfERange (rawParamsOf N)).flatMap fun α =>
          (vfERange (rawParamsOf N)).map fun δ =>
            rawImp1Bits (vfVarRange (rawParamsOf N)) (rawExpVar (rawParamsOf N) α δ) true
              (vfRawBigOrBits ((vfERange (rawParamsOf N)).flatMap fun γ₁ =>
                (vfERange (rawParamsOf N)).map fun γ₂ =>
                  rawAndBits (rawVarEqBool (vfVarRange (rawParamsOf N)) (rawCycAdjVar (rawParamsOf N) γ₁ γ₂) true)
                    (rawOrBits (rawAndBits (rawSamePtF (rawParamsOf N) α γ₁) (rawSamePtF (rawParamsOf N) δ γ₂))
                               (rawAndBits (rawSamePtF (rawParamsOf N) δ γ₁) (rawSamePtF (rawParamsOf N) α γ₂)))))) := by
      rw [vfERange_eq, vfVarRange_eq, ← vf_finRange_map_val N.numEdges, List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro α _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro δ _
      dsimp only [Function.comp_apply]
      rw [encImp1_eq_raw, rawExpVar_eq, vfRawBigOrBits_eq_vfBigOr]
      congr 1; congr 1
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro γ₁ _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro γ₂ _
      dsimp only [Function.comp_apply]
      change rawAndBits (encQFFormula (varEqBool (cycAdjVar N γ₁ γ₂) true))
          (rawOrBits
            (rawAndBits (encQFFormula (samePtF N α γ₁)) (encQFFormula (samePtF N δ γ₂)))
            (rawAndBits (encQFFormula (samePtF N δ γ₁)) (encQFFormula (samePtF N α γ₂)))) = _
      rw [encVarEqBool_eq_raw, rawCycAdjVar_eq,
        enc_samePtF_eq_raw, enc_samePtF_eq_raw, enc_samePtF_eq_raw, enc_samePtF_eq_raw]
    rw [hlenMin, hprefFwd, hprefBwd, hdistinct, hexpIff, hadjFwd, hadjBwd, hadjExp, hcov]

end CycleAlign

end ConnLean
