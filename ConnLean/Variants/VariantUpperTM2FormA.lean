import ConnLean.Variants.VariantUpperTM2Base

/-!
# Polynomial-Time `TM2` Builders for Variant Upper-Bound Formula Components (Part A)

Defines the raw `List (List Bool)` formula-list builders matching
`boolSignFs`, `reflFs`, `oneHotFs`, `treeFs`, `zFs`, and `matrixRowsFs`
in `VariantUpperFormula.lean`, together with their `PolyTM` witnesses.
-/

namespace ConnLean

section Helpers

private lemma vf_map {α β γ : Type} {ea : α → List Bool} {encA : β → List Bool} {encB : γ → List Bool}
    (hA : HasPolySplitter encA) {xs : α → List β} {f : α × β → γ}
    (hxs : PolyTM ea (encList encA) xs)
    (hf : PolyTM (encProd ea encA) encB f) :
    PolyTM ea (encList encB) (fun a => (xs a).map (fun b => f (a, b))) := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id ea) hxs)
    (PolyTM.listMap hA (f := fun a b => f (a, b)) (PolyTM.of_eq (fun _ => rfl) hf))
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma vf_flatMap {α β γ : Type} {ea : α → List Bool} {encA : β → List Bool} {encB : γ → List Bool}
    (hA : HasPolySplitter encA) {xs : α → List β} {f : α × β → List γ}
    (hxs : PolyTM ea (encList encA) xs)
    (hf : PolyTM (encProd ea encA) (encList encB) f) :
    PolyTM ea (encList encB) (fun a => (xs a).flatMap (fun b => f (a, b))) := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id ea) hxs)
    (PolyTM.listFlatMap hA (f := fun a b => f (a, b)) (PolyTM.of_eq (fun _ => rfl) hf))
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma vf_filter {α β : Type} {ea : α → List Bool} {encA : β → List Bool}
    (hA : HasPolySplitter encA) {xs : α → List β} {pred : α × β → Bool}
    (hxs : PolyTM ea (encList encA) xs)
    (hp : PolyTM (encProd ea encA) encBool pred) :
    PolyTM ea (encList encA) (fun a => (xs a).filter (fun b => pred (a, b))) := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id ea) hxs)
    (PolyTM.listFilter hA (pred := fun a b => pred (a, b)) (PolyTM.of_eq (fun _ => rfl) hp))
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma vf_append {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → List β} (hf : PolyTM ea (encList eb) f) (hg : PolyTM ea (encList eb) g) :
    PolyTM ea (encList eb) (fun x => f x ++ g x) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf hg (PolyTM.listAppend eb))

private lemma vf_list1 {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (hf : PolyTM ea eb f) :
    PolyTM ea (encList eb) (fun x => [f x]) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf (PolyTM.listNil ea eb) (PolyTM.listCons eb))

private lemma vf_list2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} (hf : PolyTM ea eb f) (hg : PolyTM ea eb g) :
    PolyTM ea (encList eb) (fun x => [f x, g x]) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hf (PolyTM.comp₂ hg (PolyTM.listNil ea eb) (PolyTM.listCons eb)) (PolyTM.listCons eb))

private lemma vf_natAdd {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x + g x) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf hg PolyTM.natAdd)

private lemma vf_getD_nat {α : Type} {ea : α → List Bool} {xs : α → List ℕ} {i : α → ℕ}
    (hxs : PolyTM ea (encList encNat) xs) (hi : PolyTM ea encNat i) :
    PolyTM ea encNat (fun x => (xs x).getD (i x) 0) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hxs hi (PolyTM.listGetD splitEncNat 0))

private lemma rawPieceEdgeRange_polyTM {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} {fj : α → ℕ}
    (hP : PolyTM ea encRawVFParams fP) (hj : PolyTM ea encNat fj) :
    PolyTM ea (encList encNat) (fun x => List.range ((vfPolys (fP x)).getD (fj x) ([], [])).1.length) := by
  have hpoly := PolyTM.comp₂ (PolyTM.comp hP vfPolys_polyTM) hj
    (PolyTM.listGetD splitEncRawNormPoly ([], []))
  have hlen : PolyTM ea encNat (fun x => ((vfPolys (fP x)).getD (fj x) ([], [])).1.length) :=
    PolyTM.comp (PolyTM.comp hpoly vf_polyEdges) (PolyTM.listLen splitEncRawIntEdge)
  obtain ⟨QP, hQP⟩ := PolyTM.output_poly hP
  refine PolyTM.listRange hlen QP (fun x => ?_)
  have hbound : ∀ (polys : List RawNormPoly) (idx : ℕ),
      (polys.getD idx ([], [])).1.length ≤ (encList encRawNormPoly polys).length := fun polys idx => by
    by_cases h : idx < polys.length
    · rw [List.getD_eq_getElem _ _ h]
      have h1 := encList_length_ge encRawIntEdge (polys[idx]'h).1
      have h2 : (encList encRawIntEdge (polys[idx]'h).1).length ≤ (encRawNormPoly (polys[idx]'h)).length := by
        unfold encRawNormPoly; rw [List.length_append]; omega
      have h3 := encA_le_encList encRawNormPoly (List.getElem_mem h)
      omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp
  have hpol : (encList encRawNormPoly (vfPolys (fP x))).length ≤ (encRawVFParams (fP x)).length := by
    have h1 : (encList encRawNormPoly (vfPolys (fP x))).length ≤
        (encRawVFTables1 (fP x).2.1.1).length :=
      le_trans (left_le_encProd_length _ _ _) (left_le_encProd_length _ _ _)
    have h2 : (encRawVFTables1 (fP x).2.1.1).length ≤ (encRawVFParams (fP x)).length :=
      le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _)
        (right_le_encProd_length _ _ _))
    omega
  exact le_trans (hbound (vfPolys (fP x)) (fj x)) (le_trans hpol (hQP x))

private lemma rawNonZeroNRange_polyTM :
    PolyTM encRawVFParams (encList encNat)
      (fun P => (vfNRange P).filter fun j => decide (j ≠ 0)) := by
  have hpred : PolyTM (encProd encRawVFParams encNat) encBool (fun t => !(t.2 == 0)) :=
    PolyTM.comp (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq) PolyTM.bnot
  have h := vf_filter splitEncNat vfNRange_polyTM hpred
  refine PolyTM.of_eq (fun P => ?_) h
  congr 1; funext j; cases j <;> rfl

end Helpers

/-! ## 1. `rawBoolSignFs` -/

def rawBoolSignFs (P : RawVFParams) : List (List Bool) :=
  (vfBoolRange P).map fun v =>
    rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 v, rawSmConstR (vfVarRange P) (-1)]

lemma rawBoolSignFs_polyTM : PolyTM encRawVFParams (encList encBits) rawBoolSignFs := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hv : PolyTM E encNat Prod.snd := PolyTM.snd
  have hvr := PolyTM.comp hP vfVarRange_polyTM
  have hm1 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair (PolyTM.const E encInt 1) hv)) rawSmSqR_polyTM
  have hm2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.const E encInt (-1))) rawSmConstR_polyTM
  have hstep := PolyTM.comp (vf_list2 hm1 hm2) rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat vfBoolRange_polyTM hstep)

/-! ## 2. `rawReflFs` -/

def rawReflFs (allowRefl : Bool) (P : RawVFParams) : List (List Bool) :=
  if allowRefl then []
  else (vfNRange P).map fun i => rawVarEqBool (vfVarRange P) (rawTauVar P i) false

lemma rawReflFs_polyTM (allowRefl : Bool) :
    PolyTM encRawVFParams (encList encBits) (rawReflFs allowRefl) := by
  cases allowRefl
  · let E := encProd encRawVFParams encNat
    have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
    have hvar := PolyTM.comp (PolyTM.pair hP PolyTM.snd) (vfOff_add1_polyTM 0)
    have hstep := PolyTM.comp
      (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM) (PolyTM.pair hvar (PolyTM.const E encBool false)))
      rawVarEqBool_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat vfNRange_polyTM hstep)
  · exact PolyTM.of_eq (fun _ => rfl) (PolyTM.listNil encRawVFParams encBits)

/-! ## 3. `rawOneHotFs` -/

def rawOneHotFs (P : RawVFParams) : List (List Bool) :=
  let parentOH := (vfNRange P).map fun j =>
    rawOneHotBits (vfVarRange P) ((vfNRange P).map (rawParentVar P j))
  let depthOH := (vfNRange P).map fun j =>
    rawOneHotBits (vfVarRange P) ((vfNRange P).map (rawDepthVar P j))
  let pEdgeOH := (vfNRange P).map fun j =>
    rawOneHotBits (vfVarRange P) ((vfERange P).map (rawPEdgeVar P j))
  let cEdgeOH := (vfNRange P).map fun j =>
    rawOneHotBits (vfVarRange P) ((vfERange P).map (rawCEdgeVar P j))
  let sideOH := (vfPRange P).map fun pIdx =>
    rawOneHotBits (vfVarRange P) ([0, 1, 2].map (rawSideIdxVar P pIdx))
  let signOH := [0, 1, 2, 3, 4].flatMap fun tag =>
    (vfERange P).flatMap fun α =>
      (vfERange P).map fun β =>
        rawOneHotBits (vfVarRange P) ([0, 1, 2].map (rawSignVar P tag α β))
  let selIOH := (vfDRange P).map fun k =>
    rawOneHotBits (vfVarRange P) ((vfRRange P).map (rawSelectIVar P k))
  let cycLenOH := [rawOneHotBits (vfVarRange P) ((vfE1Range P).map (rawCycLenVar P))]
  let cycOH := (vfERange P).map fun k =>
    rawOneHotBits (vfVarRange P) ((vfERange P).map (rawCycVar P k))
  parentOH ++ depthOH ++ pEdgeOH ++ cEdgeOH ++ sideOH ++ signOH ++ selIOH ++ cycLenOH ++ cycOH

private lemma rawOneHot2_polyTM (b : ℕ) {stride : RawVFParams → ℕ}
    (hs : PolyTM encRawVFParams encNat stride)
    {outerRange innerRange : RawVFParams → List ℕ}
    (ho : PolyTM encRawVFParams (encList encNat) outerRange)
    (hi : PolyTM encRawVFParams (encList encNat) innerRange) :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      (outerRange P).map fun j =>
        rawOneHotBits (vfVarRange P) ((innerRange P).map fun k => vfOff b P + (j * stride P + k))) := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hj : PolyTM E encNat Prod.snd := PolyTM.snd
  have hvar := PolyTM.comp
    (PolyTM.pair (PolyTM.comp PolyTM.fst hP) (PolyTM.pair (PolyTM.comp PolyTM.fst hj) PolyTM.snd))
    (vfOff_add2_polyTM b hs)
  have hvars := vf_map splitEncNat (PolyTM.comp hP hi) hvar
  have hstep := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM) hvars) rawOneHotBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat ho hstep)

lemma rawOneHotFs_polyTM : PolyTM encRawVFParams (encList encBits) rawOneHotFs := by
  have hParent := rawOneHot2_polyTM 1 vfN_polyTM vfNRange_polyTM vfNRange_polyTM
  have hDepth := rawOneHot2_polyTM 2 vfN_polyTM vfNRange_polyTM vfNRange_polyTM
  have hPEdge := rawOneHot2_polyTM 3 vfM_polyTM vfNRange_polyTM vfERange_polyTM
  have hCEdge := rawOneHot2_polyTM 4 vfM_polyTM vfNRange_polyTM vfERange_polyTM
  have hSide := rawOneHot2_polyTM 6 (PolyTM.const _ encNat 3) vfPRange_polyTM
    (PolyTM.const _ (encList encNat) [0, 1, 2])
  have hSign : PolyTM encRawVFParams (encList encBits) (fun P =>
      [0, 1, 2, 3, 4].flatMap fun tag =>
        (vfERange P).flatMap fun α =>
          (vfERange P).map fun β =>
            rawOneHotBits (vfVarRange P) ([0, 1, 2].map (rawSignVar P tag α β))) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encNat
    have hBeta : PolyTM E3 encBits (fun t =>
        rawOneHotBits (vfVarRange t.1.1.1) ([0, 1, 2].map (rawSignVar t.1.1.1 t.1.1.2 t.1.2 t.2))) := by
      have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hsig := PolyTM.comp
        (PolyTM.pair (PolyTM.comp PolyTM.fst hP)
          (PolyTM.pair
            (PolyTM.pair (PolyTM.comp PolyTM.fst (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
              (PolyTM.comp PolyTM.fst (PolyTM.snd_of PolyTM.fst)))
            (PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.snd) PolyTM.snd)))
        rawSignVar_polyTM
      have hvars := vf_map splitEncNat (PolyTM.const E3 (encList encNat) [0, 1, 2]) hsig
      have hoh := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM) hvars) rawOneHotBits_polyTM
      exact PolyTM.of_eq (fun _ => rfl) hoh
    have hAlpha := vf_map splitEncNat (PolyTM.comp (PolyTM.fst_of PolyTM.fst) vfERange_polyTM) hBeta
    have hTag := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hAlpha
    have hRes := vf_flatMap splitEncNat (PolyTM.const _ (encList encNat) [0, 1, 2, 3, 4]) hTag
    exact PolyTM.of_eq (fun _ => rfl) hRes
  have hSelI := rawOneHot2_polyTM 8 vfRefRows_polyTM vfDRange_polyTM vfRRange_polyTM
  have hCycLen : PolyTM encRawVFParams (encList encBits) (fun P =>
      [rawOneHotBits (vfVarRange P) ((vfE1Range P).map (rawCycLenVar P))]) := by
    have hvars := vf_map splitEncNat vfE1Range_polyTM (vfOff_add1_polyTM 9)
    have hoh := PolyTM.comp (PolyTM.pair vfVarRange_polyTM hvars) rawOneHotBits_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_list1 hoh)
  have hCyc := rawOneHot2_polyTM 10 vfM_polyTM vfERange_polyTM vfERange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append
      hParent hDepth) hPEdge) hCEdge) hSide) hSign) hSelI) hCycLen) hCyc)

/-! ## 4. `rawTreeFs` -/

def rawTreeFs (P : RawVFParams) : List (List Bool) :=
  let rootDepth := [rawVarEqBool (vfVarRange P) (rawDepthVar P 0 0) true]
  let nonRootDepth := ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
    (vfNRange P).flatMap fun p =>
      (vfNRange P).flatMap fun dp =>
        (vfNRange P).map fun dj =>
          if dp < dj then rawConstBits true
          else rawImp3Bits (vfVarRange P) (rawParentVar P j p) true (rawDepthVar P p dp) true
            (rawDepthVar P j dj) true (rawConstBits false)
  let pEdgeOwn := (vfNRange P).flatMap fun j =>
    (vfERange P).map fun α =>
      rawImp1Bits (vfVarRange P) (rawPEdgeVar P j α) true
        (rawVarEqBool (vfVarRange P) (rawParentVar P j ((vfOwners P).getD α 0)) true)
  let cEdgeOwn := (vfNRange P).flatMap fun j =>
    (vfERange P).map fun α =>
      if (vfOwners P).getD α 0 == j then rawConstBits true
      else rawVarEqBool (vfVarRange P) (rawCEdgeVar P j α) false
  rootDepth ++ nonRootDepth ++ pEdgeOwn ++ cEdgeOwn

lemma rawTreeFs_polyTM : PolyTM encRawVFParams (encList encBits) rawTreeFs := by
  have hRoot : PolyTM encRawVFParams (encList encBits)
      (fun P => [rawVarEqBool (vfVarRange P) (rawDepthVar P 0 0) true]) := by
    have hv := PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.const _ (encProd encNat encNat) (0, 0)))
      (vfOff_add2_polyTM 2 vfN_polyTM)
    have h1 := PolyTM.comp (PolyTM.pair vfVarRange_polyTM (PolyTM.pair hv (PolyTM.const _ encBool true)))
      rawVarEqBool_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_list1 h1)
  have hNonRoot : PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
        (vfNRange P).flatMap fun p =>
          (vfNRange P).flatMap fun dp =>
            (vfNRange P).map fun dj =>
              if dp < dj then rawConstBits true
              else rawImp3Bits (vfVarRange P) (rawParentVar P j p) true (rawDepthVar P p dp) true
                (rawDepthVar P j dj) true (rawConstBits false)) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encNat
    let E4 := encProd E3 encNat
    have hDj : PolyTM E4 encBits (fun t =>
        if t.1.2 < t.2 then rawConstBits true
        else rawImp3Bits (vfVarRange t.1.1.1.1) (rawParentVar t.1.1.1.1 t.1.1.1.2 t.1.1.2) true
          (rawDepthVar t.1.1.1.1 t.1.1.2 t.1.2) true (rawDepthVar t.1.1.1.1 t.1.1.1.2 t.2) true
          (rawConstBits false)) := by
      have hP : PolyTM E4 encRawVFParams (fun t => t.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hj : PolyTM E4 encNat (fun t => t.1.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hp : PolyTM E4 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hdp : PolyTM E4 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hdj : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hv1 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hp)) (vfOff_add2_polyTM 1 vfN_polyTM)
      have hv2 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hp hdp)) (vfOff_add2_polyTM 2 vfN_polyTM)
      have hv3 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hdj)) (vfOff_add2_polyTM 2 vfN_polyTM)
      have hTrue := PolyTM.const E4 encBool true
      have hElse := PolyTM.comp
        (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
          (PolyTM.pair (PolyTM.pair hv1 hTrue)
            (PolyTM.pair (PolyTM.pair hv2 hTrue)
              (PolyTM.pair (PolyTM.pair hv3 hTrue) (PolyTM.const E4 encBits (rawConstBits false))))))
        rawImp3Bits_polyTM
      have hIte := PolyTM.ite (PolyTM.comp₂ hdp hdj PolyTM.natBlt) (PolyTM.const E4 encBits (rawConstBits true)) hElse
      exact PolyTM.of_eq (fun t => by dsimp only; by_cases h : t.1.2 < t.2 <;> simp [h, rawParentVar, rawDepthVar]) hIte
    have hDp := vf_map splitEncNat (PolyTM.comp (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) vfNRange_polyTM) hDj
    have hP2 := vf_flatMap splitEncNat (PolyTM.comp (PolyTM.fst_of PolyTM.fst) vfNRange_polyTM) hDp
    have hJ := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfNRange_polyTM) hP2
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat rawNonZeroNRange_polyTM hJ)
  have hPOwn : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).flatMap fun j =>
        (vfERange P).map fun α =>
          rawImp1Bits (vfVarRange P) (rawPEdgeVar P j α) true
            (rawVarEqBool (vfVarRange P) (rawParentVar P j ((vfOwners P).getD α 0)) true)) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    have hP : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hj : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hα : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hvr := PolyTM.comp hP vfVarRange_polyTM
    have hown := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hα
    have hpar := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hown)) (vfOff_add2_polyTM 1 vfN_polyTM)
    have hcon := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hpar (PolyTM.const E2 encBool true))) rawVarEqBool_polyTM
    have hpe := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hα)) (vfOff_add2_polyTM 3 vfM_polyTM)
    have hstep := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair (PolyTM.pair hpe (PolyTM.const E2 encBool true)) hcon))
      rawImp1Bits_polyTM
    have hmap := vf_map splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hstep
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfNRange_polyTM hmap)
  have hCOwn : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).flatMap fun j =>
        (vfERange P).map fun α =>
          if (vfOwners P).getD α 0 == j then rawConstBits true
          else rawVarEqBool (vfVarRange P) (rawCEdgeVar P j α) false) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    have hP : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hj : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hα : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hown := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hα
    have hce := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hα)) (vfOff_add2_polyTM 4 vfM_polyTM)
    have hfalse := PolyTM.comp
      (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM) (PolyTM.pair hce (PolyTM.const E2 encBool false)))
      rawVarEqBool_polyTM
    have hstep := PolyTM.ite (PolyTM.comp₂ hown hj PolyTM.natBeq) (PolyTM.const E2 encBits (rawConstBits true)) hfalse
    have hmap := vf_map splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hstep
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfNRange_polyTM hmap)
  exact PolyTM.of_eq (fun _ => rfl) (vf_append (vf_append (vf_append hRoot hNonRoot) hPOwn) hCOwn)

/-! ## 5. `rawZFs` -/

def rawZFs (P : RawVFParams) : List (List Bool) :=
  let rootZ :=
    [ rawSlotLinEqP P (rawZReBase P 0) [] 1,
      rawSlotLinEqP P (rawZImBase P 0) [] 0 ]
  let midZ := ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
    (vfERange P).flatMap fun αp =>
      [false, true].map fun b =>
        let p := (vfOwners P).getD αp 0
        let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αp b)
        rawImp2Bits (vfVarRange P) (rawPEdgeVar P j αp) true (rawTauVar P p) b
          (rawAndBits
            (rawSlotLinEqP P (rawZMidReBase P j) [(v.re, rawZReBase P p), (-v.im, rawZImBase P p)] 0)
            (rawSlotLinEqP P (rawZMidImBase P j) [(v.re, rawZImBase P p), (v.im, rawZReBase P p)] 0))
  let stepZ := ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
    (List.range ((vfPolys P).getD j ([], [])).1.length).flatMap fun kc =>
      [false, true].map fun b =>
        let αc := (vfEdgeOffs P).getD j 0 + kc
        let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αc b)
        let u := -v.conj
        rawImp2Bits (vfVarRange P) (rawCEdgeVar P j αc) true (rawTauVar P j) b
          (rawAndBits
            (rawSlotLinEqP P (rawZReBase P j) [(u.re, rawZMidReBase P j), (-u.im, rawZMidImBase P j)] 0)
            (rawSlotLinEqP P (rawZImBase P j) [(u.re, rawZMidImBase P j), (u.im, rawZMidReBase P j)] 0))
  let prodZ := (vfNRange P).flatMap fun i =>
    (vfNRange P).flatMap fun j =>
      let imLhs := rawPolySub
        (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZReBase P i)) (rawTwoIntPolyP P (rawZImBase P j)))
        (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZImBase P i)) (rawTwoIntPolyP P (rawZReBase P j)))
      let imRhs := rawPolyScale 2 (rawTwoIntPolyP P (rawZProdImBase P i j))
      [ rawIntSumMulEqP P [(rawZReBase P i, rawZReBase P j), (rawZImBase P i, rawZImBase P j)] true (rawZProdReBase P i j),
        rawAtomEqZeroBits (rawPolySub imLhs imRhs) ]
  let prefBase := [rawSlotLinEqP P (rawPrefNsBase P 0) [] 1]
  let prefStep := (vfNRange P).map fun m =>
    rawIntMulEqP P (rawPrefNsBase P m) (rawZProdReBase P m m) (rawPrefNsBase P (m + 1))
  let suffBase := [rawSlotLinEqP P (rawSuffNsBase P (vfN P)) [] 1]
  let suffStep := (vfNRange P).map fun m =>
    rawIntMulEqP P (rawZProdReBase P m m) (rawSuffNsBase P (m + 1)) (rawSuffNsBase P m)
  let otherStep := (vfNRange P).map fun m =>
    rawIntMulEqP P (rawPrefNsBase P m) (rawSuffNsBase P (m + 1)) (rawOtherNsBase P m)
  rootZ ++ midZ ++ stepZ ++ prodZ ++ prefBase ++ prefStep ++ suffBase ++ suffStep ++ otherStep

private lemma rawSlot2Lin_polyTM {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} {fLhs : α → ℕ}
    {c1 : α → ℤ} {s1 : α → ℕ} {c2 : α → ℤ} {s2 : α → ℕ}
    (hP : PolyTM ea encRawVFParams fP) (hLhs : PolyTM ea encNat fLhs)
    (hc1 : PolyTM ea encInt c1) (hs1 : PolyTM ea encNat s1)
    (hc2 : PolyTM ea encInt c2) (hs2 : PolyTM ea encNat s2) :
    PolyTM ea encBits (fun x => rawSlotLinEqP (fP x) (fLhs x) [(c1 x, s1 x), (c2 x, s2 x)] 0) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hLhs
    (PolyTM.pair (vf_list2 (PolyTM.pair hc1 hs1) (PolyTM.pair hc2 hs2)) (PolyTM.const ea encInt 0))))
    rawSlotLinEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma rawSlotConst_polyTM {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} {fLhs : α → ℕ} {c0 : α → ℤ}
    (hP : PolyTM ea encRawVFParams fP) (hLhs : PolyTM ea encNat fLhs) (hc0 : PolyTM ea encInt c0) :
    PolyTM ea encBits (fun x => rawSlotLinEqP (fP x) (fLhs x) [] (c0 x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hLhs (PolyTM.pair (PolyTM.listNil ea (encProd encInt encNat)) hc0)))
    rawSlotLinEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawZFs_polyTM : PolyTM encRawVFParams (encList encBits) rawZFs := by
  have hRoot : PolyTM encRawVFParams (encList encBits) (fun P =>
      [rawSlotLinEqP P (rawZReBase P 0) [] 1, rawSlotLinEqP P (rawZImBase P 0) [] 0]) :=
    vf_list2
      (rawSlotConst_polyTM (PolyTM.id _)
        (PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.const _ encNat 0)) (vfOff_add1_mul_polyTM 14 vfW_polyTM))
        (PolyTM.const _ encInt 1))
      (rawSlotConst_polyTM (PolyTM.id _)
        (PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.const _ encNat 0)) (vfOff_add1_mul_polyTM 15 vfW_polyTM))
        (PolyTM.const _ encInt 0))
  have hMid : PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
        (vfERange P).flatMap fun αp =>
          [false, true].map fun b =>
            let p := (vfOwners P).getD αp 0
            let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αp b)
            rawImp2Bits (vfVarRange P) (rawPEdgeVar P j αp) true (rawTauVar P p) b
              (rawAndBits
                (rawSlotLinEqP P (rawZMidReBase P j) [(v.re, rawZReBase P p), (-v.im, rawZImBase P p)] 0)
                (rawSlotLinEqP P (rawZMidImBase P j) [(v.re, rawZImBase P p), (v.im, rawZReBase P p)] 0))) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encBool
    have hStep : PolyTM E3 encBits (fun t =>
        let P := t.1.1.1; let j := t.1.1.2; let αp := t.1.2; let b := t.2
        let p := (vfOwners P).getD αp 0
        let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αp b)
        rawImp2Bits (vfVarRange P) (rawPEdgeVar P j αp) true (rawTauVar P p) b
          (rawAndBits
            (rawSlotLinEqP P (rawZMidReBase P j) [(v.re, rawZReBase P p), (-v.im, rawZImBase P p)] 0)
            (rawSlotLinEqP P (rawZMidImBase P j) [(v.re, rawZImBase P p), (v.im, rawZReBase P p)] 0))) := by
      have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hj : PolyTM E3 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hα : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hb : PolyTM E3 encBool Prod.snd := PolyTM.snd
      have hp := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hα
      have hv := PolyTM.comp (PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hα hb))
        rawCondReflectEdge_polyTM) rawEdgeVec_polyTM
      have hvre := PolyTM.comp hv gIntRe_polyTM
      have hvim := PolyTM.comp hv gIntIm_polyTM
      have hvnim := PolyTM.comp hvim PolyTM.intNeg
      have hzReP := PolyTM.comp (PolyTM.pair hP hp) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
      have hzImP := PolyTM.comp (PolyTM.pair hP hp) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
      have hzMidRe := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 16 vfW_polyTM)
      have hzMidIm := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 17 vfW_polyTM)
      have hEq1 := rawSlot2Lin_polyTM hP hzMidRe hvre hzReP hvnim hzImP
      have hEq2 := rawSlot2Lin_polyTM hP hzMidIm hvre hzImP hvim hzReP
      have hAnd := PolyTM.comp (PolyTM.pair hEq1 hEq2) rawAndBits_polyTM
      have hpe := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hα)) (vfOff_add2_polyTM 3 vfM_polyTM)
      have htau := PolyTM.comp (PolyTM.pair hP hp) (vfOff_add1_polyTM 0)
      have hres := PolyTM.comp
        (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
          (PolyTM.pair (PolyTM.pair hpe (PolyTM.const E3 encBool true)) (PolyTM.pair (PolyTM.pair htau hb) hAnd)))
        rawImp2Bits_polyTM
      exact PolyTM.of_eq (fun _ => rfl) hres
    have hB := vf_map splitEncBool (PolyTM.const E2 (encList encBool) [false, true]) hStep
    have hA := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hB
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat rawNonZeroNRange_polyTM hA)
  have hStepZ : PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfNRange P).filter fun j => decide (j ≠ 0)).flatMap fun j =>
        (List.range ((vfPolys P).getD j ([], [])).1.length).flatMap fun kc =>
          [false, true].map fun b =>
            let αc := (vfEdgeOffs P).getD j 0 + kc
            let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αc b)
            let u := -v.conj
            rawImp2Bits (vfVarRange P) (rawCEdgeVar P j αc) true (rawTauVar P j) b
              (rawAndBits
                (rawSlotLinEqP P (rawZReBase P j) [(u.re, rawZMidReBase P j), (-u.im, rawZMidImBase P j)] 0)
                (rawSlotLinEqP P (rawZImBase P j) [(u.re, rawZMidImBase P j), (u.im, rawZMidReBase P j)] 0))) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encBool
    have hStep : PolyTM E3 encBits (fun t =>
        let P := t.1.1.1; let j := t.1.1.2; let kc := t.1.2; let b := t.2
        let αc := (vfEdgeOffs P).getD j 0 + kc
        let v := rawEdgeVec (rawCondReflectEdge (vfAllEdges P) αc b)
        let u := -v.conj
        rawImp2Bits (vfVarRange P) (rawCEdgeVar P j αc) true (rawTauVar P j) b
          (rawAndBits
            (rawSlotLinEqP P (rawZReBase P j) [(u.re, rawZMidReBase P j), (-u.im, rawZMidImBase P j)] 0)
            (rawSlotLinEqP P (rawZImBase P j) [(u.re, rawZMidImBase P j), (u.im, rawZMidReBase P j)] 0))) := by
      have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hj : PolyTM E3 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hkc : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hb : PolyTM E3 encBool Prod.snd := PolyTM.snd
      have hαc := vf_natAdd (vf_getD_nat (PolyTM.comp hP vfEdgeOffs_polyTM) hj) hkc
      have hv := PolyTM.comp (PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hαc hb))
        rawCondReflectEdge_polyTM) rawEdgeVec_polyTM
      have hu : PolyTM E3 encGaussianInt (fun t =>
          -(rawEdgeVec (rawCondReflectEdge (vfAllEdges t.1.1.1)
            ((vfEdgeOffs t.1.1.1).getD t.1.1.2 0 + t.1.2) t.2)).conj) :=
        PolyTM.of_eq (fun _ => by
            dsimp only [Function.comp_apply]
            have h0 : ∀ z : GaussianInt, (0 : GaussianInt) - z = -z := fun z => by
              cases z; change GaussianInt.mk _ _ = GaussianInt.mk _ _; simp
            exact h0 _)
          (PolyTM.comp₂ (PolyTM.const E3 encGaussianInt 0) (PolyTM.comp hv PolyTM.gIntConj) PolyTM.gIntSub)
      have hure := PolyTM.comp hu gIntRe_polyTM
      have huim := PolyTM.comp hu gIntIm_polyTM
      have hunim := PolyTM.comp huim PolyTM.intNeg
      have hzRe := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
      have hzIm := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
      have hzMidRe := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 16 vfW_polyTM)
      have hzMidIm := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 17 vfW_polyTM)
      have hEq1 := rawSlot2Lin_polyTM hP hzRe hure hzMidRe hunim hzMidIm
      have hEq2 := rawSlot2Lin_polyTM hP hzIm hure hzMidIm huim hzMidRe
      have hAnd := PolyTM.comp (PolyTM.pair hEq1 hEq2) rawAndBits_polyTM
      have hce := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hαc)) (vfOff_add2_polyTM 4 vfM_polyTM)
      have htau := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_polyTM 0)
      have hres := PolyTM.comp
        (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
          (PolyTM.pair (PolyTM.pair hce (PolyTM.const E3 encBool true)) (PolyTM.pair (PolyTM.pair htau hb) hAnd)))
        rawImp2Bits_polyTM
      exact PolyTM.of_eq (fun _ => rfl) hres
    have hB := vf_map splitEncBool (PolyTM.const E2 (encList encBool) [false, true]) hStep
    have hK := vf_flatMap splitEncNat (rawPieceEdgeRange_polyTM PolyTM.fst PolyTM.snd) hB
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat rawNonZeroNRange_polyTM hK)
  have hProdZ : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).flatMap fun i =>
        (vfNRange P).flatMap fun j =>
          let imLhs := rawPolySub
            (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZReBase P i)) (rawTwoIntPolyP P (rawZImBase P j)))
            (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZImBase P i)) (rawTwoIntPolyP P (rawZReBase P j)))
          let imRhs := rawPolyScale 2 (rawTwoIntPolyP P (rawZProdImBase P i j))
          [ rawIntSumMulEqP P [(rawZReBase P i, rawZReBase P j), (rawZImBase P i, rawZImBase P j)] true (rawZProdReBase P i j),
            rawAtomEqZeroBits (rawPolySub imLhs imRhs) ]) := by
    let E1 := encProd encRawVFParams encNat
    let E2 := encProd E1 encNat
    have hStep : PolyTM E2 (encList encBits) (fun t =>
        let P := t.1.1; let i := t.1.2; let j := t.2
        let imLhs := rawPolySub
          (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZReBase P i)) (rawTwoIntPolyP P (rawZImBase P j)))
          (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P (rawZImBase P i)) (rawTwoIntPolyP P (rawZReBase P j)))
        let imRhs := rawPolyScale 2 (rawTwoIntPolyP P (rawZProdImBase P i j))
        [ rawIntSumMulEqP P [(rawZReBase P i, rawZReBase P j), (rawZImBase P i, rawZImBase P j)] true (rawZProdReBase P i j),
          rawAtomEqZeroBits (rawPolySub imLhs imRhs) ]) := by
      have hP : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
      have hi : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hj : PolyTM E2 encNat Prod.snd := PolyTM.snd
      have hvr := PolyTM.comp hP vfVarRange_polyTM
      have hzReI := PolyTM.comp (PolyTM.pair hP hi) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
      have hzImI := PolyTM.comp (PolyTM.pair hP hi) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
      have hzReJ := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
      have hzImJ := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
      have hzPRe := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hi hj)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
      have hzPIm := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hi hj)) (vfOff_add2_mulW_polyTM 19 vfN_polyTM)
      have hReEq := PolyTM.comp
        (PolyTM.pair hP (PolyTM.pair (vf_list2 (PolyTM.pair hzReI hzReJ) (PolyTM.pair hzImI hzImJ))
          (PolyTM.pair (PolyTM.const E2 encBool true) hzPRe)))
        rawIntSumMulEqP_polyTM
      have hpReI := PolyTM.comp (PolyTM.pair hP hzReI) rawTwoIntPolyP_polyTM
      have hpImI := PolyTM.comp (PolyTM.pair hP hzImI) rawTwoIntPolyP_polyTM
      have hpReJ := PolyTM.comp (PolyTM.pair hP hzReJ) rawTwoIntPolyP_polyTM
      have hpImJ := PolyTM.comp (PolyTM.pair hP hzImJ) rawTwoIntPolyP_polyTM
      have hpPIm := PolyTM.comp (PolyTM.pair hP hzPIm) rawTwoIntPolyP_polyTM
      have hmul1 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hpReI hpImJ)) rawPolyMulR_polyTM
      have hmul2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hpImI hpReJ)) rawPolyMulR_polyTM
      have himLhs := PolyTM.comp (PolyTM.pair hmul1 hmul2) rawPolySub_polyTM
      have himRhs := PolyTM.comp (PolyTM.pair (PolyTM.const E2 encInt 2) hpPIm) rawPolyScale_polyTM
      have hImEq := PolyTM.comp (PolyTM.comp (PolyTM.pair himLhs himRhs) rawPolySub_polyTM) rawAtomEqZeroBits_polyTM
      exact PolyTM.of_eq (fun _ => rfl) (vf_list2 hReEq hImEq)
    have hJ := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfNRange_polyTM) hStep
    exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfNRange_polyTM hJ)
  have hPrefBase : PolyTM encRawVFParams (encList encBits)
      (fun P => [rawSlotLinEqP P (rawPrefNsBase P 0) [] 1]) :=
    vf_list1 (rawSlotConst_polyTM (PolyTM.id _)
      (PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.const _ encNat 0)) (vfOff_add1_mul_polyTM 20 vfW_polyTM))
      (PolyTM.const _ encInt 1))
  have hPrefStep : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).map fun m =>
        rawIntMulEqP P (rawPrefNsBase P m) (rawZProdReBase P m m) (rawPrefNsBase P (m + 1))) := by
    let E1 := encProd encRawVFParams encNat
    have hP : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
    have hm : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hm1 := PolyTM.comp hm PolyTM.natSucc
    have ha := PolyTM.comp (PolyTM.pair hP hm) (vfOff_add1_mul_polyTM 20 vfW_polyTM)
    have hb := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hm hm)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
    have hc := PolyTM.comp (PolyTM.pair hP hm1) (vfOff_add1_mul_polyTM 20 vfW_polyTM)
    have hstep := PolyTM.comp (PolyTM.pair hP (PolyTM.pair ha (PolyTM.pair hb hc))) rawIntMulEqP_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat vfNRange_polyTM hstep)
  have hSuffBase : PolyTM encRawVFParams (encList encBits)
      (fun P => [rawSlotLinEqP P (rawSuffNsBase P (vfN P)) [] 1]) :=
    vf_list1 (rawSlotConst_polyTM (PolyTM.id _)
      (PolyTM.comp (PolyTM.pair (PolyTM.id _) vfN_polyTM) (vfOff_add1_mul_polyTM 21 vfW_polyTM))
      (PolyTM.const _ encInt 1))
  have hSuffStep : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).map fun m =>
        rawIntMulEqP P (rawZProdReBase P m m) (rawSuffNsBase P (m + 1)) (rawSuffNsBase P m)) := by
    let E1 := encProd encRawVFParams encNat
    have hP : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
    have hm : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hm1 := PolyTM.comp hm PolyTM.natSucc
    have ha := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hm hm)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
    have hb := PolyTM.comp (PolyTM.pair hP hm1) (vfOff_add1_mul_polyTM 21 vfW_polyTM)
    have hc := PolyTM.comp (PolyTM.pair hP hm) (vfOff_add1_mul_polyTM 21 vfW_polyTM)
    have hstep := PolyTM.comp (PolyTM.pair hP (PolyTM.pair ha (PolyTM.pair hb hc))) rawIntMulEqP_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat vfNRange_polyTM hstep)
  have hOtherStep : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfNRange P).map fun m =>
        rawIntMulEqP P (rawPrefNsBase P m) (rawSuffNsBase P (m + 1)) (rawOtherNsBase P m)) := by
    let E1 := encProd encRawVFParams encNat
    have hP : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
    have hm : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hm1 := PolyTM.comp hm PolyTM.natSucc
    have ha := PolyTM.comp (PolyTM.pair hP hm) (vfOff_add1_mul_polyTM 20 vfW_polyTM)
    have hb := PolyTM.comp (PolyTM.pair hP hm1) (vfOff_add1_mul_polyTM 21 vfW_polyTM)
    have hc := PolyTM.comp (PolyTM.pair hP hm) (vfOff_add1_mul_polyTM 22 vfW_polyTM)
    have hstep := PolyTM.comp (PolyTM.pair hP (PolyTM.pair ha (PolyTM.pair hb hc))) rawIntMulEqP_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (vf_map splitEncNat vfNRange_polyTM hstep)
  exact PolyTM.of_eq (fun _ => rfl)
    (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append (vf_append
      hRoot hMid) hStepZ) hProdZ) hPrefBase) hPrefStep) hSuffBase) hSuffStep) hOtherStep)

/-! ## 6. `rawMatrixRowsFs` -/

private def rawContactFs (P : RawVFParams) : List (List Bool) :=
  (vfN1Range P).flatMap fun idx =>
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
                          (rawDiffDotRowLinEqP P p ((r3, vP), ((p, eP.2), ((j, eC.2), -1)))))))

private def rawSepFs (P : RawVFParams) : List (List Bool) :=
  (vfPRange P).flatMap fun pIdx =>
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
                      ((tp.1.1, vfRawTriVert Δi q), ((tp.2.1, vfRawTriVert Δj sideIdx), 0)))))

private def rawMarginLowFs (P : RawVFParams) : List (List Bool) :=
  let d := vfD P
  let rLow := 4 * (vfN P - 1) + 3 * vfP P
  ((vfDRange P).map fun k =>
    rawSlotLinEqP P (rawABase P rLow k) [] (if k == d - 1 then 1 else 0)) ++
  ((vfNRange P).map fun m =>
    rawSlotLinEqP P (rawBBase P rLow m) [] 0)

private def rawMarginHighFs (P : RawVFParams) : List (List Bool) :=
  let d := vfD P
  let rHigh := 4 * (vfN P - 1) + 3 * vfP P + 1
  ((vfDRange P).map fun k =>
    rawSlotLinEqP P (rawABase P rHigh k) [] (if k == d - 1 then -1 else 0)) ++
  ((vfNRange P).map fun m =>
    if m == 0 then rawSlotLinEqP P (rawBBase P rHigh m) [(-1, rawZProdReBase P m m)] 0
    else rawSlotLinEqP P (rawBBase P rHigh m) [] 0)

private def rawSignFs (P : RawVFParams) : List (List Bool) :=
  (vfERange P).flatMap fun α =>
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
                  (rawSignVar P tag α β sFin) true body

def rawMatrixRowsFs (P : RawVFParams) : List (List Bool) :=
  rawContactFs P ++ rawSepFs P ++ rawMarginLowFs P ++ rawMarginHighFs P ++ rawSignFs P

private lemma rawContactFs_polyTM : PolyTM encRawVFParams (encList encBits) rawContactFs := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  let E4 := encProd E3 encBool
  let E5 := encProd E4 encBool
  have hStep : PolyTM E5 encBits (fun t =>
      let P := t.1.1.1.1.1; let idx := t.1.1.1.1.2; let αp := t.1.1.1.2
      let kc := t.1.1.2; let bp := t.1.2; let bc := t.2
      let j := idx + 1
      let p := (vfOwners P).getD αp 0
      let αc := (vfEdgeOffs P).getD j 0 + kc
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
                    (rawDiffDotRowLinEqP P p ((r3, vP), ((p, eP.2), ((j, eC.2), -1)))))))) := by
    have hP : PolyTM E5 encRawVFParams (fun t => t.1.1.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
    have hidx : PolyTM E5 encNat (fun t => t.1.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
    have hαp : PolyTM E5 encNat (fun t => t.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
    have hkc : PolyTM E5 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hbp : PolyTM E5 encBool (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hbc : PolyTM E5 encBool Prod.snd := PolyTM.snd
    have hj := PolyTM.comp hidx PolyTM.natSucc
    have hp := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hαp
    have hαc := vf_natAdd (vf_getD_nat (PolyTM.comp hP vfEdgeOffs_polyTM) hj) hkc
    have heP := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hαp hbp))
      rawCondReflectEdge_polyTM
    have heC := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hαc hbc))
      rawCondReflectEdge_polyTM
    have hePa := PolyTM.comp heP vf_eFst
    have hePb := PolyTM.comp heP vf_eSnd
    have heCa := PolyTM.comp heC vf_eFst
    have heCb := PolyTM.comp heC vf_eSnd
    have hvP := PolyTM.comp heP rawEdgeVec_polyTM
    have hivP := PolyTM.comp₂ (PolyTM.const E5 encGaussianInt GaussianInt.I) hvP PolyTM.gIntMul
    have hr0 : PolyTM E5 encNat (fun t => 4 * t.1.1.1.1.2) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E5 encNat 4) hidx PolyTM.natMul)
    have hr1 := PolyTM.comp hr0 PolyTM.natSucc
    have hr2 := PolyTM.comp hr1 PolyTM.natSucc
    have hr3 := PolyTM.comp hr2 PolyTM.natSucc
    let T5 := ((((RawVFParams × ℕ) × ℕ) × ℕ) × Bool) × Bool
    let hDD (c : ℤ) {fr : T5 → ℕ} {fg : T5 → GaussianInt} {fi1 : T5 → ℕ} {fp1 : T5 → GaussianInt}
        {fi2 : T5 → ℕ} {fp2 : T5 → GaussianInt}
        (hr' : PolyTM E5 encNat fr) (hg' : PolyTM E5 encGaussianInt fg)
        (hi1' : PolyTM E5 encNat fi1) (hp1' : PolyTM E5 encGaussianInt fp1)
        (hi2' : PolyTM E5 encNat fi2) (hp2' : PolyTM E5 encGaussianInt fp2) :=
      PolyTM.comp (PolyTM.pair hP (PolyTM.pair hp (PolyTM.pair (PolyTM.pair hr' hg')
        (PolyTM.pair (PolyTM.pair hi1' hp1') (PolyTM.pair (PolyTM.pair hi2' hp2') (PolyTM.const E5 encInt c))))))
        rawDiffDotRowLinEqP_polyTM
    have hd0 := hDD 0 hr0 hivP hp hePa hj heCa
    have hd1 := hDD 0 hr1 hivP hj heCa hp hePa
    have hd2 := hDD (-1) hr2 hvP hj heCa hp hePa
    have hd3 := hDD (-1) hr3 hvP hp hePb hj heCb
    have hBody := PolyTM.comp (PolyTM.pair hd0 (PolyTM.comp (PolyTM.pair hd1 (PolyTM.comp (PolyTM.pair hd2 hd3)
      rawAndBits_polyTM)) rawAndBits_polyTM)) rawAndBits_polyTM
    have hvPE := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hαp)) (vfOff_add2_polyTM 3 vfM_polyTM)
    have hvCE := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hj hαc)) (vfOff_add2_polyTM 4 vfM_polyTM)
    have htauP := PolyTM.comp (PolyTM.pair hP hp) (vfOff_add1_polyTM 0)
    have htauJ := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_polyTM 0)
    have hT := PolyTM.const E5 encBool true
    have hres := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
        (PolyTM.pair (PolyTM.pair hvPE hT)
          (PolyTM.pair (PolyTM.pair hvCE hT)
            (PolyTM.pair (PolyTM.pair htauP hbp)
              (PolyTM.pair (PolyTM.pair htauJ hbc) hBody)))))
        rawImp4Bits_polyTM
    exact PolyTM.of_eq (fun _ => by dsimp only [Function.comp_apply, Nat.succ_eq_add_one]; rfl) hres
  have hBc := vf_map splitEncBool (PolyTM.const E4 (encList encBool) [false, true]) hStep
  have hBp := vf_flatMap splitEncBool (PolyTM.const E3 (encList encBool) [false, true]) hBc
  have hKc := vf_flatMap splitEncNat
    (rawPieceEdgeRange_polyTM (PolyTM.fst_of PolyTM.fst)
      (PolyTM.comp (PolyTM.snd_of PolyTM.fst) PolyTM.natSucc))
    hBp
  have hAp := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hKc
  exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfN1Range_polyTM hAp)

private lemma rawSepFs_polyTM : PolyTM encRawVFParams (encList encBits) rawSepFs := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encBool
  let E3 := encProd E2 encNat
  let E4 := encProd E3 encBool
  let E5 := encProd E4 encBool
  have hStep : PolyTM E5 encBits (fun t =>
      let P := t.1.1.1.1.1; let pIdx := t.1.1.1.1.2; let owner := t.1.1.1.2
      let sideIdx := t.1.1.2; let bi := t.1.2; let bj := t.2
      let tp := (vfTriPairs P).getD pIdx ((0, 0), (0, 0))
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
                ((tp.1.1, vfRawTriVert Δi q), ((tp.2.1, vfRawTriVert Δj sideIdx), 0)))))) := by
    have hP : PolyTM E5 encRawVFParams (fun t => t.1.1.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
    have hpIdx : PolyTM E5 encNat (fun t => t.1.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
    have howner : PolyTM E5 encBool (fun t => t.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
    have hsideIdx : PolyTM E5 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hbi : PolyTM E5 encBool (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hbj : PolyTM E5 encBool Prod.snd := PolyTM.snd
    have htp := PolyTM.comp₂ (PolyTM.comp hP vfTriPairs_polyTM_field) hpIdx
      (PolyTM.listGetD splitEncVFRawTriPair ((0, 0), (0, 0)))
    let ePair : ℕ × ℕ → List Bool := fun q => encNat q.1 ++ encNat q.2
    have htp1 : PolyTM E5 ePair (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).1) :=
      PolyTM.comp htp ((splitEncNat.append splitEncNat).fst_concat (eb := ePair))
    have htp2 : PolyTM E5 ePair (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).2) :=
      PolyTM.comp htp ((splitEncNat.append splitEncNat).snd_concat (eb := ePair))
    have hi : PolyTM E5 encNat (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).1.1) :=
      PolyTM.comp htp1 (splitEncNat.fst_concat (eb := encNat))
    have hti : PolyTM E5 encNat (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).1.2) :=
      PolyTM.comp htp1 (splitEncNat.snd_concat (eb := encNat))
    have hj : PolyTM E5 encNat (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).2.1) :=
      PolyTM.comp htp2 (splitEncNat.fst_concat (eb := encNat))
    have htj : PolyTM E5 encNat (fun t => ((vfTriPairs t.1.1.1.1.1).getD t.1.1.1.1.2 ((0, 0), (0, 0))).2.2) :=
      PolyTM.comp htp2 (splitEncNat.snd_concat (eb := encNat))
    have hDi := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfPolys_polyTM) (PolyTM.pair (PolyTM.pair hi hti) hbi))
      rawCondReflectTri_polyTM
    have hDj := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfPolys_polyTM) (PolyTM.pair (PolyTM.pair hj htj) hbj))
      rawCondReflectTri_polyTM
    let E6 := encProd E5 encNat
    have hqStep : PolyTM E6 encBits (fun u =>
        let t := u.1; let q := u.2
        let P := t.1.1.1.1.1; let pIdx := t.1.1.1.1.2; let owner := t.1.1.1.2; let sideIdx := t.1.1.2
        let bi := t.1.2; let bj := t.2
        let tp := (vfTriPairs P).getD pIdx ((0, 0), (0, 0))
        let Δi := rawCondReflectTri (vfPolys P) tp.1.1 tp.1.2 bi
        let Δj := rawCondReflectTri (vfPolys P) tp.2.1 tp.2.2 bj
        let r := 4 * (vfN P - 1) + 3 * pIdx + q
        if !owner then
          rawDiffDotRowLinEqP P tp.1.1
            ((r, -GaussianInt.I * rawTriSideVec Δi sideIdx),
              ((tp.2.1, vfRawTriVert Δj q), ((tp.1.1, vfRawTriVert Δi sideIdx), 0)))
        else
          rawDiffDotRowLinEqP P tp.2.1
            ((r, -GaussianInt.I * rawTriSideVec Δj sideIdx),
              ((tp.1.1, vfRawTriVert Δi q), ((tp.2.1, vfRawTriVert Δj sideIdx), 0)))) := by
      have qF : PolyTM E6 E5 Prod.fst := PolyTM.fst
      have qq : PolyTM E6 encNat Prod.snd := PolyTM.snd
      have qP := PolyTM.comp qF hP
      have qpIdx := PolyTM.comp qF hpIdx
      have qowner := PolyTM.comp qF howner
      have qsideIdx := PolyTM.comp qF hsideIdx
      have qi := PolyTM.comp qF hi
      have qj := PolyTM.comp qF hj
      have qDi := PolyTM.comp qF hDi
      have qDj := PolyTM.comp qF hDj
      have qnPred := PolyTM.comp (PolyTM.comp qP vfN_polyTM) PolyTM.natPred
      have qr := vf_natAdd (vf_natAdd
        (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E6 encNat 4) qnPred PolyTM.natMul))
        (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E6 encNat 3) qpIdx PolyTM.natMul))) qq
      have qNegI := PolyTM.const E6 encGaussianInt (-GaussianInt.I)
      have qg0 := PolyTM.comp₂ qNegI (PolyTM.comp (PolyTM.pair qDi qsideIdx) rawTriSideVec_polyTM) PolyTM.gIntMul
      have qg1 := PolyTM.comp₂ qNegI (PolyTM.comp (PolyTM.pair qDj qsideIdx) rawTriSideVec_polyTM) PolyTM.gIntMul
      have qvJq := PolyTM.comp (PolyTM.pair qDj qq) vfRawTriVert_polyTM
      have qvIs := PolyTM.comp (PolyTM.pair qDi qsideIdx) vfRawTriVert_polyTM
      have qvIq := PolyTM.comp (PolyTM.pair qDi qq) vfRawTriVert_polyTM
      have qvJs := PolyTM.comp (PolyTM.pair qDj qsideIdx) vfRawTriVert_polyTM
      have qZero := PolyTM.const E6 encInt 0
      have qBranch0 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qi
        (PolyTM.pair (PolyTM.pair qr qg0) (PolyTM.pair (PolyTM.pair qj qvJq) (PolyTM.pair (PolyTM.pair qi qvIs) qZero)))))
        rawDiffDotRowLinEqP_polyTM
      have qBranch1 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qj
        (PolyTM.pair (PolyTM.pair qr qg1) (PolyTM.pair (PolyTM.pair qi qvIq) (PolyTM.pair (PolyTM.pair qj qvJs) qZero)))))
        rawDiffDotRowLinEqP_polyTM
      exact PolyTM.of_eq (fun _ => by
          dsimp only [Function.comp_apply]
          simp only [Nat.pred_eq_sub_one])
        (PolyTM.ite (PolyTM.comp qowner PolyTM.bnot) qBranch0 qBranch1)
    have hBig := PolyTM.comp (vf_map splitEncNat (PolyTM.const E5 (encList encNat) [0, 1, 2]) hqStep)
      rawBigAndBitsE_polyTM
    have hvSO := PolyTM.comp (PolyTM.pair hP hpIdx) (vfOff_add1_polyTM 5)
    have hvSI := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hpIdx hsideIdx))
      (vfOff_add2_polyTM 6 (PolyTM.const _ encNat 3))
    have htauI := PolyTM.comp (PolyTM.pair hP hi) (vfOff_add1_polyTM 0)
    have htauJ := PolyTM.comp (PolyTM.pair hP hj) (vfOff_add1_polyTM 0)
    have hres := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
        (PolyTM.pair (PolyTM.pair hvSO howner)
          (PolyTM.pair (PolyTM.pair hvSI (PolyTM.const E5 encBool true))
            (PolyTM.pair (PolyTM.pair htauI hbi)
              (PolyTM.pair (PolyTM.pair htauJ hbj) hBig)))))
        rawImp4Bits_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hres
  have hBj := vf_map splitEncBool (PolyTM.const E4 (encList encBool) [false, true]) hStep
  have hBi := vf_flatMap splitEncBool (PolyTM.const E3 (encList encBool) [false, true]) hBj
  have hSide := vf_flatMap splitEncNat (PolyTM.const E2 (encList encNat) [0, 1, 2]) hBi
  have hOwn := vf_flatMap splitEncBool (PolyTM.const E1 (encList encBool) [false, true]) hSide
  exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfPRange_polyTM hOwn)

private lemma rawMarginLowFs_polyTM : PolyTM encRawVFParams (encList encBits) rawMarginLowFs := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hk : PolyTM E encNat Prod.snd := PolyTM.snd
  have hrLow : PolyTM E encNat (fun t => 4 * (vfN t.1 - 1) + 3 * vfP t.1) :=
    vf_natAdd
      (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E encNat 4)
        (PolyTM.comp (PolyTM.comp hP vfN_polyTM) PolyTM.natPred) PolyTM.natMul))
      (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E encNat 3)
        (PolyTM.comp hP vfP_polyTM) PolyTM.natMul))
  have haStep := rawSlotConst_polyTM hP
    (PolyTM.comp (PolyTM.pair hP (PolyTM.pair hrLow hk)) (vfOff_add2_mulW_polyTM 23 vfD_polyTM))
    (PolyTM.ite (PolyTM.comp₂ hk (PolyTM.comp (PolyTM.comp hP vfD_polyTM) PolyTM.natPred) PolyTM.natBeq)
      (PolyTM.const E encInt 1) (PolyTM.const E encInt 0))
  have hbStep := rawSlotConst_polyTM hP
    (PolyTM.comp (PolyTM.pair hP (PolyTM.pair hrLow hk)) (vfOff_add2_mulW_polyTM 24 vfN_polyTM))
    (PolyTM.const E encInt 0)
  exact PolyTM.of_eq (fun _ => rfl)
    (vf_append (vf_map splitEncNat vfDRange_polyTM haStep) (vf_map splitEncNat vfNRange_polyTM hbStep))

private lemma rawMarginHighFs_polyTM : PolyTM encRawVFParams (encList encBits) rawMarginHighFs := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hk : PolyTM E encNat Prod.snd := PolyTM.snd
  have hrHigh0 := vf_natAdd
    (PolyTM.comp₂ (PolyTM.const E encNat 4)
      (PolyTM.comp (PolyTM.comp hP vfN_polyTM) PolyTM.natPred) PolyTM.natMul)
    (PolyTM.comp₂ (PolyTM.const E encNat 3)
      (PolyTM.comp hP vfP_polyTM) PolyTM.natMul)
  have hrHigh : PolyTM E encNat (fun t => 4 * (vfN t.1 - 1) + 3 * vfP t.1 + 1) :=
    PolyTM.of_eq (fun _ => by simp [Nat.pred_eq_sub_one]) (PolyTM.comp hrHigh0 PolyTM.natSucc)
  have haStep := rawSlotConst_polyTM hP
    (PolyTM.comp (PolyTM.pair hP (PolyTM.pair hrHigh hk)) (vfOff_add2_mulW_polyTM 23 vfD_polyTM))
    (PolyTM.ite (PolyTM.comp₂ hk (PolyTM.comp (PolyTM.comp hP vfD_polyTM) PolyTM.natPred) PolyTM.natBeq)
      (PolyTM.const E encInt (-1)) (PolyTM.const E encInt 0))
  have hbBase := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hrHigh hk)) (vfOff_add2_mulW_polyTM 24 vfN_polyTM)
  have hzProd := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hk hk)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
  have hbBranch0 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hbBase
    (PolyTM.pair (vf_list1 (PolyTM.pair (PolyTM.const E encInt (-1)) hzProd)) (PolyTM.const E encInt 0))))
    rawSlotLinEqP_polyTM
  have hbBranch1 := rawSlotConst_polyTM hP hbBase (PolyTM.const E encInt 0)
  have hbStep := PolyTM.ite (PolyTM.comp₂ hk (PolyTM.const E encNat 0) PolyTM.natBeq) hbBranch0 hbBranch1
  exact PolyTM.of_eq (fun _ => rfl)
    (vf_append (vf_map splitEncNat vfDRange_polyTM haStep) (vf_map splitEncNat vfNRange_polyTM hbStep))

private lemma rawSignFs_polyTM : PolyTM encRawVFParams (encList encBits) rawSignFs := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encBool
  let E4 := encProd E3 encBool
  let E5 := encProd E4 encNat
  let E6 := encProd E5 encNat
  let E7 := encProd E6 encNat
  have hStep : PolyTM E7 encBits (fun t =>
      let P := t.1.1.1.1.1.1.1; let α := t.1.1.1.1.1.1.2; let β := t.1.1.1.1.1.2
      let bα := t.1.1.1.1.2; let bβ := t.1.1.1.2; let tag := t.1.1.2; let sFin := t.1.2; let q := t.2
      let iα := (vfOwners P).getD α 0
      let iβ := (vfOwners P).getD β 0
      let eα := rawCondReflectEdge (vfAllEdges P) α bα
      let eβ := rawCondReflectEdge (vfAllEdges P) β bβ
      let vβ := rawEdgeVec eβ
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
        (rawSignVar P tag α β sFin) true body) := by
    have hP : PolyTM E7 encRawVFParams (fun t => t.1.1.1.1.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))
    have hα : PolyTM E7 encNat (fun t => t.1.1.1.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))
    have hβ : PolyTM E7 encNat (fun t => t.1.1.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))
    have hbα : PolyTM E7 encBool (fun t => t.1.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
    have hbβ : PolyTM E7 encBool (fun t => t.1.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
    have htag : PolyTM E7 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hsFin : PolyTM E7 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hq : PolyTM E7 encNat Prod.snd := PolyTM.snd
    have hiα := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hα
    have hiβ := vf_getD_nat (PolyTM.comp hP vfOwners_polyTM) hβ
    have heα := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hα hbα))
      rawCondReflectEdge_polyTM
    have heβ := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfAllEdges_polyTM) (PolyTM.pair hβ hbβ))
      rawCondReflectEdge_polyTM
    have heαa := PolyTM.comp heα vf_eFst
    have hvβ := PolyTM.comp heβ rawEdgeVec_polyTM
    have hp2b := PolyTM.ite (PolyTM.comp₂ htag (PolyTM.const E7 encNat 4) PolyTM.natBeq)
      (PolyTM.comp heβ vf_eSnd) (PolyTM.comp heβ vf_eFst)
    have hr := vf_natAdd
      (vf_natAdd (PolyTM.comp hP vfPolyRows_polyTM)
        (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E7 encNat 10)
          (vf_natAdd (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hα (PolyTM.comp hP vfM_polyTM) PolyTM.natMul)) hβ)
          PolyTM.natMul)))
      (vf_natAdd (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const E7 encNat 2) htag PolyTM.natMul)) hq)
    let ArgTail := (ℕ × GaussianInt) × ((ℕ × GaussianInt) × ℤ)
    let eAT : ArgTail → List Bool :=
      encProd (encProd encNat encGaussianInt) (encProd (encProd encNat encGaussianInt) encInt)
    have mkTail : {fj1 : _ → ℕ} → {fp1 : _ → GaussianInt} → {fj2 : _ → ℕ} → {fp2 : _ → GaussianInt} → {fc : _ → ℤ} →
        PolyTM E7 encNat fj1 → PolyTM E7 encGaussianInt fp1 →
        PolyTM E7 encNat fj2 → PolyTM E7 encGaussianInt fp2 → PolyTM E7 encInt fc →
        PolyTM E7 eAT (fun t => ((fj1 t, fp1 t), ((fj2 t, fp2 t), fc t))) := fun a b c d e =>
      PolyTM.pair (PolyTM.pair a b) (PolyTM.pair (PolyTM.pair c d) e)
    have ht0 := mkTail hiα heαa hiβ hp2b (PolyTM.const E7 encInt 0)
    have ht1 := mkTail hiβ hp2b hiα heαa (PolyTM.const E7 encInt 0)
    have ht2 := mkTail hiα heαa hiβ hp2b (PolyTM.const E7 encInt (-1))
    have ht3 := mkTail hiβ hp2b hiα heαa (PolyTM.const E7 encInt (-1))
    have htail := PolyTM.ite (PolyTM.comp₂ hsFin (PolyTM.const E7 encNat 1) PolyTM.natBeq)
      (PolyTM.ite (PolyTM.comp₂ hq (PolyTM.const E7 encNat 0) PolyTM.natBeq) ht0 ht1)
      (PolyTM.ite (PolyTM.comp₂ hsFin (PolyTM.const E7 encNat 2) PolyTM.natBeq) ht2 ht3)
    have hC0 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.pair hr (PolyTM.const E7 encGaussianInt 1)) htail))
      rawDiffDotRowConstsEqP_polyTM
    have hC1 := PolyTM.comp
      (PolyTM.pair hP (PolyTM.pair (PolyTM.pair hr (PolyTM.const E7 encGaussianInt GaussianInt.I)) htail))
      rawDiffDotRowConstsEqP_polyTM
    have hL2 := PolyTM.comp
      (PolyTM.pair hP (PolyTM.pair hiβ
        (PolyTM.pair (PolyTM.pair hr
          (PolyTM.comp₂ (PolyTM.const E7 encGaussianInt (-GaussianInt.I)) hvβ PolyTM.gIntMul)) htail)))
      rawDiffDotRowLinEqP_polyTM
    have hL3 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hiβ (PolyTM.pair (PolyTM.pair hr hvβ) htail)))
      rawDiffDotRowLinEqP_polyTM
    have hbody := PolyTM.ite (PolyTM.comp₂ htag (PolyTM.const E7 encNat 0) PolyTM.natBeq) hC0
      (PolyTM.ite (PolyTM.comp₂ htag (PolyTM.const E7 encNat 1) PolyTM.natBeq) hC1
        (PolyTM.ite (PolyTM.comp₂ htag (PolyTM.const E7 encNat 2) PolyTM.natBeq) hL2 hL3))
    have htauA := PolyTM.comp (PolyTM.pair hP hiα) (vfOff_add1_polyTM 0)
    have htauB := PolyTM.comp (PolyTM.pair hP hiβ) (vfOff_add1_polyTM 0)
    have hsig := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.pair htag hα) (PolyTM.pair hβ hsFin)))
      rawSignVar_polyTM
    have hres := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
        (PolyTM.pair (PolyTM.pair htauA hbα)
          (PolyTM.pair (PolyTM.pair htauB hbβ)
            (PolyTM.pair (PolyTM.pair hsig (PolyTM.const E7 encBool true)) hbody))))
        rawImp3Bits_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hres
  have hQ := vf_map splitEncNat (PolyTM.const E6 (encList encNat) [0, 1]) hStep
  have hS := vf_flatMap splitEncNat (PolyTM.const E5 (encList encNat) [0, 1, 2]) hQ
  have hTag := vf_flatMap splitEncNat (PolyTM.const E4 (encList encNat) [0, 1, 2, 3, 4]) hS
  have hBb := vf_flatMap splitEncBool (PolyTM.const E3 (encList encBool) [false, true]) hTag
  have hBa := vf_flatMap splitEncBool (PolyTM.const E2 (encList encBool) [false, true]) hBb
  have hBeta := vf_flatMap splitEncNat (PolyTM.comp PolyTM.fst vfERange_polyTM) hBa
  exact PolyTM.of_eq (fun _ => rfl) (vf_flatMap splitEncNat vfERange_polyTM hBeta)

lemma rawMatrixRowsFs_polyTM : PolyTM encRawVFParams (encList encBits) rawMatrixRowsFs :=
  PolyTM.of_eq (fun _ => rfl)
    (vf_append (vf_append (vf_append (vf_append rawContactFs_polyTM rawSepFs_polyTM)
      rawMarginLowFs_polyTM) rawMarginHighFs_polyTM) rawSignFs_polyTM)

end ConnLean
