import ConnLean.TM2Upper
import ConnLean.TM2WeakRowNP
import ConnLean.TM2SqrtSumToPLLETR

/-!
# Translations-Only `CONN` Membership in `NP` over Mathlib's `TM2ComputableInPolyTime`

Proves `translations_in_np_tm : InNPTM encodeConn CONN.TranslationAccepted`:
deciding whether a `CONN` instance admits a translations-only connected assembly belongs to `NP`
with a polynomial-time Turing-machine verifier (`Turing.TM2ComputableInPolyTime`).
-/

open private evalRows_eq_scaled_sign_tests decZ_eq_stdZ reconstructTree reconstructTree_props
  encodeWitness encodeWitness_decodes twosComplement_of_natVal_mod WOf_pos
  abs_lt_two_pow_of_natAbs eq_of_intToTwosNat_mod_eq
  from ConnLean.UpperPoly
open private lemma_translations_contact_tree from ConnLean.Section6

private abbrev upperEncodeWitness (inst : ConnLean.NormalizedConnInstance) := encodeWitness inst

namespace ConnLean

private lemma toBoolCircuit_numWires_tr {n : ℕ} (cb : CircuitBuilder n) :
    cb.toBoolCircuit.numInputs + cb.toBoolCircuit.numGates = cb.numWires := rfl

/-! ## Step 1: Packaging `connToRowSystemPoly` as a `(K + 1)`-row `WeakRowSystem` -/

/-- Package `FullCircuitResult` with the strict row at index `0` and weak rows at `1 .. K`. -/
def fullCircuitToAllWeakRow (inst : NormalizedConnInstance)
    (fc : PolyWit.FullCircuitResult inst) : WeakRowSystem :=
  have hnw : fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates = fc.cb.numWires :=
    toBoolCircuit_numWires_tr fc.cb
  let strictTerms : List (RowTermSpec (fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates)
      inst.numEdges (WOf inst)) :=
    (List.finRange inst.n).map fun m =>
      { coeffWires := fun b => ⟨fc.strictW m b, hnw ▸ fc.ltStrict m b⟩
        alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
          hnw ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }
  let weakRows : Fin (PolyWit.KRows inst) →
      List (RowTermSpec (fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates)
        inst.numEdges (WOf inst)) :=
    fun ℓ =>
      (List.finRange inst.n).map fun m =>
        { coeffWires := fun b => ⟨fc.weakW ℓ m b, hnw ▸ fc.ltWeak ℓ m b⟩
          alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
            hnw ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }
  { m := inst.numEdges
    hm := inst.numEdges_pos
    vecs := fun e => inst.edgeVec e
    circuit := fc.cb.toBoolCircuit
    accWire := ⟨fc.accW, hnw ▸ fc.ltAcc⟩
    coeffWidth := WOf inst
    k := PolyWit.KRows inst + 1
    hk := by omega
    rowTerms := Fin.cases strictTerms weakRows
    rowNonempty := fun idx => by
      refine Fin.cases ?_ (fun _ => ?_) idx <;> simp [strictTerms, weakRows] <;> exact inst.hn }

/-- Combined `(K + 1)`-row system for `NormalizedConnInstance`. -/
def connToAllWeakRow (inst : NormalizedConnInstance) : WeakRowSystem :=
  fullCircuitToAllWeakRow inst (PolyWit.buildFullCircuit inst)

/-- Bit-level encoding of `connToAllWeakRow` on `RawNormConn`. -/
def rawConnToAllWeakRowBits (x : RawNormConn) : List Bool :=
  let res := rawBuildFullCircuit x
  let P := res.1
  let fc := res.2
  let vecs := (rawAllEdges x.2).map rawEdgeToVec
  let alphaTab := rawBuildAlphaTable P
  let rowTerms := fc.2.2.1.map (rawBuildRowTerms (rpNRange P) alphaTab)
  let strictTerms := rawBuildRowTerms (rpNRange P) alphaTab fc.2.2.2
  encNat (rpM P) ++
  encList encRawIntVec2 vecs ++
  encNat fc.1.1.1 ++
  encNat fc.1.1.2 ++
  encList encUpRawGate fc.1.2.reverse ++
  encNat fc.2.1 ++
  encNat (rpW P) ++
  encNat (rpK P + 1) ++
  encList (encList encRawRowTerm) (strictTerms :: rowTerms)

private lemma toBits_tr {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (hf : PolyTM ea eb f) : PolyTM ea _root_.id (fun a => eb (f a)) :=
  PolyTM.comp hf (PolyTM.reindex (ea := eb) (eb := _root_.id) (f := eb) (fun _ => rfl))

lemma rawConnToAllWeakRowBits_polyTM :
    PolyTM encRawNormConn _root_.id rawConnToAllWeakRowBits := by
  have hres := rawBuildFullCircuit_polyTM
  have hP := PolyTM.fst_of hres
  have hfc := PolyTM.snd_of hres
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) (fun x => x.2) :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have hedges := PolyTM.comp hpolys rawAllEdges_polyTM
  have hvecsMap : PolyTM (encList encRawIntEdge) (encList encRawIntVec2) (List.map rawEdgeToVec) := by
    have hitem : PolyTM (encProd encNat encRawIntEdge) encRawIntVec2 (fun p => rawEdgeToVec p.2) :=
      PolyTM.comp' PolyTM.snd rawEdgeToVec_polyTM
    have hm := PolyTM.listMap (ea := encNat) (encB := encRawIntVec2) (f := fun _ e => rawEdgeToVec e)
      splitEncRawIntEdge hitem
    have hpair := PolyTM.pair (PolyTM.const (encList encRawIntEdge) encNat 0) (PolyTM.id (encList encRawIntEdge))
    have hcomp := PolyTM.comp' hpair hm
    exact PolyTM.of_eq (fun _ => rfl) hcomp
  have hvecs := PolyTM.comp hedges hvecsMap
  have halpha := PolyTM.comp hP rawBuildAlphaTable_polyTM
  have hNR := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  have hweak := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hfc))
  have hstrict := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hfc))
  have hrowTermsMap := PolyTM.listMap (ea := encProd (encList encNat) (encList (encList encNat)))
    (encB := encList encRawRowTerm)
    (f := fun ctx row => rawBuildRowTerms ctx.1 ctx.2 row)
    (splitEncList (splitEncList splitEncNat)) rawBuildRowTerms_polyTM
  have hrowTerms := PolyTM.comp (PolyTM.pair (PolyTM.pair hNR halpha) hweak) hrowTermsMap
  have hstrictTerms := PolyTM.comp (PolyTM.pair (PolyTM.pair hNR halpha) hstrict) rawBuildRowTerms_polyTM
  have hallRows := PolyTM.comp₂ hstrictTerms hrowTerms (PolyTM.listCons (encList encRawRowTerm))
  have hm := PolyTM.comp (g := rpM) hP rpM_polyTM
  have hcb := PolyTM.fst_of hfc
  have hnumIn := PolyTM.fst_of (PolyTM.fst_of hcb)
  have hnumG := PolyTM.snd_of (PolyTM.fst_of hcb)
  have hgates := PolyTM.comp (PolyTM.snd_of hcb) (PolyTM.listReverse splitEncUpRawGate)
  have hacc := PolyTM.fst_of (PolyTM.snd_of hfc)
  have hW := PolyTM.comp (g := rpW) hP rpW_polyTM
  have hK1 := PolyTM.comp (PolyTM.comp (g := rpK) hP rpK_polyTM) PolyTM.natSucc
  have hp1 := PolyTM.append_bits (toBits_tr hm) (toBits_tr hvecs)
  have hp2 := PolyTM.append_bits (toBits_tr hnumIn) (toBits_tr hnumG)
  have hp3 := PolyTM.append_bits (toBits_tr hgates) (toBits_tr hacc)
  have hp4 := PolyTM.append_bits (toBits_tr hW) (toBits_tr hK1)
  have h12 := PolyTM.append_bits hp1 hp2
  have h34 := PolyTM.append_bits hp3 hp4
  have h1234 := PolyTM.append_bits h12 h34
  have hall := PolyTM.append_bits h1234 (toBits_tr hallRows)
  exact PolyTM.of_eq (fun x => by
    simp only [rawConnToAllWeakRowBits, List.append_assoc, Function.comp_apply]) hall

private lemma encGate_toGate_tr {n k : ℕ} (g : RawGate)
    (hwf : match g with | .const _ => True | .not s => s < n + k | .and s₁ s₂ => s₁ < n + k ∧ s₂ < n + k) :
    encGate (CircuitBuilder.RawGate.toGate g hwf) = encUpRawGate g := by
  cases g <;> rfl

private lemma encList_map_congr_tr {α β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → β) (g : α → γ) (h : ∀ a, eb (f a) = ec (g a)) (xs : List α) :
    encList eb (xs.map f) = encList ec (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encList, h a, ih]

private lemma vecToList_encFinFun_tr {W numWires : ℕ} (f : Fin W → ℕ) (h : ∀ b, f b < numWires) :
    encList encNat (vecToList f) = encFinFun (fun i : Fin numWires => encNat i.1) (fun b => ⟨f b, h b⟩) := by
  unfold vecToList encFinFun
  rw [List.ofFn_eq_map]
  exact encList_map_congr_tr encNat (fun i : Fin numWires => encNat i.1) f (fun b => ⟨f b, h b⟩)
    (fun _ => rfl) (List.finRange W)

private lemma encBoolCircuit_toBoolCircuit_tr {n : ℕ} (cb : CircuitBuilder n) :
    encNat n ++ encNat cb.gates.size ++ encList encUpRawGate cb.gates.toList.reverse.reverse =
      encBoolCircuit cb.toBoolCircuit := by
  rw [List.reverse_reverse]
  unfold encBoolCircuit CircuitBuilder.toBoolCircuit
  dsimp only
  congr 1
  have hgen : ∀ (xs : List (Fin cb.gates.size)),
      encList (fun k : Fin cb.gates.size => encGate (CircuitBuilder.RawGate.toGate cb.gates[k.1] (cb.wf k.1 k.2))) xs =
      encList encUpRawGate (xs.map fun k => cb.gates[k.1]) := by
    intro xs; induction xs with
    | nil => rfl
    | cons k t ih =>
      simp only [List.map_cons, encList, ih]
      congr 2
      exact encGate_toGate_tr cb.gates[k.1] (cb.wf k.1 k.2)
  rw [hgen]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [Array.getElem_toList, List.getElem_map, List.getElem_finRange, Fin.val_cast]

lemma rawConnToAllWeakRowBits_eq (inst : NormalizedConnInstance) :
    rawConnToAllWeakRowBits (normConnToRaw inst) = encodeWeakRowSystem (connToAllWeakRow inst) := by
  unfold rawConnToAllWeakRowBits connToAllWeakRow fullCircuitToAllWeakRow encodeWeakRowSystem
  dsimp only
  set P := buildRawParams (normConnToRaw inst)
  set fc := PolyWit.buildFullCircuit inst
  have hfc : (rawBuildFullCircuit (normConnToRaw inst)).2 =
      (ofCB fc.cb, (fc.accW, (vec3ToList fc.weakW, vec2ToList fc.strictW))) :=
    rawBuildFullCircuit_ofCB inst
  have hPeq : (rawBuildFullCircuit (normConnToRaw inst)).1 = P := rfl
  rw [hfc, hPeq]
  dsimp only [ofCB]
  obtain ⟨_, hM, _, hK, _, _, _, _, hW, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, hMR, _, _, _, _, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hm_eq : rpM P = inst.numEdges := hM
  have hvecs_eq : encList encRawIntVec2 ((rawAllEdges (normConnToRaw inst).2).map rawEdgeToVec) =
      encFinFun encIntVec2 (fun e => inst.edgeVec e) := by
    rw [rawAllEdges_eq inst]
    unfold encFinFun
    rw [List.ofFn_eq_map, List.map_map]
    have hlen : inst.allEdges = (List.finRange inst.allEdges.length).map inst.allEdges.get := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hlen]
    rw [List.map_map]
    exact encList_map_congr_tr encRawIntVec2 encIntVec2 _ _ (fun _ => rfl) _
  have hcirc_eq := encBoolCircuit_toBoolCircuit_tr fc.cb
  have halpha : rawBuildAlphaTable P =
      vec2ToList (fun m : Fin inst.n => fun e : Fin inst.numEdges => PolyWit.alphaWireIdx inst m e) := by
    unfold rawBuildAlphaTable vec2ToList
    rw [show rpNRange P = List.range inst.n from hNR, show rpMRange P = List.range inst.numEdges from hMR]
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      unfold vecToList
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        exact rawAlphaWireIdx_eq inst ⟨i, hi⟩ ⟨j, hj⟩
  have hfr : (List.finRange inst.n).map Fin.val = List.range inst.n := by
    apply List.ext_getElem <;> simp
  have hterms_eq : ∀ (ws : Fin inst.n → Fin (WOf inst) → ℕ)
      (hlt : ∀ m b, ws m b < fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates),
      encList encRawRowTerm (rawBuildRowTerms (rpNRange P) (rawBuildAlphaTable P) (vec2ToList ws)) =
      encList encRowTermSpec ((List.finRange inst.n).map fun m =>
        { coeffWires := fun b => ⟨ws m b, hlt m b⟩
          alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
            toBoolCircuit_numWires_tr fc.cb ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }) := by
    intro ws hlt
    rw [halpha, show rpNRange P = List.range inst.n from hNR, ← hfr]
    unfold rawBuildRowTerms
    rw [List.map_map]
    refine encList_map_congr_tr encRawRowTerm encRowTermSpec _ _ (fun m => ?_) (List.finRange inst.n)
    dsimp only [Function.comp_apply, encRawRowTerm, encRowTermSpec]
    rw [vec2ToList_getD ws m, vec2ToList_getD (fun m e => PolyWit.alphaWireIdx inst m e) m]
    congr 1
    · exact vecToList_encFinFun_tr (ws m) (hlt m)
    · exact vecToList_encFinFun_tr (fun e => PolyWit.alphaWireIdx inst m e)
        (fun e => toBoolCircuit_numWires_tr fc.cb ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e)
  have hweak_eq : encList (encList encRawRowTerm)
      ((vec3ToList fc.weakW).map (rawBuildRowTerms (rpNRange P) (rawBuildAlphaTable P))) =
      encFinFun (encList encRowTermSpec) (fun ℓ =>
        (List.finRange inst.n).map fun m =>
          { coeffWires := fun b => ⟨fc.weakW ℓ m b, toBoolCircuit_numWires_tr fc.cb ▸ fc.ltWeak ℓ m b⟩
            alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
              toBoolCircuit_numWires_tr fc.cb ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }) := by
    unfold vec3ToList encFinFun
    rw [List.ofFn_eq_map, List.map_map]
    exact encList_map_congr_tr (encList encRawRowTerm) (encList encRowTermSpec) _ _
      (fun ℓ => hterms_eq (fc.weakW ℓ) (fun m b => toBoolCircuit_numWires_tr fc.cb ▸ fc.ltWeak ℓ m b))
      (List.finRange (PolyWit.KRows inst))
  have hstrict_eq := hterms_eq fc.strictW (fun m b => toBoolCircuit_numWires_tr fc.cb ▸ fc.ltStrict m b)
  have hcons_ofFn : ∀ {k : ℕ} {α : Type} (e : α → List Bool) (x0 : α) (f : Fin k → α),
      encFinFun e (Fin.cases x0 f) = true :: (e x0 ++ encFinFun e f) := by
    intro k α e x0 f
    unfold encFinFun
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero, encList]
    rfl
  rw [hm_eq, hW, hK, hvecs_eq, hcons_ofFn]
  simp only [encList, hstrict_eq, hweak_eq, List.append_assoc]
  rw [← List.append_assoc (encNat (PolyWit.witnessLen inst)),
    ← List.append_assoc (encNat (PolyWit.witnessLen inst) ++ encNat fc.cb.gates.size), hcirc_eq]

theorem connToAllWeakRow_polyTM :
    PolyTM encodeNormalizedConn encodeWeakRowSystem connToAllWeakRow := by
  obtain ⟨m⟩ := rawConnToAllWeakRowBits_polyTM
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun inst => ?_⟩⟩
  rw [encodeNormalizedConn_eq_raw inst, ← rawConnToAllWeakRowBits_eq inst]
  exact m.outputsFun (normConnToRaw inst)

/-! ## Step 2: Checking `decZ` Positivity (`re > 0` and `im = 0`) in `PolyTM` -/

open WeakRowNP

/-- Check that every `z_j` decoded from `w` has `re > 0` and `im = 0`. -/
def rawZPosCheck (p : RawNormConn × List Bool) : Bool :=
  let P := buildRawParams p.1
  (rawZReTable P).all (fun ws => decide (0 < twosRev (wireBits p.2 ws).reverse)) &&
  (rawZImTable P).all (fun ws => twosRev (wireBits p.2 ws).reverse == 0)

lemma rawZPosCheck_polyTM :
    PolyTM (encProd encRawNormConn (encList encBool)) encBool rawZPosCheck := by
  let E := encProd encRawNormConn (encList encBool)
  have hP : PolyTM E encRawParams (fun p => buildRawParams p.1) :=
    PolyTM.comp' PolyTM.fst buildRawParams_polyTM
  have hw : PolyTM E (encList encBool) Prod.snd := PolyTM.snd
  have hzReTab : PolyTM E (encList (encList encNat)) (fun p => rawZReTable (buildRawParams p.1)) :=
    PolyTM.comp' hP rawZReTable_polyTM
  have hzImTab : PolyTM E (encList (encList encNat)) (fun p => rawZImTable (buildRawParams p.1)) :=
    PolyTM.comp' hP rawZImTable_polyTM
  let itemVal : List Bool × List ℕ → ℤ := fun q => twosRev (wireBits q.1 q.2).reverse
  have hitemVal : PolyTM (encProd (encList encBool) (encList encNat)) encInt itemVal :=
    PolyTM.comp' (PolyTM.comp' wireBits_polyTM (PolyTM.listReverse splitEncBool)) twosRev_polyTM
  have hposPred : PolyTM (encProd (encList encBool) (encList encNat)) encBool
      (fun q => decide (0 < itemVal q)) :=
    PolyTM.comp₂ (PolyTM.const _ encInt 0) hitemVal PolyTM.intBlt
  have hzeroPred : PolyTM (encProd (encList encBool) (encList encNat)) encBool
      (fun q => itemVal q == 0) :=
    PolyTM.comp₂ hitemVal (PolyTM.const _ encInt 0) PolyTM.intBeq
  have hallOf : ∀ {pred : List Bool × List ℕ → Bool},
      PolyTM (encProd (encList encBool) (encList encNat)) encBool pred →
      PolyTM (encProd (encList encBool) (encList (encList encNat))) encBool
        (fun q => q.2.all (fun ws => pred (q.1, ws))) := by
    intro pred hpred
    have hstep : PolyTM (encProd (encList encBool) (encProd encBool (encList encNat))) encBool
        (fun t => t.2.1 && pred (t.1, t.2.2)) :=
      PolyTM.comp₂
        (PolyTM.fst_of (PolyTM.snd (eb := encList encBool) (ec := encProd encBool (encList encNat))))
        (PolyTM.comp'
          (PolyTM.pair (PolyTM.fst (eb := encList encBool) (ec := encProd encBool (encList encNat)))
            (PolyTM.snd_of (PolyTM.snd (eb := encList encBool) (ec := encProd encBool (encList encNat)))))
          hpred)
        PolyTM.band
    have hfold := PolyTM.listFoldl_on (eg := encProd (encList encBool) (encList (encList encNat)))
      (ea := encList encBool) (es := encBool) (encA := encList encNat)
      (splitEncList splitEncNat) PolyTM.fst (PolyTM.const _ encBool true) PolyTM.snd hstep
      (Polynomial.C 2) (fun _ _ _ => by simp [encBool])
    refine PolyTM.of_eq (fun q => ?_) hfold
    have hgen : ∀ (l : List (List ℕ)) (acc : Bool),
        l.foldl (fun b ws => b && pred (q.1, ws)) acc = (acc && l.all (fun ws => pred (q.1, ws))) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons a t ih => intro acc; simp [List.foldl_cons, ih, Bool.and_assoc]
    simpa using hgen q.2 true
  have hReAll := PolyTM.comp' (PolyTM.pair hw hzReTab) (hallOf hposPred)
  have hImAll := PolyTM.comp' (PolyTM.pair hw hzImTab) (hallOf hzeroPred)
  have hboth := PolyTM.comp₂ hReAll hImAll PolyTM.band
  exact PolyTM.of_eq (fun _ => rfl) hboth

/-- Typed wrapper for `rawZPosCheck`. -/
def zPosCheck (p : NormalizedConnInstance × List Bool) : Bool :=
  rawZPosCheck (normConnToRaw p.1, p.2)

lemma zPosCheck_polyTM :
    PolyTM (encProd encodeNormalizedConn _root_.id) encBool zPosCheck := by
  have hin : PolyTM (encProd encodeNormalizedConn _root_.id)
      (encProd encRawNormConn (encList encBool))
      (Prod.map normConnToRaw (_root_.id : List Bool → List Bool)) :=
    PolyTM.prodMap (PolyTM.reindex encodeNormalizedConn_eq_raw) bits_to_boolList
  have hcomp := PolyTM.comp' hin rawZPosCheck_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hcomp

lemma zPosCheck_iff_decZ (inst : NormalizedConnInstance) (w : List Bool)
    (_hlen : w.length = PolyWit.witnessLen inst) :
    zPosCheck (inst, w) = true ↔
      ∀ j : Fin inst.n,
        0 < (PolyWit.decZ inst (fun i => w.getD i.1 false) j).re ∧
        (PolyWit.decZ inst (fun i => w.getD i.1 false) j).im = 0 := by
  let wf : Fin (PolyWit.witnessLen inst) → Bool := fun i => w.getD i.1 false
  change zPosCheck (inst, w) = true ↔
    ∀ j : Fin inst.n, 0 < (PolyWit.decZ inst wf j).re ∧ (PolyWit.decZ inst wf j).im = 0
  unfold zPosCheck rawZPosCheck
  dsimp only
  rw [rawZReTable_eq inst, rawZImTable_eq inst]
  let cb0 := CircuitBuilder.empty (PolyWit.witnessLen inst)
  have hnum0 : cb0.numWires = PolyWit.witnessLen inst := rfl
  have hW : 0 < WOf inst := WOf_pos inst
  have hReVal : ∀ j : Fin inst.n,
      twosRev (wireBits w (vecToList (PolyWit.zReWires inst j))).reverse =
        (PolyWit.decZ inst wf j).re := by
    intro j
    have hwb : wireBits w (vecToList (PolyWit.zReWires inst j)) =
        List.ofFn (fun b : Fin (WOf inst) =>
          cb0.eval wf (PolyWit.zReWires inst j b) (PolyWit.zReWires_lt inst cb0 j b)) := by
      unfold wireBits vecToList
      rw [List.map_map, ← List.ofFn_eq_map]
      congr 1; funext b
      have hlt : PolyWit.zReWires inst j b < PolyWit.witnessLen inst :=
        hnum0 ▸ PolyWit.zReWires_lt inst cb0 j b
      have hev : cb0.eval wf (PolyWit.zReWires inst j b) (PolyWit.zReWires_lt inst cb0 j b) =
          wf ⟨PolyWit.zReWires inst j b, hlt⟩ :=
        CircuitBuilder.eval_input cb0 wf _ hlt
      rw [hev]; rfl
    rw [hwb, twosRev_ofFn]
    have hcor := PolyWit.eval_zReWires inst cb0 j wf
    have hbnd := PolyWit.decZ_bounds inst wf j
    have hBzW : BzOf inst < WOf inst - 1 := by unfold WOf BaOf BbOf BxOf BzOf; omega
    have hpow : (2 : ℤ) ^ BzOf inst ≤ (2 : ℤ) ^ (WOf inst - 1) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hBzW)
    exact twosComplement_of_natVal_mod hW (by linarith) (by linarith) hcor
  have hImVal : ∀ j : Fin inst.n,
      twosRev (wireBits w (vecToList (PolyWit.zImWires inst j))).reverse =
        (PolyWit.decZ inst wf j).im := by
    intro j
    have hwb : wireBits w (vecToList (PolyWit.zImWires inst j)) =
        List.ofFn (fun b : Fin (WOf inst) =>
          cb0.eval wf (PolyWit.zImWires inst j b) (PolyWit.zImWires_lt inst cb0 j b)) := by
      unfold wireBits vecToList
      rw [List.map_map, ← List.ofFn_eq_map]
      congr 1; funext b
      have hlt : PolyWit.zImWires inst j b < PolyWit.witnessLen inst :=
        hnum0 ▸ PolyWit.zImWires_lt inst cb0 j b
      have hev : cb0.eval wf (PolyWit.zImWires inst j b) (PolyWit.zImWires_lt inst cb0 j b) =
          wf ⟨PolyWit.zImWires inst j b, hlt⟩ :=
        CircuitBuilder.eval_input cb0 wf _ hlt
      rw [hev]; rfl
    rw [hwb, twosRev_ofFn]
    have hcor := PolyWit.eval_zImWires inst cb0 j wf
    have hbnd := PolyWit.decZ_bounds inst wf j
    have hBzW : BzOf inst < WOf inst - 1 := by unfold WOf BaOf BbOf BxOf BzOf; omega
    have hpow : (2 : ℤ) ^ BzOf inst ≤ (2 : ℤ) ^ (WOf inst - 1) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hBzW)
    exact twosComplement_of_natVal_mod hW (by linarith) (by linarith) hcor
  simp only [Bool.and_eq_true, List.all_eq_true, vec2ToList, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, beq_iff_eq]
  simp only [hReVal, hImVal]
  exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-! ## Step 3: Exact Integer Square-Root Sum Evaluation on `PlanarSqrtSum` Queries -/

private lemma splitEncPlanarSqrtSumTerm_tr : HasPolySplitter encPlanarSqrtSumTerm := by
  have h : HasPolySplitter (fun p : ℤ × (ℤ × ℤ) => encInt p.1 ++ (encInt p.2.1 ++ encInt p.2.2)) :=
    splitEncInt.append (splitEncInt.append splitEncInt)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time,
    fun p => m.outputsFun ((p.1.coeff, (p.1.a, p.1.b)), p.2)⟩⟩

private lemma splitEncodePlanarSqrtSum_tr : HasPolySplitter encodePlanarSqrtSum := by
  have h : HasPolySplitter (encList encPlanarSqrtSumTerm) :=
    splitEncList splitEncPlanarSqrtSumTerm_tr
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun (p.1.terms, p.2)⟩⟩

/-- Fold step checking that `a² + b²` is a perfect square `s²` and accumulating `coeff * s`. -/
def intSqrtTermStep (st : Bool × ℤ) (t : RawSqrtTerm) : Bool × ℤ :=
  let N := t.2.1.natAbs * t.2.1.natAbs + t.2.2.natAbs * t.2.2.natAbs
  let s := Nat.sqrt N
  (st.1 && (s * s == N), st.2 + t.1 * (s : ℤ))

def evalRawIntQuery (ts : List RawSqrtTerm) : Bool × ℤ :=
  ts.foldl intSqrtTermStep (true, 0)

lemma intSqrtTermStep_size (st : Bool × ℤ) (t : RawSqrtTerm) :
    (intSqrtTermStep st t).2.natAbs ≤
      st.2.natAbs + (t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs)) := by
  unfold intSqrtTermStep
  dsimp only
  set N := t.2.1.natAbs * t.2.1.natAbs + t.2.2.natAbs * t.2.2.natAbs
  have hs_le : Nat.sqrt N ≤ t.2.1.natAbs + t.2.2.natAbs := by
    by_contra hgt
    have hge : t.2.1.natAbs + t.2.2.natAbs + 1 ≤ Nat.sqrt N := by omega
    have hmul := Nat.mul_le_mul hge hge
    have hsq := Nat.sqrt_le N
    have hexp : (t.2.1.natAbs + t.2.2.natAbs + 1) * (t.2.1.natAbs + t.2.2.natAbs + 1) =
        N + 2 * t.2.1.natAbs * t.2.2.natAbs + 2 * t.2.1.natAbs + 2 * t.2.2.natAbs + 1 := by
      dsimp only [N]; ring
    omega
  have h1 := Int.natAbs_add_le st.2 (t.1 * (Nat.sqrt N : ℤ))
  have h2 : (t.1 * (Nat.sqrt N : ℤ)).natAbs = t.1.natAbs * Nat.sqrt N := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h3 : t.1.natAbs * Nat.sqrt N ≤ t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs) :=
    Nat.mul_le_mul_left _ hs_le
  omega

lemma foldl_intSqrtTermStep_natAbs (ts : List RawSqrtTerm) (st : Bool × ℤ) :
    (ts.foldl intSqrtTermStep st).2.natAbs ≤
      st.2.natAbs + (ts.map fun t => t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs)).sum := by
  induction ts generalizing st with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (intSqrtTermStep st t)
    have h2 := intSqrtTermStep_size st t
    omega

lemma rawSqrtTerm_prod_bitLen_le (t : RawSqrtTerm) :
    natBitLen (t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs)) ≤ 2 * (encRawSqrtTerm t).length := by
  have hlen : (encRawSqrtTerm t).length =
      (encInt t.1).length + (encInt t.2.1).length + (encInt t.2.2).length := by
    simp [encRawSqrtTerm, encIntPair, List.length_append]; omega
  have hc : natBitLen t.1.natAbs < (encInt t.1).length := by
    rw [encInt_length_eq]; have := natBitLen_le_encNat_length t.1.natAbs; omega
  have ha : natBitLen t.2.1.natAbs < (encInt t.2.1).length := by
    rw [encInt_length_eq]; have := natBitLen_le_encNat_length t.2.1.natAbs; omega
  have hb : natBitLen t.2.2.natAbs < (encInt t.2.2).length := by
    rw [encInt_length_eq]; have := natBitLen_le_encNat_length t.2.2.natAbs; omega
  have h1 := natBitLen_mul_le' t.1.natAbs (t.2.1.natAbs + t.2.2.natAbs)
  have h2 := natBitLen_add_le' t.2.1.natAbs t.2.2.natAbs
  omega

lemma list_sum_bitLen_le {α : Type} (f : α → ℕ) (l : List α) :
    natBitLen (l.map f).sum ≤ l.length + (l.map fun x => natBitLen (f x)).sum + 1 := by
  induction l with
  | nil => simp [natBitLen]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := natBitLen_add_le' (f a) (t.map f).sum
    omega

lemma evalRawIntQuery_polyTM :
    PolyTM (encList encRawSqrtTerm) (encProd encBool encInt) evalRawIntQuery := by
  let eU : Unit → List Bool := fun _ => []
  let eS := encProd encBool encInt
  let E := encProd eU (encProd eS encRawSqrtTerm)
  have hsnd : PolyTM E (encProd eS encRawSqrtTerm) Prod.snd :=
    PolyTM.snd (eb := eU) (ec := encProd eS encRawSqrtTerm)
  have hst : PolyTM E eS (fun q => q.2.1) := PolyTM.fst_of hsnd
  have ht : PolyTM E encRawSqrtTerm (fun q => q.2.2) := PolyTM.snd_of hsnd
  have hok : PolyTM E encBool (fun q => q.2.1.1) := PolyTM.fst_of hst
  have hacc : PolyTM E encInt (fun q => q.2.1.2) := PolyTM.snd_of hst
  have hc : PolyTM E encInt (fun q => q.2.2.1) := PolyTM.comp' ht rawSqrtTerm_coeff_polyTM
  have hab : PolyTM E encIntPair (fun q => q.2.2.2) := PolyTM.comp' ht rawSqrtTerm_ab_polyTM
  have ha : PolyTM E encNat (fun q => q.2.2.2.1.natAbs) :=
    PolyTM.comp' (PolyTM.comp' hab intPair_fst_polyTM) PolyTM.intNatAbs
  have hb : PolyTM E encNat (fun q => q.2.2.2.2.natAbs) :=
    PolyTM.comp' (PolyTM.comp' hab intPair_snd_polyTM) PolyTM.intNatAbs
  have hN : PolyTM E encNat
      (fun q => q.2.2.2.1.natAbs * q.2.2.2.1.natAbs + q.2.2.2.2.natAbs * q.2.2.2.2.natAbs) :=
    PolyTM.comp₂ (PolyTM.comp' ha PolyTM.natSq) (PolyTM.comp' hb PolyTM.natSq) PolyTM.natAdd
  have hs : PolyTM E encNat
      (fun q => Nat.sqrt (q.2.2.2.1.natAbs * q.2.2.2.1.natAbs + q.2.2.2.2.natAbs * q.2.2.2.2.natAbs)) :=
    PolyTM.comp' hN PolyTM.natSqrt
  have hsqOk : PolyTM E encBool (fun q =>
      let N := q.2.2.2.1.natAbs * q.2.2.2.1.natAbs + q.2.2.2.2.natAbs * q.2.2.2.2.natAbs
      Nat.sqrt N * Nat.sqrt N == N) :=
    PolyTM.comp₂ (PolyTM.comp' hs PolyTM.natSq) hN PolyTM.natBeq
  have hsInt : PolyTM E encInt
      (fun q => (Nat.sqrt (q.2.2.2.1.natAbs * q.2.2.2.1.natAbs + q.2.2.2.2.natAbs * q.2.2.2.2.natAbs) : ℤ)) :=
    PolyTM.comp' hs PolyTM.intOfNat
  have hstep : PolyTM E eS (fun q => intSqrtTermStep q.2.1 q.2.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.pair (PolyTM.comp₂ hok hsqOk PolyTM.band)
        (PolyTM.comp₂ hacc (PolyTM.comp₂ hc hsInt PolyTM.intMul) PolyTM.intAdd))
  refine PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listFoldl_on (eg := encList encRawSqrtTerm) (ea := eU)
      (es := eS) (encA := encRawSqrtTerm) splitEncRawSqrtTerm
      (PolyTM.const _ _ ()) (PolyTM.const _ eS (true, 0)) (PolyTM.id _) hstep
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 16) ?_)
  intro l k _
  set res := (l.take k).foldl intSqrtTermStep (true, 0)
  have h1 := foldl_intSqrtTermStep_natAbs (l.take k) (true, 0)
  have hbit := list_sum_bitLen_le (fun t : RawSqrtTerm => t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs)) (l.take k)
  have hsum_enc : ((l.take k).map fun t => natBitLen (t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs))).sum ≤
      2 * (encList encRawSqrtTerm l).length := by
    have hsub := sum_map_take_le (fun t : RawSqrtTerm => natBitLen (t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs))) l k
    have hall_le : ∀ xs : List RawSqrtTerm,
        (xs.map fun t => natBitLen (t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs))).sum ≤
          2 * (encList encRawSqrtTerm xs).length := by
      intro xs; induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
        have := rawSqrtTerm_prod_bitLen_le a
        omega
    exact le_trans hsub (hall_le l)
  have hlen_take : (l.take k).length ≤ (encList encRawSqrtTerm l).length := by
    have := encList_length_ge encRawSqrtTerm l
    rw [List.length_take]; omega
  have hnb_res : natBitLen res.2.natAbs ≤ 3 * (encList encRawSqrtTerm l).length + 2 := by
    have hle : res.2.natAbs ≤ ((l.take k).map fun t => t.1.natAbs * (t.2.1.natAbs + t.2.2.natAbs)).sum := by
      simpa using h1
    exact le_trans (natBitLen_mono' hle) (by omega)
  change (encProd encBool encInt res).length ≤ _
  rw [encProd_length, encInt_length_eq]
  have henc := encNat_length_le res.2.natAbs
  simp only [encBool, List.length_cons, List.length_nil, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Typed integer square-root query evaluator. -/
def evalIntQuery (q : PlanarSqrtSumInstance) : Bool × ℤ :=
  evalRawIntQuery (q.terms.map toRawSqrtTerm)

lemma evalIntQuery_polyTM : PolyTM encodePlanarSqrtSum (encProd encBool encInt) evalIntQuery := by
  have h0 : PolyTM encodePlanarSqrtSum (encList encRawSqrtTerm)
      (fun q => q.terms.map toRawSqrtTerm) :=
    PolyTM.reindex encodePlanarSqrtSum_eq_raw
  have hcomp := PolyTM.comp' h0 evalRawIntQuery_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hcomp

lemma evalIntQuery_sound (q : PlanarSqrtSumInstance)
    (h : (evalIntQuery q).1 = true) :
    (q.terms.map fun t => (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum =
      ((evalIntQuery q).2 : ℝ) := by
  unfold evalIntQuery evalRawIntQuery at h ⊢
  suffices hgen : ∀ (ts : List PlanarSqrtSumTerm) (st : Bool × ℤ),
      ((ts.map toRawSqrtTerm).foldl intSqrtTermStep st).1 = true →
      st.1 = true ∧
      (((ts.map toRawSqrtTerm).foldl intSqrtTermStep st).2 : ℝ) =
        (st.2 : ℝ) + (ts.map fun t => (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum by
    have ⟨_, heq⟩ := hgen q.terms (true, 0) h
    simpa using heq.symm
  intro ts
  induction ts with
  | nil => intro st hst; exact ⟨hst, by simp⟩
  | cons t rest ih =>
    intro st hst
    simp only [List.map_cons, List.foldl_cons] at hst ⊢
    obtain ⟨hst1, hsum⟩ := ih (intSqrtTermStep st (toRawSqrtTerm t)) hst
    set N := t.a.natAbs * t.a.natAbs + t.b.natAbs * t.b.natAbs
    have hst1' : st.1 = true ∧ Nat.sqrt N * Nat.sqrt N = N := by
      simpa [intSqrtTermStep, toRawSqrtTerm, N, Bool.and_eq_true, beq_iff_eq] using hst1
    have hstep2 : (intSqrtTermStep st (toRawSqrtTerm t)).2 = st.2 + t.coeff * (Nat.sqrt N : ℤ) := rfl
    have hNR : (N : ℝ) = (t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2 := by
      have ha : ((t.a.natAbs : ℝ) * (t.a.natAbs : ℝ)) = (t.a : ℝ) ^ 2 := by
        have hZ : ((t.a.natAbs : ℤ) : ℝ) = |(t.a : ℝ)| := by exact_mod_cast Int.natCast_natAbs t.a
        rw [show (t.a.natAbs : ℝ) = |(t.a : ℝ)| by exact hZ, ← sq, sq_abs]
      have hb : ((t.b.natAbs : ℝ) * (t.b.natAbs : ℝ)) = (t.b : ℝ) ^ 2 := by
        have hZ : ((t.b.natAbs : ℤ) : ℝ) = |(t.b : ℝ)| := by exact_mod_cast Int.natCast_natAbs t.b
        rw [show (t.b.natAbs : ℝ) = |(t.b : ℝ)| by exact hZ, ← sq, sq_abs]
      dsimp only [N]
      push_cast
      linarith
    have hsqR : ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2) = ((Nat.sqrt N : ℝ) ^ 2) := by
      rw [← hNR]
      have hcast : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hst1'.2
      rw [← hcast]
      push_cast; ring
    have hsqrt : Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2) = (Nat.sqrt N : ℝ) := by
      rw [hsqR, Real.sqrt_sq (Nat.cast_nonneg _)]
    refine ⟨hst1'.1, ?_⟩
    rw [hsum, hstep2, hsqrt, List.sum_cons]
    push_cast; ring

lemma evalIntQuery_complete (q : PlanarSqrtSumInstance)
    (hsq : ∀ t ∈ q.terms, ∃ s : ℕ, t.a.natAbs * t.a.natAbs + t.b.natAbs * t.b.natAbs = s * s) :
    (evalIntQuery q).1 = true ∧
    ((evalIntQuery q).2 : ℝ) =
      (q.terms.map fun t => (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum := by
  have h1 : (evalIntQuery q).1 = true := by
    unfold evalIntQuery evalRawIntQuery
    suffices ∀ (ts : List PlanarSqrtSumTerm) (acc : ℤ),
        (∀ t ∈ ts, ∃ s : ℕ, t.a.natAbs * t.a.natAbs + t.b.natAbs * t.b.natAbs = s * s) →
        ((ts.map toRawSqrtTerm).foldl intSqrtTermStep (true, acc)).1 = true by
      exact this q.terms 0 hsq
    intro ts
    induction ts with
    | nil => intro acc _; rfl
    | cons t rest ih =>
      intro acc hts
      obtain ⟨s, hs⟩ := hts t List.mem_cons_self
      have hstep : (intSqrtTermStep (true, acc) (toRawSqrtTerm t)).1 = true := by
        unfold intSqrtTermStep toRawSqrtTerm
        dsimp only
        rw [hs, Nat.sqrt_eq]
        simp
      simp only [List.map_cons, List.foldl_cons]
      have hpair : intSqrtTermStep (true, acc) (toRawSqrtTerm t) =
          (true, (intSqrtTermStep (true, acc) (toRawSqrtTerm t)).2) :=
        Prod.ext hstep rfl
      rw [hpair]
      exact ih _ (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
  exact ⟨h1, (evalIntQuery_sound q h1).symm⟩

/-- Check `qs = q₀ :: qRest` with `evalIntQuery q₀ > 0` and `evalIntQuery q ≥ 0` on `qRest`. -/
def checkIntQueries (qs : List PlanarSqrtSumInstance) : Bool :=
  match qs with
  | [] => false
  | q₀ :: qRest =>
    let r₀ := evalIntQuery q₀
    r₀.1 && decide (0 < r₀.2) &&
      qRest.all (fun q => let r := evalIntQuery q; r.1 && decide (0 ≤ r.2))

lemma checkIntQueries_polyTM : PolyTM (encList encodePlanarSqrtSum) encBool checkIntQueries := by
  let E := encList encodePlanarSqrtSum
  let eU : Unit → List Bool := fun _ => []
  have hnil : PolyTM E encBool (fun qs => qs.length == 0) :=
    PolyTM.comp₂ (PolyTM.listLen splitEncodePlanarSqrtSum_tr) (PolyTM.const E encNat 0) PolyTM.natBeq
  let dflt : PlanarSqrtSumInstance := ⟨[]⟩
  have hhead : PolyTM E encodePlanarSqrtSum (fun qs => qs.headD dflt) :=
    PolyTM.listHeadD splitEncodePlanarSqrtSum_tr dflt
  have htail : PolyTM E E List.tail := PolyTM.listTail splitEncodePlanarSqrtSum_tr
  have hr0 := PolyTM.comp' hhead evalIntQuery_polyTM
  have h0ok := PolyTM.comp₂ (PolyTM.fst_of hr0)
    (PolyTM.comp₂ (PolyTM.const E encInt 0) (PolyTM.snd_of hr0) PolyTM.intBlt) PolyTM.band
  have hpred : PolyTM encodePlanarSqrtSum encBool
      (fun q => let r := evalIntQuery q; r.1 && decide (0 ≤ r.2)) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp₂ (PolyTM.fst_of evalIntQuery_polyTM)
        (PolyTM.comp₂ (PolyTM.const _ encInt 0) (PolyTM.snd_of evalIntQuery_polyTM) PolyTM.intBle)
        PolyTM.band)
  have hstep : PolyTM (encProd eU (encProd encBool encodePlanarSqrtSum)) encBool
      (fun t => t.2.1 && (let r := evalIntQuery t.2.2; r.1 && decide (0 ≤ r.2))) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp₂
        (PolyTM.fst_of (PolyTM.snd (eb := eU) (ec := encProd encBool encodePlanarSqrtSum)))
        (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd (eb := eU) (ec := encProd encBool encodePlanarSqrtSum))) hpred)
        PolyTM.band)
  have hfold := PolyTM.listFoldl_on (eg := E) (ea := eU)
    (es := encBool) (encA := encodePlanarSqrtSum) splitEncodePlanarSqrtSum_tr
    (PolyTM.const _ _ ()) (PolyTM.const _ encBool true) htail hstep
    (Polynomial.C 2) (fun _ _ _ => by simp [encBool])
  have hnonempty := PolyTM.comp₂ h0ok hfold PolyTM.band
  refine PolyTM.of_eq (fun qs => ?_) (PolyTM.ite hnil (PolyTM.const E encBool false) hnonempty)
  cases qs with
  | nil => rfl
  | cons q₀ qRest =>
    have hgen : ∀ (l : List PlanarSqrtSumInstance) (acc : Bool),
        l.foldl (fun b q => b && (let r := evalIntQuery q; r.1 && decide (0 ≤ r.2))) acc =
          (acc && l.all (fun q => let r := evalIntQuery q; r.1 && decide (0 ≤ r.2))) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons a t ih => intro acc; simp [List.foldl_cons, ih, Bool.and_assoc]
    simp [checkIntQueries, hgen]

/-! ## Step 4: Verifier and Main Theorem `translations_in_np_tm` -/

/-- Complete `PolyTM` verifier for `ConnTranslationAccepted` on `NormalizedConnInstance`. -/
noncomputable def verifyNormTransTM (p : NormalizedConnInstance × List Bool) : Bool :=
  zPosCheck p &&
    (weakRowGen (connToAllWeakRow p.1, p.2)).elim false checkIntQueries

lemma verifyNormTransTM_polyTM :
    PolyTM (encProd encodeNormalizedConn _root_.id) encBool verifyNormTransTM := by
  let E := encProd encodeNormalizedConn _root_.id
  let eU : Unit → List Bool := fun _ => []
  have hwrs : PolyTM E (encProd encodeWeakRowSystem _root_.id)
      (fun p => (connToAllWeakRow p.1, p.2)) :=
    PolyTM.prodMap connToAllWeakRow_polyTM (PolyTM.id _root_.id)
  have hgen := PolyTM.comp' hwrs weakRowGen_polyTM
  have hopt := PolyTM.optionElim (ea := eU)
    (encA := encList encodePlanarSqrtSum) (eb := encBool)
    (fNone := fun _ => false) (fSome := fun q => checkIntQueries q.2)
    (PolyTM.const _ _ false)
    (PolyTM.comp' (PolyTM.snd (eb := eU) (ec := encList encodePlanarSqrtSum)) checkIntQueries_polyTM)
  have hqs := PolyTM.comp' (PolyTM.pair (PolyTM.const E eU ()) hgen) hopt
  have hboth := PolyTM.comp₂ zPosCheck_polyTM hqs PolyTM.band
  exact PolyTM.of_eq (fun _ => rfl) hboth

private lemma unitRot_eq_one_of_pos_re_im_zero (g : GaussianInt) (hre : 0 < g.re) (him : g.im = 0) :
    g.unitRot = 1 := by
  have htc : g.toComplex = ((g.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [GaussianInt.toComplex, him]
  have hreR : (0 : ℝ) < (g.re : ℝ) := by exact_mod_cast hre
  unfold GaussianInt.unitRot
  rw [htc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hreR]
  exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hreR))

private lemma stdZ_pos_re_im_zero_of_aligns_one {inst : NormalizedConnInstance}
    (T : ContactTree inst) (halign : T.Aligns (fun _ => 1)) (j : Fin inst.n) :
    0 < (T.stdZ j).re ∧ (T.stdZ j).im = 0 := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj; simp [ContactTree.stdZ_root]
  · have hlt := T.depth_parent_lt j hj
    obtain ⟨ihRe, ihIm⟩ := stdZ_pos_re_im_zero_of_aligns_one T halign (T.parent j)
    have hanti : isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true := by
      rw [isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero]
      rcases halign.2.2 j hj with ⟨lam, hlam, heq⟩
      exact ⟨lam, hlam, by simpa [GaussianInt.toComplex_one] using heq⟩
    unfold isAntiparallel at hanti
    simp only [decide_eq_true_eq] at hanti
    rw [ContactTree.stdZ_child T j hj]
    unfold ContactTree.psiEdge ContactTree.chiEdge at hanti ⊢
    set zp := T.stdZ (T.parent j)
    set u := ((inst.pieces (T.parent j)).edges.get (T.parentEdge j)).vec
    set v := ((inst.pieces j).edges.get (T.childEdge j)).vec
    refine ⟨?_, ?_⟩
    · simp only [GaussianInt.neg_re, GaussianInt.mul_re, GaussianInt.mul_im,
        GaussianInt.conj_re, GaussianInt.conj_im, ihIm]
      nlinarith [hanti.2]
    · simp only [GaussianInt.neg_im, GaussianInt.mul_re, GaussianInt.mul_im,
        GaussianInt.conj_re, GaussianInt.conj_im, ihIm]
      nlinarith [hanti.1]
termination_by T.depth j

private lemma prodSelected_normSq_isSquare {inst : NormalizedConnInstance}
    (T : ContactTree inst) (m : Fin inst.n)
    (hre : 0 < (T.stdZ m).re) (him : (T.stdZ m).im = 0) :
    ∃ s : ℕ,
      (prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m)).a.natAbs *
        (prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m)).a.natAbs +
      (prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m)).b.natAbs *
        (prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m)).b.natAbs = s * s := by
  set p := prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m)
  have h1 := norm_stdZ_eq_treeKappa_treeAlpha T m
  rw [← prodSelectedIntVec2_len (fun e => inst.edgeVec e) (treeAlpha T m)] at h1
  have htc : ‖(T.stdZ m).toComplex‖ = ((T.stdZ m).re.natAbs : ℝ) := by
    have hc : (T.stdZ m).toComplex = (((T.stdZ m).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [GaussianInt.toComplex, him]
    have hpos : (0 : ℝ) < ((T.stdZ m).re : ℝ) := by exact_mod_cast hre
    have habs : ((T.stdZ m).re.natAbs : ℝ) = ((T.stdZ m).re : ℝ) := by
      have hZ : ((T.stdZ m).re.natAbs : ℤ) = (T.stdZ m).re := Int.natAbs_of_nonneg (le_of_lt hre)
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      simpa using hR
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, habs]
  rw [htc, IntVec2.len_eq_sqrt_normSq] at h1
  have hsqR : (((T.stdZ m).re.natAbs : ℝ) ^ 2) =
      ((treeKappa T m : ℝ) ^ 2) * (p.normSq : ℝ) := by
    rw [h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsqN : (T.stdZ m).re.natAbs ^ 2 = treeKappa T m ^ 2 * p.normSq := by
    exact_mod_cast hsqR
  have hk_pos : 0 < treeKappa T m := by
    by_contra h0
    have hk0 : treeKappa T m = 0 := by omega
    rw [hk0] at hsqN; simp at hsqN
    omega
  have hdvd2 : treeKappa T m ^ 2 ∣ (T.stdZ m).re.natAbs ^ 2 := ⟨p.normSq, hsqN⟩
  have hdvd : treeKappa T m ∣ (T.stdZ m).re.natAbs :=
    (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd2
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨s, ?_⟩
  rw [hs, mul_pow] at hsqN
  have hp_eq : p.normSq = s ^ 2 :=
    (Nat.mul_right_inj (ne_of_gt (pow_pos hk_pos 2))).mp hsqN.symm
  unfold IntVec2.normSq at hp_eq
  simpa [sq] using hp_eq

lemma verifyNormTransTM_sound (inst : NormalizedConnInstance) (w : List Bool)
    (hv : verifyNormTransTM (inst, w) = true) : ConnTranslationAccepted inst := by
  unfold verifyNormTransTM at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨hzpos, hqopt⟩ := hv
  cases hgen : weakRowGen (connToAllWeakRow inst, w) with
  | none => rw [hgen] at hqopt; simp at hqopt
  | some qs =>
    rw [hgen] at hqopt
    simp only [Option.elim_some] at hqopt
    unfold weakRowGen at hgen
    dsimp only at hgen
    by_cases hlen : w.length = (connToAllWeakRow inst).circuit.numInputs
    · rw [dif_pos hlen] at hgen
      let wfC : Fin (connToAllWeakRow inst).circuit.numInputs → Bool := fun i => w.getD i.1 false
      let wf : Fin (PolyWit.witnessLen inst) → Bool := wfC
      have hlen' : w.length = PolyWit.witnessLen inst := hlen
      by_cases haccW : (connToAllWeakRow inst).circuit.evalWire wfC
          (connToAllWeakRow inst).accWire.1 (connToAllWeakRow inst).accWire.2 = true
      · rw [if_pos haccW] at hgen
        injection hgen with hgen
        subst hgen
        have hofFn : List.ofFn (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC) =
            weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, (connToAllWeakRow inst).hk⟩ ::
              List.ofFn (fun ℓ : Fin (PolyWit.KRows inst) =>
                weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ) :=
          List.ofFn_succ (f := fun idx : Fin (PolyWit.KRows inst + 1) =>
            weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC idx)
        rw [hofFn] at hqopt
        unfold checkIntQueries at hqopt
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn,
          forall_exists_index, forall_apply_eq_imp_iff] at hqopt
        obtain ⟨⟨hq0_ok, hq0_pos⟩, hq_rest⟩ := hqopt
        let fc := PolyWit.buildFullCircuit inst
        have hacc : PolyWit.fullAccSpec inst wf = true := by
          have hev : (connToAllWeakRow inst).circuit.evalWire wfC
              (connToAllWeakRow inst).accWire.1 (connToAllWeakRow inst).accWire.2 =
              fc.cb.eval wf fc.accW fc.ltAcc := rfl
          rw [← fc.corAcc wf, ← hev]; exact haccW
        have hparts : PolyWit.treeOkSpec inst wf = true ∧ PolyWit.stdZOkSpec inst wf = true ∧
            PolyWit.kaOkSpec inst wf = true ∧ PolyWit.invOkSpec inst wf = true := by
          unfold PolyWit.fullAccSpec at hacc; simp only [Bool.and_eq_true] at hacc
          exact ⟨hacc.1.1.1, hacc.1.1.2, hacc.1.2, hacc.2⟩
        obtain ⟨hPpos, heval, hrowEq, hstrictEq⟩ :=
          evalRows_eq_scaled_sign_tests inst wf hparts.1 hparts.2.1 hparts.2.2.1 hparts.2.2.2
        have hk_pos : 0 < (connToAllWeakRow inst).k := (connToAllWeakRow inst).hk
        have hstrict_pos : 0 < (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ := by
          have hsum := evalIntQuery_sound (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, hk_pos⟩) hq0_ok
          have hval : (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ =
              ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, hk_pos⟩)).2 : ℝ) := by
            rw [← hsum]
            unfold WeakRowSystem.evalRow weakRowToPlanarSqrtSum
            rw [List.map_map]
            apply congrArg List.sum
            apply List.map_congr_left
            intro term _
            simp only [Function.comp_apply, IntVec2.len]
            congr 1
            exact (prodSelectedIntVec2_len (connToAllWeakRow inst).vecs _).symm
          rw [hval]
          exact_mod_cast hq0_pos
        have hweak_nn : ∀ ℓ : Fin (PolyWit.KRows inst),
            0 ≤ (connToRowSystemPoly inst).evalRow wf ℓ := fun ℓ => by
          obtain ⟨hq_ok, hq_nn⟩ := hq_rest ℓ
          have hsum := evalIntQuery_sound (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ) hq_ok
          have hval : (connToAllWeakRow inst).evalRow wfC ℓ.succ =
              ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ)).2 : ℝ) := by
            rw [← hsum]
            unfold WeakRowSystem.evalRow weakRowToPlanarSqrtSum
            rw [List.map_map]
            apply congrArg List.sum
            apply List.map_congr_left
            intro term _
            simp only [Function.comp_apply, IntVec2.len]
            congr 1
            exact (prodSelectedIntVec2_len (connToAllWeakRow inst).vecs _).symm
          have hsame : (connToAllWeakRow inst).evalRow wfC ℓ.succ =
              (connToRowSystemPoly inst).evalRow wf ℓ := rfl
          rw [← hsame, hval]
          exact_mod_cast hq_nn
        have hstrict_eq0 : (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ = _ := hstrictEq _ rfl
        rw [hstrict_eq0] at hstrict_pos
        have hrStar_pos := pos_of_mul_pos_right hstrict_pos (le_of_lt hPpos)
        have hrWeak_nn := fun ℓ =>
          nonneg_of_mul_nonneg_right (hrowEq ℓ ▸ hweak_nn ℓ) hPpos
        let c : Certificate inst :=
          ⟨reconstructTree inst wf hparts.1,
           fun p => (PolyWit.decOwner inst wf p, PolyWit.decSideFin inst wf p),
           PolyWit.decRowFin inst wf⟩
        change evalCertificate inst c = some _ at heval
        dsimp only [evalCertificate] at heval
        by_cases hdet : ((polytopeA inst c.tree c.tree.stdZ c.sides).submatrix c.rows id).det = 0
        · rw [if_pos hdet] at heval; cases heval
        · rw [if_neg hdet] at heval
          injection heval with hp
          rcases Prod.mk.inj hp with ⟨hr_eq, hrStar_eq⟩
          let A := polytopeA inst c.tree c.tree.stdZ c.sides
          let B := polytopeB inst c.tree c.tree.stdZ c.sides
          let AI := A.submatrix c.rows id
          let BI := B.submatrix c.rows id
          let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
            (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
          let xI : Fin (2 * inst.n - 1) → ℝ :=
            (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec c.tree.stdZ)
          have hxI_mem : xI ∈ TranslationPolytope inst c.tree c.tree.stdZ c.sides := by
            intro ℓ
            have hℓ : 0 ≤ ∑ i : Fin inst.n, ((A.map (Int.cast (R := ℚ)) * M_rat - B) ℓ i : ℝ) *
                ContactTree.muVec c.tree.stdZ i := by
              have h0 := hrWeak_nn ℓ
              have hfun := congrFun (congrFun hr_eq ℓ)
              change 0 ≤ ∑ i : Fin inst.n, ((A.map (Int.cast (R := ℚ)) * M_rat - B) ℓ i : ℝ) *
                ContactTree.muVec c.tree.stdZ i
              simpa only [← hfun] using h0
            have hmap : (A.map (Int.cast (R := ℚ)) * M_rat - B).map (Rat.cast (K := ℝ)) =
                A.map (Int.cast (R := ℝ)) * M_rat.map (Rat.cast (K := ℝ)) - B.map (Rat.cast (K := ℝ)) := by
              ext i j; simp [Matrix.mul_apply]
            have h1 : ((A.map (Int.cast (R := ℚ)) * M_rat - B).map (Rat.cast (K := ℝ))).mulVec
                (ContactTree.muVec c.tree.stdZ) ℓ =
                ∑ i : Fin inst.n, ((A.map (Int.cast (R := ℚ)) * M_rat - B) ℓ i : ℝ) *
                  ContactTree.muVec c.tree.stdZ i := rfl
            rw [← h1, hmap, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec] at hℓ
            linarith
          have hxI_ζ : 0 < vecToZeta inst xI := by
            have h0 : 0 < ∑ i : Fin inst.n, (M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ i : ℝ) *
                ContactTree.muVec c.tree.stdZ i := by
              have hfun := congrFun hrStar_eq
              simpa only [← hfun] using hrStar_pos
            simpa [xI, vecToZeta, Matrix.mulVec, dotProduct] using h0
          have hca := lemma_2_7_sound inst c.tree c.tree.stdZ c.tree.stdZ_aligns c.sides hxI_mem hxI_ζ
          have hz_dec := (zPosCheck_iff_decZ inst w hlen').mp hzpos
          have hrot1 : ∀ j : Fin inst.n, (c.tree.stdZ j).unitRot = 1 := fun j => by
            have heq := decZ_eq_stdZ inst wf hparts.1 hparts.2.1 j
            obtain ⟨hre, him⟩ := hz_dec j
            change 0 < (PolyWit.decZ inst wf j).re at hre
            change (PolyWit.decZ inst wf j).im = 0 at him
            rw [heq] at hre him
            exact unitRot_eq_one_of_pos_re_im_zero (c.tree.stdZ j) hre him
          refine ⟨vecToTrans inst xI, ?_⟩
          convert hca using 2
          funext j; exact (hrot1 j).symm
      · rw [if_neg haccW] at hgen; cases hgen
    · rw [dif_neg hlen] at hgen; cases hgen

open PolyWit in
lemma verifyNormTransTM_complete (inst : NormalizedConnInstance)
    (hacc : ConnTranslationAccepted inst) :
    ∃ w : List Bool, w.length = PolyWit.witnessLen inst ∧ verifyNormTransTM (inst, w) = true := by
  rcases lemma_translations_contact_tree inst hacc with ⟨T, t, halign, hTd, ht0, hca, htree0⟩
  have hz_props : ∀ j : Fin inst.n, 0 < (T.stdZ j).re ∧ (T.stdZ j).im = 0 :=
    stdZ_pos_re_im_zero_of_aligns_one T halign
  have hz_unit : ∀ j : Fin inst.n, (T.stdZ j).unitRot = 1 := fun j =>
    unitRot_eq_one_of_pos_re_im_zero (T.stdZ j) (hz_props j).1 (hz_props j).2
  have hca' : IsConnectedAssembly inst ⟨t, fun i => (T.stdZ i).unitRot,
      fun i => by rw [hz_unit i]; simp⟩ := by
    convert hca using 2; funext i; exact hz_unit i
  have htree' : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      EdgesInContact (t (T.parent j)) (T.stdZ (T.parent j)).unitRot (t j) (T.stdZ j).unitRot
        (T.psiEdge j) (T.chiEdge j) := fun j hj => by
    simpa only [hz_unit] using htree0 j hj
  rcases lemma_2_7_complete inst T T.stdZ T.stdZ_aligns t ht0 hca'.1 htree' with ⟨sides, x0, hx0, hζ0⟩
  rcases (lemma_2_7_vertex_iff inst T T.stdZ T.stdZ_aligns sides).mp ⟨x0, hx0, hζ0⟩ with
    ⟨I0, hdet_ne, hxI_mem, hxI_ζ⟩
  let c0 : Certificate inst := ⟨T, sides, I0⟩
  let A := polytopeA inst T T.stdZ sides
  let B := polytopeB inst T T.stdZ sides
  let I : Fin (dDim inst) → Fin (KRows inst) := I0
  let AI := A.submatrix I id
  let BI := B.submatrix I0 id
  let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
    ((A.submatrix I0 id).map (Int.cast (R := ℚ)))⁻¹ * BI
  let R_weak : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
    A.map (Int.cast (R := ℚ)) * M_rat - B
  let r0 : Fin (polytopeNumRows inst) → Fin inst.n → ℚ := fun ℓ => R_weak ℓ
  let rStar0 : Fin inst.n → ℚ := M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩
  have heval0 : evalCertificate inst c0 = some (r0, rStar0) := by
    simp only [evalCertificate, c0, if_neg hdet_ne]; rfl
  have hweak0 : ∀ ℓ, 0 ≤ ∑ i : Fin inst.n, (r0 ℓ i : ℝ) * ContactTree.muVec T.stdZ i := fun ℓ => by
    have hℓ := hxI_mem ℓ
    have hrew : (∑ i : Fin inst.n, (R_weak ℓ i : ℝ) * ContactTree.muVec T.stdZ i) =
        ((A.map (Int.cast (R := ℝ))).mulVec
          ((M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ)) ℓ) -
        ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ) ℓ) := by
      have hmap : R_weak.map (Rat.cast (K := ℝ)) =
          A.map (Int.cast (R := ℝ)) * M_rat.map (Rat.cast (K := ℝ)) - B.map (Rat.cast (K := ℝ)) := by
        ext i j; simp [R_weak, Matrix.mul_apply]
      have h1 : (R_weak.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec T.stdZ) ℓ =
          ∑ i : Fin inst.n, (R_weak ℓ i : ℝ) * ContactTree.muVec T.stdZ i := rfl
      rw [← h1, hmap, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec]
    dsimp only [r0]; rw [hrew]; linarith
  have hstrict0 : 0 < ∑ i : Fin inst.n, (rStar0 i : ℝ) * ContactTree.muVec T.stdZ i := by
    simpa [rStar0, vecToZeta, Matrix.mulVec, dotProduct] using hxI_ζ
  let Δ : ℤ := AI.det
  let X : Matrix (Fin (dDim inst)) (Fin (dDim inst)) ℤ := AI.adjugate
  have hBndAB := polytopeA_Bint_entry_bounds inst T T.stdZ (fun q => (stdZ_bounds_of_depth T q (hTd q)).2) sides
  have hAI_bnd : ∀ r c, (AI r c).natAbs < 2 ^ BaOf inst := fun r c => hBndAB.1 (I r) c
  have hBa_ge1 : 1 ≤ BaOf inst := by unfold BaOf; omega
  have hΔ_nat : Δ.natAbs < 2 ^ BxOf inst := by
    have h1 := det_natAbs_lt_of_entry_lt (d := dDim inst) (B := BaOf inst) AI hAI_bnd
    have hle : dDim inst * dDim inst + dDim inst * BaOf inst + 1 ≤ BxOf inst := by
      unfold BxOf dDim; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
  have hX_nat : ∀ r c, (X r c).natAbs < 2 ^ BxOf inst := fun r c => by
    have h1 := adjugate_natAbs_lt_of_entry_lt (d := dDim inst) (B := BaOf inst) hBa_ge1 AI hAI_bnd r c
    have hle : dDim inst * dDim inst + dDim inst * BaOf inst + 1 ≤ BxOf inst := by
      unfold BxOf dDim; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
  have hΔ_bnd : -((2 : ℤ) ^ BxOf inst) ≤ Δ ∧ Δ < (2 : ℤ) ^ BxOf inst := by
    have h1 : |Δ| < (2 : ℤ) ^ BxOf inst := abs_lt_two_pow_of_natAbs hΔ_nat
    exact ⟨by linarith [neg_abs_le Δ], by linarith [le_abs_self Δ]⟩
  have hX_bnd : ∀ r c, -((2 : ℤ) ^ BxOf inst) ≤ X r c ∧ X r c < (2 : ℤ) ^ BxOf inst := fun r c => by
    have h1 : |X r c| < (2 : ℤ) ^ BxOf inst := abs_lt_two_pow_of_natAbs (hX_nat r c)
    exact ⟨by linarith [neg_abs_le (X r c)], by linarith [le_abs_self (X r c)]⟩
  let wf := upperEncodeWitness inst T sides I Δ X
  have hd := encodeWitness_decodes inst T hTd sides I Δ hΔ_bnd X hX_bnd
  let w := List.ofFn wf
  have hw_len : w.length = PolyWit.witnessLen inst := List.length_ofFn
  have hwf_eq : (fun i : Fin (PolyWit.witnessLen inst) => w.getD i.1 false) = wf := by
    funext i; simp [w, List.getD_eq_getElem?_getD]
  refine ⟨w, hw_len, ?_⟩
  unfold verifyNormTransTM
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [zPosCheck_iff_decZ inst w hw_len]
    intro j
    have heq : decZ inst (fun i : Fin (PolyWit.witnessLen inst) => w.getD i.1 false) j = T.stdZ j := by
      rw [hwf_eq]; exact hd.2.2.2.2.1 j
    rw [heq]
    exact hz_props j
  · have hParFin : ∀ j, decParentFin inst wf j = T.parent j := fun j => by
      unfold decParentFin; rw [hd.1 j, dif_pos (T.parent j).2]
    have hPEFin : ∀ j, decPEdgeFin inst wf j = globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j) := fun j => by
      unfold decPEdgeFin; rw [hd.2.2.1 j, dif_pos (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).2]
    have hCEFin : ∀ j, decCEdgeFin inst wf j = globalEdgeIdxPoly inst j (T.childEdge j) := fun j => by
      unfold decCEdgeFin; rw [hd.2.2.2.1 j, dif_pos (globalEdgeIdxPoly inst j (T.childEdge j)).2]
    have hSidFin : ∀ p, decSideFin inst wf p = (sides p).2 := fun p => by
      unfold decSideFin; rw [hd.2.2.2.2.2.2.2.2.1 p, dif_pos (sides p).2.2]
    have hRowFin : ∀ r, decRowFin inst wf r = I r := fun r => by
      unfold decRowFin; rw [hd.2.2.2.2.2.2.2.2.2.1 r, dif_pos (I r).2]; exact Fin.eta _ _
    have htree : treeOkSpec inst wf = true := by
      unfold treeOkSpec
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [hd.2.1]; exact T.depth_root
      · intro j; rw [hd.2.1]; exact hTd j
      · intro idx
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hd.1 j]; exact (T.parent j).2
        · rw [hParFin j, hd.2.1, hd.2.1]; exact T.depth_parent_lt j hj0
        · rw [hParFin j, hd.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; omega
        · rw [hParFin j, hd.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; have := (T.parentEdge j).2; omega
        · rw [hd.2.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; omega
        · rw [hd.2.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; have := (T.childEdge j).2; omega
      · intro p; rw [hd.2.2.2.2.2.2.2.2.1 p]; exact (sides p).2.2
      · intro r; rw [hd.2.2.2.2.2.2.2.2.2.1 r]; exact (I r).2
    have hz : stdZOkSpec inst wf = true := by
      unfold stdZOkSpec
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hd.2.2.2.2.1, ContactTree.stdZ_root]; rfl
      · rw [hd.2.2.2.2.1, ContactTree.stdZ_root]; rfl
      · intro idx
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
        have htgt : stdZStepTarget inst wf j = T.stdZ j := by
          unfold stdZStepTarget
          rw [hParFin j, hPEFin j, hCEFin j, hd.2.2.2.2.1,
              allEdges_get_globalEdgeIdxPoly, allEdges_get_globalEdgeIdxPoly,
              ContactTree.stdZ_child T j hj0]
          rfl
        rw [hd.2.2.2.2.1 j, htgt]; exact ⟨rfl, rfl⟩
    have hka : kaOkSpec inst wf = true := by
      unfold kaOkSpec
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hd.2.2.2.2.2.1, treeKappa_root]; rfl
      · intro e; rw [hd.2.2.2.2.2.2.1, treeAlpha_root]
      · intro idx
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
        constructor
        · have hα : ∀ e, decAlpha inst wf (T.parent j) e = treeAlpha T (T.parent j) e := hd.2.2.2.2.2.2.1 (T.parent j)
          rw [hParFin j, hPEFin j, hCEFin j, hd.2.2.1 j,
              hd.2.2.2.2.2.1 j, hd.2.2.2.2.2.1 (T.parent j)]
          simp only [hα]
          congr 1
          rw [treeKappa_child T j hj0]
          unfold stepKappa
          simp only [Fin.ext_iff]
          split_ifs <;> push_cast <;> rfl
        · intro e
          rw [hParFin j, hd.2.2.1 j, hd.2.2.2.1 j, hd.2.2.2.2.2.2.1 j e,
              hd.2.2.2.2.2.2.1 (T.parent j) e, treeAlpha_child T j hj0]
          unfold stepAlpha
          simp only [Fin.ext_iff]
    have hAB : specA inst wf = A ∧ specBint inst wf = polytopeBint inst T T.stdZ sides := by
      have hsp := specA_specBint_eq_polytope inst wf T sides
        (fun j _ => hParFin j)
        (fun j _ => by rw [hPEFin j, allEdges_get_globalEdgeIdxPoly]; rfl)
        (fun j _ => by rw [hCEFin j, allEdges_get_globalEdgeIdxPoly]; rfl)
        hd.2.2.2.2.2.2.2.1 hSidFin
      have hzeq : decZ inst wf = T.stdZ := funext hd.2.2.2.2.1
      rwa [hzeq] at hsp
    have hinv : invOkSpec inst wf = true := by
      unfold invOkSpec
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hW : 0 < WOf inst := WOf_pos inst
      have hBxW : BxOf inst < WOf inst - 1 := by unfold WOf; omega
      have hpow : (2 : ℤ) ^ BxOf inst < (2 : ℤ) ^ (WOf inst - 1) := pow_lt_pow_right₀ (by norm_num) hBxW
      constructor
      · rw [hd.2.2.2.2.2.2.2.2.2.2.1]
        intro heq
        have hdet_Δ : Δ ≠ 0 := hdet_ne
        exact hdet_Δ (eq_of_intToTwosNat_mod_eq hW
          (by linarith) (by linarith) (by linarith) (by linarith) heq)
      · intro r c
        have hmul : ∑ k : Fin (dDim inst), specAI inst wf r k * decX inst wf k c =
            if r = c then decDelta inst wf else 0 := by
          have h1 : ∀ k, specAI inst wf r k * decX inst wf k c = AI r k * X k c := fun k => by
            unfold specAI; rw [hAB.1, hRowFin r, hd.2.2.2.2.2.2.2.2.2.2.2 k c]; rfl
          simp_rw [h1]
          have hma := congrFun (congrFun (Matrix.mul_adjugate AI) r) c
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hma
          rw [hd.2.2.2.2.2.2.2.2.2.2.1]
          exact hma
        rw [hmul]
    have hacc_spec : fullAccSpec inst wf = true := by
      unfold fullAccSpec; simp [htree, hz, hka, hinv]
    obtain ⟨hPpos, heval, hrowEq, hstrictEq⟩ :=
      evalRows_eq_scaled_sign_tests inst wf htree hz hka hinv
    have hCert_eq : evalCertificate inst
        ⟨reconstructTree inst wf htree,
         fun p => (decOwner inst wf p, decSideFin inst wf p),
         decRowFin inst wf⟩ = some (r0, rStar0) := by
      have hTree_stdZ : (reconstructTree inst wf htree).stdZ = T.stdZ := by
        funext j; rw [← decZ_eq_stdZ inst wf htree hz j, hd.2.2.2.2.1 j]
      have hRows_eq : decRowFin inst wf = I0 := funext hRowFin
      have hTrec := reconstructTree_props inst wf htree
      have hA_rec : polytopeA inst (reconstructTree inst wf htree) (reconstructTree inst wf htree).stdZ
          (fun p => (decOwner inst wf p, decSideFin inst wf p)) = polytopeA inst T T.stdZ sides := by
        have h1 := (specA_specBint_eq_polytope inst wf (reconstructTree inst wf htree)
          (fun p => (decOwner inst wf p, decSideFin inst wf p))
          (fun _ _ => rfl) (fun j hj => (hTrec.2 j hj).2.2.1) (fun j hj => (hTrec.2 j hj).2.2.2.1)
          (fun _ => rfl) (fun _ => rfl)).1
        rw [funext (decZ_eq_stdZ inst wf htree hz)] at h1
        rw [← h1, hAB.1]
      have hB_rec : polytopeB inst (reconstructTree inst wf htree) (reconstructTree inst wf htree).stdZ
          (fun p => (decOwner inst wf p, decSideFin inst wf p)) = polytopeB inst T T.stdZ sides := by
        ext ℓ m
        rw [polytopeB_eq_polytopeBint_div inst _ _ (ContactTree.stdZ_root _) _ ℓ m,
            polytopeB_eq_polytopeBint_div inst _ _ (ContactTree.stdZ_root _) _ ℓ m]
        have h1 := (specA_specBint_eq_polytope inst wf (reconstructTree inst wf htree)
          (fun p => (decOwner inst wf p, decSideFin inst wf p))
          (fun _ _ => rfl) (fun j hj => (hTrec.2 j hj).2.2.1) (fun j hj => (hTrec.2 j hj).2.2.2.1)
          (fun _ => rfl) (fun _ => rfl)).2
        rw [funext (decZ_eq_stdZ inst wf htree hz)] at h1
        rw [← h1, hAB.2, hTree_stdZ]
      unfold evalCertificate at heval0 ⊢
      dsimp only [c0] at heval0 ⊢
      rw [hA_rec, hB_rec, hRows_eq]
      exact heval0
    rw [hCert_eq] at heval
    injection heval with hp
    rcases Prod.mk.inj hp with ⟨hr_eq, hrStar_eq⟩
    have hTree_stdZ : (reconstructTree inst wf htree).stdZ = T.stdZ := by
      funext j; rw [← decZ_eq_stdZ inst wf htree hz j, hd.2.2.2.2.1 j]
    have hsum_congr : ∀ f g : Fin inst.n → ℚ, f = g →
        (∑ m : Fin inst.n, (f m : ℝ) * ContactTree.muVec (reconstructTree inst wf htree).stdZ m) =
        ∑ m : Fin inst.n, (g m : ℝ) * ContactTree.muVec (reconstructTree inst wf htree).stdZ m :=
      fun _ _ h => by rw [h]
    let wfC : Fin (connToAllWeakRow inst).circuit.numInputs → Bool := wf
    have hacc_wf : (connToAllWeakRow inst).circuit.evalWire wfC
        (connToAllWeakRow inst).accWire.1 (connToAllWeakRow inst).accWire.2 = true := by
      let fc := buildFullCircuit inst
      change fc.cb.eval wf fc.accW fc.ltAcc = true
      rw [fc.corAcc wf, hacc_spec]
    have hweak_nn : ∀ ℓ : Fin (KRows inst), 0 ≤ (connToRowSystemPoly inst).evalRow wf ℓ := fun ℓ => by
      rw [hrowEq ℓ]
      refine mul_nonneg (le_of_lt hPpos) ?_
      rw [hsum_congr _ (r0 ℓ) (congrFun hr_eq.symm ℓ), hTree_stdZ]
      exact hweak0 ℓ
    have hk_pos : 0 < (connToAllWeakRow inst).k := (connToAllWeakRow inst).hk
    have hstrict_pos : 0 < (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ := by
      have hstrict_eq0 : (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ = _ := hstrictEq _ rfl
      rw [hstrict_eq0]
      refine mul_pos hPpos ?_
      rw [hsum_congr _ rStar0 hrStar_eq.symm, hTree_stdZ]
      exact hstrict0
    have hsq_row : ∀ idx : Fin ((connToAllWeakRow inst).k),
        ∀ term ∈ (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC idx).terms,
          ∃ s : ℕ, term.a.natAbs * term.a.natAbs + term.b.natAbs * term.b.natAbs = s * s := by
      intro idx term ht
      unfold weakRowToPlanarSqrtSum at ht
      rcases List.mem_map.mp ht with ⟨spec, hspec, rfl⟩
      have hex_m : ∃ m : Fin inst.n,
          spec.alphaWires = fun e => ⟨alphaWireIdx inst m e,
            toBoolCircuit_numWires_tr (buildFullCircuit inst).cb ▸
              alphaWireIdx_lt inst (buildFullCircuit inst).cb m e⟩ := by
        let idx' : Fin (KRows inst + 1) := idx
        have hspec' : spec ∈ (connToAllWeakRow inst).rowTerms idx' := hspec
        rcases Fin.eq_zero_or_eq_succ idx' with rfl | ⟨ℓ, rfl⟩
        · rcases List.mem_map.mp hspec' with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
        · rcases List.mem_map.mp hspec' with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
      rcases hex_m with ⟨m, hm_alpha⟩
      have hsel_eq : (fun e : Fin inst.numEdges =>
          (connToAllWeakRow inst).circuit.evalWire wfC (spec.alphaWires e).1 (spec.alphaWires e).2) =
          treeAlpha T m := by
        funext e
        rw [hm_alpha]
        have hev := eval_alphaWireIdx inst (buildFullCircuit inst).cb m e wf
        exact hev.trans (hd.2.2.2.2.2.2.1 m e)
      have hprod_eq : prodSelectedIntVec2 (connToAllWeakRow inst).vecs
          (fun e => (connToAllWeakRow inst).circuit.evalWire wfC (spec.alphaWires e).1 (spec.alphaWires e).2) =
          prodSelectedIntVec2 (fun e => inst.edgeVec e) (treeAlpha T m) := by
        congr 1
      dsimp only
      rw [hprod_eq]
      exact prodSelected_normSq_isSquare T m (hz_props m).1 (hz_props m).2
    have hgen_eq : weakRowGen (connToAllWeakRow inst, w) =
        some (List.ofFn (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC)) := by
      unfold weakRowGen
      have hlen_c : w.length = (connToAllWeakRow inst).circuit.numInputs := hw_len
      have hwfC_eq : (fun i : Fin (connToAllWeakRow inst).circuit.numInputs => w.getD i.1 false) = wfC := hwf_eq
      simp only [dif_pos hlen_c, hwfC_eq, hacc_wf, ↓reduceIte]
    have hofFn : List.ofFn (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC) =
        weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, hk_pos⟩ ::
          List.ofFn (fun ℓ : Fin (KRows inst) =>
            weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ) :=
      List.ofFn_succ (f := fun idx : Fin (KRows inst + 1) =>
        weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC idx)
    rw [hgen_eq, Option.elim_some, hofFn]
    unfold checkIntQueries
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨?_, fun ℓ => ?_⟩
    · obtain ⟨h1, h2⟩ := evalIntQuery_complete _ (hsq_row ⟨0, hk_pos⟩)
      refine ⟨h1, ?_⟩
      have hval : ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, hk_pos⟩)).2 : ℝ) =
          (connToAllWeakRow inst).evalRow wfC ⟨0, hk_pos⟩ := by
        rw [h2]
        unfold WeakRowSystem.evalRow weakRowToPlanarSqrtSum
        rw [List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro term _
        simp only [Function.comp_apply, IntVec2.len]; congr 1
        exact prodSelectedIntVec2_len (connToAllWeakRow inst).vecs _
      have hposR : (0 : ℝ) < ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ⟨0, hk_pos⟩)).2 : ℝ) := by
        rw [hval]; exact hstrict_pos
      exact_mod_cast hposR
    · obtain ⟨h1, h2⟩ := evalIntQuery_complete _ (hsq_row ℓ.succ)
      refine ⟨h1, ?_⟩
      have hval : ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ)).2 : ℝ) =
          (connToRowSystemPoly inst).evalRow wf ℓ := by
        rw [h2]
        change _ = (connToAllWeakRow inst).evalRow wfC ℓ.succ
        unfold WeakRowSystem.evalRow weakRowToPlanarSqrtSum
        rw [List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro term _
        simp only [Function.comp_apply, IntVec2.len]; congr 1
        exact prodSelectedIntVec2_len (connToAllWeakRow inst).vecs _
      have hnnR : (0 : ℝ) ≤ ((evalIntQuery (weakRowToPlanarSqrtSum (connToAllWeakRow inst) wfC ℓ.succ)).2 : ℝ) := by
        rw [hval]; exact hweak_nn ℓ
      exact_mod_cast hnnR

/-- Normalized translations-only `CONN` belongs to `NP` (`InNPTM`). -/
theorem normConn_translations_in_np_tm :
    InNPTM encodeNormalizedConn ConnTranslationAccepted := by
  obtain ⟨P_in, hP_in⟩ := connToRowSystemPoly_numInputs_bound
  obtain ⟨Q_sys, hQ_sys⟩ := PolyTM.output_poly connToRowSystemPoly_polyTM
  refine ⟨{
    verify := verifyNormTransTM
    polyTime := verifyNormTransTM_polyTM
    bound := P_in.comp Q_sys
    sound := verifyNormTransTM_sound
    complete := fun inst hacc => by
      obtain ⟨w, hw, hv⟩ := verifyNormTransTM_complete inst hacc
      refine ⟨w, ?_, hv⟩
      rw [hw, Polynomial.eval_comp]
      exact le_trans (hP_in inst) (poly_eval_mono P_in (hQ_sys inst)) }⟩

/-- **Theorem 20 (Part 1 — Membership in `NP`, Turing-machine form)**:
Translations-only `CONN` belongs to `NP` over Mathlib's `Turing.TM2ComputableInPolyTime`. -/
theorem translations_in_np_tm :
    InNPTM encodeConn CONN.TranslationAccepted := by
  let red : PolyTimeTMReduction encodeConn encodeNormalizedConn
      CONN.TranslationAccepted ConnTranslationAccepted := {
    map := normalizeConn
    correct := fun inst => (normalizeConn_translationAccepted_iff inst).symm
    polyTime := Classical.choice normalizeConn_polyTM
  }
  exact InNPTM.of_reduction red normConn_translations_in_np_tm

end ConnLean
