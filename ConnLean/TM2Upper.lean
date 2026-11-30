import ConnLean.TM2Triangulate
import ConnLean.TM2RowToPLLETR
import ConnLean.TM2UpperStage56

/-!
# Complete Upper-Bound Reduction in `PolyTM`

Proves that the complete polynomial-time upper-bound reduction
`conn_le_plletr.map = connToPLLETRPoly ∘ normalizeConn` is in `PolyTM encodeConn encodePLLETR`
(i.e. `Nonempty (Turing.TM2ComputableInPolyTime encodeConn encodePLLETR ...)`),
purely on top of `ConnLean.TM2Std` and `ConnLean.TM2Core`.

Exports in `namespace ConnLean`:
1. `normalizeConn_polyTM : PolyTM encodeConn encodeNormalizedConn normalizeConn` (via `TM2Triangulate`)
2. `connToRowSystemPoly_polyTM : PolyTM encodeNormalizedConn encodeLengthProductRowSystem connToRowSystemPoly`
3. `rowSystemToPLLETR_polyTM_of_bound` (via `TM2RowToPLLETR`)
4. `connToPLLETRPoly_polyTM : PolyTM encodeNormalizedConn encodePLLETR connToPLLETRPoly`
5. `connToPLLETRPoly_normalize_polyTM : PolyTM encodeConn encodePLLETR (fun inst => connToPLLETRPoly (normalizeConn inst))`
-/

namespace ConnLean

/-! ## Section 1: Assembling `rawBuildFullCircuit` -/

abbrev Stages03Res := RawBaseTables × (RawCB × (ℕ × (ℕ × ℕ)))
def encStages03Res : Stages03Res → List Bool :=
  encProd encRawBaseTables (encProd encRawCB (encProd encNat (encProd encNat encNat)))

def rawBuildStages03 (P : RawParams) : Stages03Res :=
  let bt := rawBuildBaseTables P
  let r1 := rawBuildTreeCheck P bt
  let r2 := rawBuildStdZCheck P bt r1.1
  let r3 := rawBuildKappaAlphaCheck P bt r2.1
  (bt, (r3.1, (r1.2, (r2.2, r3.2))))

lemma rawBuildStages03_polyTM : PolyTM encRawParams encStages03Res rawBuildStages03 := by
  have hP : PolyTM encRawParams encRawParams _root_.id := PolyTM.id encRawParams
  have hbt : PolyTM encRawParams encRawBaseTables rawBuildBaseTables := rawBuildBaseTables_polyTM
  have hr1 := PolyTM.comp (PolyTM.pair hP hbt) rawBuildTreeCheck_polyTM
  have hr2 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hbt) (PolyTM.fst_of hr1)) rawBuildStdZCheck_polyTM
  have hr3 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hbt) (PolyTM.fst_of hr2)) rawBuildKappaAlphaCheck_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair hbt (PolyTM.pair (PolyTM.fst_of hr3)
      (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr3)))))

abbrev FullCircuitRaw := RawCB × (ℕ × (List (List (List ℕ)) × List (List ℕ)))
def encFullCircuitRaw : FullCircuitRaw → List Bool :=
  encProd encRawCB (encProd encNat (encProd (encList (encList (encList encNat))) (encList (encList encNat))))

def rawBuildFullCircuitTail (P : RawParams) (falseW : ℕ) (aW bW : List (List (List ℕ))) (c4 : RawCB)
    (wTree wZ wKA : ℕ) : FullCircuitRaw :=
  let r5 := rawBuildInvCheck P aW c4
  let r6 := rawBuildOutputs P falseW aW bW r5.1
  let r7 := rcbAnd r6.1 wTree wZ
  let r8 := rcbAnd r7.1 r7.2 wKA
  let r9 := rcbAnd r8.1 r8.2 r5.2
  (r9.1, (r9.2, (r6.2.1, r6.2.2)))

abbrev TailInput :=
  ((RawParams × ℕ) × (List (List (List ℕ)) × List (List (List ℕ)))) × (RawCB × (ℕ × (ℕ × ℕ)))
def encTailInput : TailInput → List Bool :=
  encProd
    (encProd (encProd encRawParams encNat)
      (encProd (encList (encList (encList encNat))) (encList (encList (encList encNat)))))
    (encProd encRawCB (encProd encNat (encProd encNat encNat)))

lemma rawBuildFullCircuitTail_polyTM :
    PolyTM encTailInput encFullCircuitRaw
      (fun t => rawBuildFullCircuitTail t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  have hP : PolyTM encTailInput encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hfW : PolyTM encTailInput encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have haW : PolyTM encTailInput (encList (encList (encList encNat))) (fun t => t.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hbW : PolyTM encTailInput (encList (encList (encList encNat))) (fun t => t.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc4 : PolyTM encTailInput encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hwTree : PolyTM encTailInput encNat (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hwZ : PolyTM encTailInput encNat (fun t => t.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hwKA : PolyTM encTailInput encNat (fun t => t.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hr5 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP haW) hc4) rawBuildInvCheck_polyTM
  have hr6 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hP hfW) (PolyTM.pair haW hbW)) (PolyTM.fst_of hr5))
    rawBuildOutputs_polyTM
  have hr7 := PolyTM.comp (PolyTM.pair (PolyTM.fst_of hr6) (PolyTM.pair hwTree hwZ)) rcbAnd_polyTM
  have hr8 := PolyTM.comp (PolyTM.pair (PolyTM.fst_of hr7) (PolyTM.pair (PolyTM.snd_of hr7) hwKA)) rcbAnd_polyTM
  have hr9 := PolyTM.comp (PolyTM.pair (PolyTM.fst_of hr8) (PolyTM.pair (PolyTM.snd_of hr8) (PolyTM.snd_of hr5))) rcbAnd_polyTM
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨⟨P, fW⟩, aW, bW⟩, c4, wT, wZ, wK⟩; rfl)
    (PolyTM.pair (PolyTM.fst_of hr9) (PolyTM.pair (PolyTM.snd_of hr9) (PolyTM.snd_of hr6)))

def rawBuildFullCircuit (x : RawNormConn) : RawParams × FullCircuitRaw :=
  let P := buildRawParams x
  let s03 := rawBuildStages03 P
  let tps := rawTriPairs x.2 (rpNRange P)
  let ab := rawBuildAB ((P, s03.1), (x.2, tps)) s03.2.1
  let tail := rawBuildFullCircuitTail P (btFalseW s03.1) ab.2.1 ab.2.2 ab.1 s03.2.2.1 s03.2.2.2.1 s03.2.2.2.2
  (P, tail)

lemma rawBuildFullCircuit_polyTM :
    PolyTM encRawNormConn (encProd encRawParams encFullCircuitRaw) rawBuildFullCircuit := by
  have hP : PolyTM encRawNormConn encRawParams buildRawParams := buildRawParams_polyTM
  have hs03 := PolyTM.comp hP rawBuildStages03_polyTM
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) (fun x => x.2) :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have hNR := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  have htps := PolyTM.comp (PolyTM.pair hpolys hNR) rawTriPairs_polyTM
  have hbt := PolyTM.fst_of hs03
  have hab := PolyTM.comp
    (PolyTM.pair (PolyTM.pair (PolyTM.pair hP hbt) (PolyTM.pair hpolys htps)) (PolyTM.fst_of (PolyTM.snd_of hs03)))
    rawBuildAB_polyTM
  have hfW : PolyTM encRawNormConn encNat (fun x => btFalseW (rawBuildStages03 (buildRawParams x)).1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hbt)))
  have htail := PolyTM.comp
    (PolyTM.pair
      (PolyTM.pair (PolyTM.pair hP hfW) (PolyTM.snd_of hab))
      (PolyTM.pair (PolyTM.fst_of hab) (PolyTM.snd_of (PolyTM.snd_of hs03))))
    rawBuildFullCircuitTail_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair hP htail)

private lemma rawBuildFullCircuitTail_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    {c3 : CircuitBuilder (PolyWit.witnessLen inst)} (ab : PolyWit.ABResult inst c3)
    (hbt3 : bt.cb.Extends c3)
    (wTree wZ wKA : ℕ)
    (ltTree : wTree < c3.numWires) (ltZ : wZ < c3.numWires) (ltKA : wKA < c3.numWires)
    (corTree : ∀ w, c3.eval w wTree ltTree = PolyWit.treeOkSpec inst w)
    (corZ : ∀ w, c3.eval w wZ ltZ = PolyWit.stdZOkSpec inst w)
    (corKA : ∀ w, c3.eval w wKA ltKA = PolyWit.kaOkSpec inst w)
    (hsz3) :
    let fc := PolyWit.buildFullCircuitTail inst bt ab hbt3 wTree wZ wKA ltTree ltZ ltKA corTree corZ corKA hsz3
    rawBuildFullCircuitTail (buildRawParams (normConnToRaw inst)) bt.falseW
        (vec3ToList ab.aW) (vec3ToList ab.bW) (ofCB ab.cb') wTree wZ wKA =
      (ofCB fc.cb, (fc.accW, (vec3ToList fc.weakW, vec2ToList fc.strictW))) := by
  unfold rawBuildFullCircuitTail PolyWit.buildFullCircuitTail
  -- Stage 5
  have h5 := rawBuildInvCheck_ofCB inst ab ab.cb' (CircuitBuilder.Extends.refl _)
  rcases h_t5 : PolyWit.buildInvCheck inst ab ab.cb' (CircuitBuilder.Extends.refl _) with
    ⟨c5, wInv, e5, ltInv, corInv, sz5⟩
  dsimp only at h5; rw [h_t5] at h5; dsimp only at h5 ⊢
  rw [h5]
  -- Stage 6
  have h6 := rawBuildOutputs_ofCB inst bt ab c5 (hbt3.trans (ab.ext.trans e5)) e5
  rcases h_t6 : PolyWit.buildOutputs inst bt ab c5 (hbt3.trans (ab.ext.trans e5)) e5 with
    ⟨c6, weakW, strictW, e6, ltWeak, ltStrict, corWeak, corStrict, sz6⟩
  dsimp only at h6; rw [h_t6] at h6; dsimp only at h6 ⊢
  rw [h6]
  -- Final 3 sAnds
  have h7 := rcbAnd_ofCB c6 wTree wZ
    (Nat.lt_of_lt_of_le ltTree (ab.ext.trans (e5.trans e6)).1)
    (Nat.lt_of_lt_of_le ltZ (ab.ext.trans (e5.trans e6)).1)
    (spec₁ := PolyWit.treeOkSpec inst) (spec₂ := PolyWit.stdZOkSpec inst)
    (fun w => by rw [(ab.ext.trans (e5.trans e6)).2 w wTree ltTree, corTree w])
    (fun w => by rw [(ab.ext.trans (e5.trans e6)).2 w wZ ltZ, corZ w])
  rcases h_t7 : c6.sAnd wTree wZ
    (Nat.lt_of_lt_of_le ltTree (ab.ext.trans (e5.trans e6)).1)
    (Nat.lt_of_lt_of_le ltZ (ab.ext.trans (e5.trans e6)).1)
    (spec₁ := PolyWit.treeOkSpec inst) (spec₂ := PolyWit.stdZOkSpec inst)
    (fun w => by rw [(ab.ext.trans (e5.trans e6)).2 w wTree ltTree, corTree w])
    (fun w => by rw [(ab.ext.trans (e5.trans e6)).2 w wZ ltZ, corZ w]) with
    ⟨c7, a1, e7, ltA1, corA1, sz7⟩
  have h7' : rcbAnd (ofCB c6) wTree wZ = (ofCB c7, a1) := h7.trans (congrArg (fun x => (ofCB x.cb', x.wire)) h_t7)
  dsimp only; rw [h7']
  have h8 := rcbAnd_ofCB c7 a1 wKA ltA1 (Nat.lt_of_lt_of_le ltKA ((ab.ext.trans (e5.trans e6)).trans e7).1)
    (spec₁ := fun w => PolyWit.treeOkSpec inst w && PolyWit.stdZOkSpec inst w) (spec₂ := PolyWit.kaOkSpec inst)
    corA1 (fun w => by rw [((ab.ext.trans (e5.trans e6)).trans e7).2 w wKA ltKA, corKA w])
  rcases h_t8 : c7.sAnd a1 wKA ltA1 (Nat.lt_of_lt_of_le ltKA ((ab.ext.trans (e5.trans e6)).trans e7).1)
    (spec₁ := fun w => PolyWit.treeOkSpec inst w && PolyWit.stdZOkSpec inst w) (spec₂ := PolyWit.kaOkSpec inst)
    corA1 (fun w => by rw [((ab.ext.trans (e5.trans e6)).trans e7).2 w wKA ltKA, corKA w]) with
    ⟨c8, a2, e8, ltA2, corA2, sz8⟩
  have h8' : rcbAnd (ofCB c7) a1 wKA = (ofCB c8, a2) := h8.trans (congrArg (fun x => (ofCB x.cb', x.wire)) h_t8)
  dsimp only; rw [h8']
  have h9 := rcbAnd_ofCB c8 a2 wInv ltA2 (Nat.lt_of_lt_of_le ltInv (e6.trans (e7.trans e8)).1)
    (spec₁ := fun w => PolyWit.treeOkSpec inst w && PolyWit.stdZOkSpec inst w && PolyWit.kaOkSpec inst w)
    (spec₂ := PolyWit.invOkSpec inst)
    corA2 (fun w => by rw [(e6.trans (e7.trans e8)).2 w wInv ltInv, corInv w])
  rcases h_t9 : c8.sAnd a2 wInv ltA2 (Nat.lt_of_lt_of_le ltInv (e6.trans (e7.trans e8)).1)
    (spec₁ := fun w => PolyWit.treeOkSpec inst w && PolyWit.stdZOkSpec inst w && PolyWit.kaOkSpec inst w)
    (spec₂ := PolyWit.invOkSpec inst)
    corA2 (fun w => by rw [(e6.trans (e7.trans e8)).2 w wInv ltInv, corInv w]) with
    ⟨c9, accW, e9, ltAcc, corAcc, sz9⟩
  have h9' : rcbAnd (ofCB c8) a2 wInv = (ofCB c9, accW) := h9.trans (congrArg (fun x => (ofCB x.cb', x.wire)) h_t9)
  dsimp only; rw [h9']

lemma rawBuildFullCircuit_ofCB (inst : NormalizedConnInstance) :
    let fc := PolyWit.buildFullCircuit inst
    (rawBuildFullCircuit (normConnToRaw inst)).2 =
      (ofCB fc.cb, (fc.accW, (vec3ToList fc.weakW, vec2ToList fc.strictW))) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hNR, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hNRP : rpNRange P = List.range inst.n := hNR
  unfold rawBuildFullCircuit rawBuildStages03
  unfold PolyWit.buildFullCircuit PolyWit.buildFullCircuitFromBT
  dsimp (config := { iota := false }) only
  -- Stage 0
  set bt := PolyWit.buildBaseTables inst
  have hbt : rawBuildBaseTables P = baseTablesToRaw bt := rawBuildBaseTables_ofCB inst
  rw [hbt]
  -- Stage 1
  have h1 := rawBuildTreeCheck_ofCB inst bt
  rcases h_t1 : PolyWit.buildTreeCheck inst bt with ⟨c1, wTree, e1, ltTree, corTree, sz1⟩
  rw [h_t1] at h1; dsimp only at h1 ⊢
  rw [h1]
  -- Stage 2
  have h2 := rawBuildStdZCheck_ofCB inst bt c1 e1
  rcases h_t2 : PolyWit.buildStdZCheck inst bt c1 e1 with ⟨c2, wZ, e2, ltZ, corZ, sz2⟩
  rw [h_t2] at h2; dsimp only at h2 ⊢
  rw [h2]
  -- Stage 3
  have h3 := rawBuildKappaAlphaCheck_ofCB inst bt c2 (e1.trans e2)
  rcases h_t3 : PolyWit.buildKappaAlphaCheck inst bt c2 (e1.trans e2) with ⟨c3, wKA, e3, ltKA, corKA, sz3⟩
  rw [h_t3] at h3; dsimp only at h3 ⊢
  rw [h3]
  -- Stage 4
  rw [hNRP]
  set ab := PolyWit.buildAB inst bt c3 (e1.trans (e2.trans e3))
  have hab : rawBuildAB ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n)))
      (ofCB c3) = (ofCB ab.cb', vec3ToList ab.aW, vec3ToList ab.bW) :=
    rawBuildAB_ofCB inst bt c3 (e1.trans (e2.trans e3))
  rw [hab]
  exact rawBuildFullCircuitTail_ofCB inst bt ab (e1.trans (e2.trans e3)) wTree wZ wKA
    (Nat.lt_of_lt_of_le ltTree (e2.trans e3).1) (Nat.lt_of_lt_of_le ltZ e3.1) ltKA
    (fun w => by rw [(e2.trans e3).2 w wTree ltTree, corTree w])
    (fun w => by rw [e3.2 w wZ ltZ, corZ w]) corKA (by have := bt.size_le; omega)

/-! ## Section 2: Encoding `FullCircuitRaw` into `encodeLengthProductRowSystem` Bits -/

def encRawIntVec2 (v : ℤ × ℤ) : List Bool := encInt v.1 ++ encInt v.2

def rawEdgeToVec (e : RawIntEdge) : ℤ × ℤ := (e.2.re - e.1.re, e.2.im - e.1.im)

lemma rawEdgeToVec_polyTM : PolyTM encRawIntEdge encRawIntVec2 rawEdgeToVec := by
  have hreix : PolyTM encGaussianInt (fun p : ℤ × ℤ => encInt p.1 ++ encInt p.2) (fun g => (g.re, g.im)) :=
    PolyTM.reindex (ea := encGaussianInt) (eb := fun p : ℤ × ℤ => encInt p.1 ++ encInt p.2)
      (f := fun g => (g.re, g.im)) (fun _ => rfl)
  have hfst : PolyTM (fun p : ℤ × ℤ => encInt p.1 ++ encInt p.2) encInt Prod.fst :=
    splitEncInt.fst_concat (eb := encInt)
  have hsnd : PolyTM (fun p : ℤ × ℤ => encInt p.1 ++ encInt p.2) encInt Prod.snd :=
    splitEncInt.snd_concat (eb := encInt)
  have hgRe1 := PolyTM.comp hreix hfst
  have hgIm1 := PolyTM.comp hreix hsnd
  have hgRe : PolyTM encGaussianInt encInt (fun g => g.re) := PolyTM.of_eq (fun _ => rfl) hgRe1
  have hgIm : PolyTM encGaussianInt encInt (fun g => g.im) := PolyTM.of_eq (fun _ => rfl) hgIm1
  have ha : PolyTM encRawIntEdge encGaussianInt (fun e => e.1) :=
    splitEncGaussianInt.fst_concat (eb := encGaussianInt)
  have hb : PolyTM encRawIntEdge encGaussianInt (fun e => e.2) :=
    splitEncGaussianInt.snd_concat (eb := encGaussianInt)
  have haRe : PolyTM encRawIntEdge encInt (fun e => e.1.re) := PolyTM.comp ha hgRe
  have haIm : PolyTM encRawIntEdge encInt (fun e => e.1.im) := PolyTM.comp ha hgIm
  have hbRe : PolyTM encRawIntEdge encInt (fun e => e.2.re) := PolyTM.comp hb hgRe
  have hbIm : PolyTM encRawIntEdge encInt (fun e => e.2.im) := PolyTM.comp hb hgIm
  have hdx := PolyTM.comp₂ hbRe haRe PolyTM.intSub
  have hdy := PolyTM.comp₂ hbIm haIm PolyTM.intSub
  exact PolyTM.concat hdx hdy

def rawBuildAlphaTable (P : RawParams) : List (List ℕ) :=
  (rpNRange P).map (fun m => (rpMRange P).map (fun e => rawAlphaWireIdx P m e))

lemma rawBuildAlphaTable_polyTM : PolyTM encRawParams (encList (encList encNat)) rawBuildAlphaTable := by
  have hinner : PolyTM (encProd (encProd encRawParams encNat) encNat) encNat
      (fun p => rawAlphaWireIdx p.1.1 p.1.2 p.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd))
      rawAlphaWireIdx_polyTM
  have hrow : PolyTM (encProd encRawParams encNat) (encList encNat)
      (fun p => (rpMRange p.1).map (fun e => rawAlphaWireIdx p.1 p.2 e)) :=
    PolyTM.comp (PolyTM.pair (PolyTM.id (encProd encRawParams encNat))
        (PolyTM.comp (g := rpMRange) PolyTM.fst rpMRange_polyTM))
      (PolyTM.listMap (ea := encProd encRawParams encNat) (f := fun p e => rawAlphaWireIdx p.1 p.2 e) splitEncNat hinner)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) rpNRange_polyTM)
      (PolyTM.listMap (ea := encRawParams) (f := fun P m => (rpMRange P).map (fun e => rawAlphaWireIdx P m e))
        splitEncNat hrow))

def rawBuildRowTerms (nRange : List ℕ) (alphaTab : List (List ℕ)) (row : List (List ℕ)) : List RowSysRawTerm :=
  nRange.map (fun m => (row.getD m [], alphaTab.getD m []))

lemma rawBuildRowTerms_polyTM :
    PolyTM (encProd (encProd (encList encNat) (encList (encList encNat))) (encList (encList encNat)))
      (encList encRawRowTerm) (fun p => rawBuildRowTerms p.1.1 p.1.2 p.2) := by
  let eCtx := encProd (encList (encList encNat)) (encList (encList encNat))
  have hitem : PolyTM (encProd eCtx encNat) encRawRowTerm
      (fun p => (p.1.2.getD p.2 [], p.1.1.getD p.2 [])) :=
    PolyTM.concat
      (PolyTM.comp₂ (PolyTM.snd_of PolyTM.fst) PolyTM.snd (PolyTM.listGetD (splitEncList splitEncNat) []))
      (PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) PolyTM.snd (PolyTM.listGetD (splitEncList splitEncNat) []))
  have hmap := PolyTM.listMap (ea := eCtx) (encB := encRawRowTerm)
    (f := fun ctx m => (ctx.2.getD m [], ctx.1.getD m [])) splitEncNat hitem
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd) (PolyTM.fst_of PolyTM.fst)) hmap)

def rawConnToRowSystemBits (x : RawNormConn) : List Bool :=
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
  encNat (rpK P) ++
  encList (encList encRawRowTerm) rowTerms ++
  encOption (encList encRawRowTerm) (some strictTerms)

private lemma toBits {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (hf : PolyTM ea eb f) : PolyTM ea _root_.id (fun a => eb (f a)) :=
  PolyTM.comp hf (PolyTM.reindex (ea := eb) (eb := _root_.id) (f := eb) (fun _ => rfl))

lemma rawConnToRowSystemBits_polyTM :
    PolyTM encRawNormConn _root_.id rawConnToRowSystemBits := by
  have hres := rawBuildFullCircuit_polyTM
  have hP := PolyTM.fst_of hres
  have hfc := PolyTM.snd_of hres
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) (fun x => x.2) :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have hedges := PolyTM.comp hpolys rawAllEdges_polyTM
  have hvecsMap : PolyTM (encList encRawIntEdge) (encList encRawIntVec2) (List.map rawEdgeToVec) := by
    have hitem : PolyTM (encProd encNat encRawIntEdge) encRawIntVec2 (fun p => rawEdgeToVec p.2) :=
      PolyTM.comp PolyTM.snd rawEdgeToVec_polyTM
    have hm := PolyTM.listMap (ea := encNat) (encB := encRawIntVec2) (f := fun _ e => rawEdgeToVec e)
      splitEncRawIntEdge hitem
    have hpair := PolyTM.pair (PolyTM.const (encList encRawIntEdge) encNat 0) (PolyTM.id (encList encRawIntEdge))
    have hcomp := PolyTM.comp hpair hm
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
  have hstrictOpt := PolyTM.comp hstrictTerms (PolyTM.some (encList encRawRowTerm))
  have hm := PolyTM.comp (g := rpM) hP rpM_polyTM
  have hcb := PolyTM.fst_of hfc
  have hnumIn := PolyTM.fst_of (PolyTM.fst_of hcb)
  have hnumG := PolyTM.snd_of (PolyTM.fst_of hcb)
  have hgates := PolyTM.comp (PolyTM.snd_of hcb) (PolyTM.listReverse splitEncUpRawGate)
  have hacc := PolyTM.fst_of (PolyTM.snd_of hfc)
  have hW := PolyTM.comp (g := rpW) hP rpW_polyTM
  have hK := PolyTM.comp (g := rpK) hP rpK_polyTM
  -- Concatenate all 10 prefix-free bitstreams
  have hp1 := PolyTM.append_bits (toBits hm) (toBits hvecs)
  have hp2 := PolyTM.append_bits (toBits hnumIn) (toBits hnumG)
  have hp3 := PolyTM.append_bits (toBits hgates) (toBits hacc)
  have hp4 := PolyTM.append_bits (toBits hW) (toBits hK)
  have hp5 := PolyTM.append_bits (toBits hrowTerms) (toBits hstrictOpt)
  have h12 := PolyTM.append_bits hp1 hp2
  have h34 := PolyTM.append_bits hp3 hp4
  have h1234 := PolyTM.append_bits h12 h34
  have hall := PolyTM.append_bits h1234 hp5
  exact PolyTM.of_eq (fun x => by simp only [rawConnToRowSystemBits, List.append_assoc, Function.comp_apply]) hall

private lemma encGate_toGate_eq {n k : ℕ} (g : RawGate)
    (hwf : match g with | .const _ => True | .not s => s < n + k | .and s₁ s₂ => s₁ < n + k ∧ s₂ < n + k) :
    encGate (CircuitBuilder.RawGate.toGate g hwf) = encUpRawGate g := by
  cases g <;> rfl

private lemma encList_map_congr' {α β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → β) (g : α → γ) (h : ∀ a, eb (f a) = ec (g a)) (xs : List α) :
    encList eb (xs.map f) = encList ec (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encList, h a, ih]

private lemma finRange_map_val_eq (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

private lemma vecToList_encFinFun {W numWires : ℕ} (f : Fin W → ℕ) (h : ∀ b, f b < numWires) :
    encList encNat (vecToList f) = encFinFun (fun i : Fin numWires => encNat i.1) (fun b => ⟨f b, h b⟩) := by
  unfold vecToList encFinFun
  rw [List.ofFn_eq_map]
  exact encList_map_congr' encNat (fun i : Fin numWires => encNat i.1) f (fun b => ⟨f b, h b⟩)
    (fun _ => rfl) (List.finRange W)

private lemma encBoolCircuit_toBoolCircuit_eq {n : ℕ} (cb : CircuitBuilder n) :
    encNat n ++ encNat cb.gates.size ++ encList encUpRawGate cb.gates.toList.reverse.reverse =
      encBoolCircuit cb.toBoolCircuit := by
  rw [List.reverse_reverse]
  unfold encBoolCircuit CircuitBuilder.toBoolCircuit
  dsimp only
  congr 1
  have hgen : ∀ (xs : List (Fin cb.gates.size)),
      encList (fun k : Fin cb.gates.size => encGate (CircuitBuilder.RawGate.toGate cb.gates[k.1] (cb.wf k.1 k.2))) xs =
      encList encUpRawGate (xs.map fun k => cb.gates[k.1]) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons k t ih =>
      simp only [List.map_cons, encList, ih]
      congr 2
      exact encGate_toGate_eq cb.gates[k.1] (cb.wf k.1 k.2)
  rw [hgen]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.getElem_toList, List.getElem_map, List.getElem_finRange, Fin.val_cast]

lemma rawConnToRowSystemBits_eq (inst : NormalizedConnInstance) :
    rawConnToRowSystemBits (normConnToRaw inst) = encodeLengthProductRowSystem (connToRowSystemPoly inst) := by
  unfold rawConnToRowSystemBits connToRowSystemPoly fullCircuitToRowSystem encodeLengthProductRowSystem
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
  -- 1. m
  have hm_eq : rpM P = inst.numEdges := hM
  -- 2. vecs
  have hvecs_eq : encList encRawIntVec2 ((rawAllEdges (normConnToRaw inst).2).map rawEdgeToVec) =
      encFinFun encIntVec2 (fun e => inst.edgeVec e) := by
    rw [rawAllEdges_eq inst]
    unfold encFinFun
    rw [List.ofFn_eq_map, List.map_map]
    have hlen : inst.allEdges = (List.finRange inst.allEdges.length).map inst.allEdges.get := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp
    conv_lhs => rw [hlen]
    rw [List.map_map]
    exact encList_map_congr' encRawIntVec2 encIntVec2 _ _ (fun i => rfl) (List.finRange inst.allEdges.length)
  -- 3. circuit
  have hcirc_eq : encNat (PolyWit.witnessLen inst) ++ encNat fc.cb.gates.size ++
      encList encUpRawGate fc.cb.gates.toList.reverse.reverse = encBoolCircuit fc.cb.toBoolCircuit :=
    encBoolCircuit_toBoolCircuit_eq fc.cb
  -- 4. alpha table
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
  -- 5. rowTerms helper
  have hterms_eq : ∀ (ws : Fin inst.n → Fin (WOf inst) → ℕ)
      (hlt : ∀ m b, ws m b < fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates),
      encList encRawRowTerm (rawBuildRowTerms (rpNRange P) (rawBuildAlphaTable P) (vec2ToList ws)) =
      encList encRowTermSpec ((List.finRange inst.n).map fun m =>
        { coeffWires := fun b => ⟨ws m b, hlt m b⟩
          alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e, PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }) := by
    intro ws hlt
    rw [halpha, show rpNRange P = List.range inst.n from hNR, ← finRange_map_val_eq inst.n]
    unfold rawBuildRowTerms
    rw [List.map_map]
    refine encList_map_congr' encRawRowTerm encRowTermSpec _ _ (fun m => ?_) (List.finRange inst.n)
    dsimp only [Function.comp_apply, encRawRowTerm, encRowTermSpec]
    rw [vec2ToList_getD ws m, vec2ToList_getD (fun m e => PolyWit.alphaWireIdx inst m e) m]
    congr 1
    · exact vecToList_encFinFun (ws m) (hlt m)
    · exact vecToList_encFinFun (fun e => PolyWit.alphaWireIdx inst m e) (PolyWit.alphaWireIdx_lt inst fc.cb m)
  -- 6. weak rows
  have hweak_eq : encList (encList encRawRowTerm)
      ((vec3ToList fc.weakW).map (rawBuildRowTerms (rpNRange P) (rawBuildAlphaTable P))) =
      encFinFun (encList encRowTermSpec) (fun ℓ =>
        (List.finRange inst.n).map fun m =>
          { coeffWires := fun b => ⟨fc.weakW ℓ m b, fc.ltWeak ℓ m b⟩
            alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e, PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }) := by
    unfold vec3ToList encFinFun
    rw [List.ofFn_eq_map, List.map_map]
    exact encList_map_congr' (encList encRawRowTerm) (encList encRowTermSpec) _ _
      (fun ℓ => hterms_eq (fc.weakW ℓ) (fc.ltWeak ℓ)) (List.finRange (PolyWit.KRows inst))
  -- 7. strict row
  have hstrict_eq : encOption (encList encRawRowTerm)
      (some (rawBuildRowTerms (rpNRange P) (rawBuildAlphaTable P) (vec2ToList fc.strictW))) =
      encOption (encList encRowTermSpec)
        (some ((List.finRange inst.n).map fun m =>
          { coeffWires := fun b => ⟨fc.strictW m b, fc.ltStrict m b⟩
            alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e, PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ })) := by
    simp only [encOption]
    congr 1
    exact hterms_eq fc.strictW fc.ltStrict
  -- 8. Assemble all 10 components
  rw [hm_eq, hW, hK, hvecs_eq, hweak_eq, hstrict_eq]
  simp only [List.append_assoc]
  rw [← List.append_assoc (encNat (PolyWit.witnessLen inst)),
    ← List.append_assoc (encNat (PolyWit.witnessLen inst) ++ encNat fc.cb.gates.size), hcirc_eq]
  rfl

/-! ## Section 3: Final `PolyTM` Deliverables -/

/-- Deliverable 2: `connToRowSystemPoly` is computable in polynomial time by a `TM2`. -/
theorem connToRowSystemPoly_polyTM :
    PolyTM encodeNormalizedConn encodeLengthProductRowSystem connToRowSystemPoly := by
  obtain ⟨m⟩ := rawConnToRowSystemBits_polyTM
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun inst => ?_⟩⟩
  rw [encodeNormalizedConn_eq_raw inst, ← rawConnToRowSystemBits_eq inst]
  exact m.outputsFun (normConnToRaw inst)

/-- `connToPLLETRPoly` is computable in polynomial time by a `TM2`. -/
theorem connToPLLETRPoly_polyTM :
    PolyTM encodeNormalizedConn encodePLLETR connToPLLETRPoly := by
  obtain ⟨P, hP⟩ := connToRowSystemPoly_numInputs_bound
  let encSub : {S : LengthProductRowSystem // S.circuit.numInputs ≤ P.eval (encodeLengthProductRowSystem S).length} → List Bool :=
    fun S => encodeLengthProductRowSystem S.1
  have h1 : PolyTM encodeNormalizedConn encSub (fun inst => ⟨connToRowSystemPoly inst, hP inst⟩) := by
    obtain ⟨m⟩ := connToRowSystemPoly_polyTM
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun inst => m.outputsFun inst⟩⟩
  have h2 : PolyTM encSub encodePLLETR (fun S => rowSystemToPLLETR S.1) :=
    rowSystemToPLLETR_polyTM_of_bound P
  exact PolyTM.of_eq (fun inst => by unfold connToPLLETRPoly; rfl) (h1.comp h2)

/-- Deliverable 4: the complete upper-bound reduction `connToPLLETRPoly ∘ normalizeConn`
is computable in polynomial time by a `TM2`. -/
theorem connToPLLETRPoly_normalize_polyTM :
    PolyTM encodeConn encodePLLETR (fun inst => connToPLLETRPoly (normalizeConn inst)) := by
  obtain ⟨m⟩ := normalizeConn_polyTM.comp connToPLLETRPoly_polyTM
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun inst => m.outputsFun inst⟩⟩

end ConnLean
