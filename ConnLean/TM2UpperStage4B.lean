import ConnLean.TM2UpperStage4A

/-!
# Stage 4B: `buildSepRow`, `buildConstRow`, `buildSpecRow`, `buildAB`

Raw `PolyTM` implementations, `ExtLen` bounds, and exact `ofCB` agreement lemmas for
`PolyWit.buildSepRow`, `PolyWit.buildConstRow`, `PolyWit.buildSpecRow`, and `PolyWit.buildAB`.
-/

namespace ConnLean

/-! ## Section 1: `rawBuildSepRow` -/

abbrev RawSepData := (ℕ × ℕ) × (RawIntTri × RawIntTri)

def encRawSepData : RawSepData → List Bool :=
  encProd (encProd encNat encNat) (encProd encRawIntTri encRawIntTri)

def rawSepData (polys : List RawNormPoly) (triPairs : List RawTriPair) (pIdx : ℕ) : RawSepData :=
  let tp := triPairs.getD pIdx ((0, 0), (0, 0))
  let Δi := (polys.getD tp.1.1 ([], [])).2.getD tp.1.2 (0, 0, 0)
  let Δj := (polys.getD tp.2.1 ([], [])).2.getD tp.2.2 (0, 0, 0)
  ((tp.1.1, tp.2.1), (Δi, Δj))

def rawTriV0 (t : RawIntTri) : GaussianInt := t.1
def rawTriV1 (t : RawIntTri) : GaussianInt := t.2.1
def rawTriV2 (t : RawIntTri) : GaussianInt := t.2.2

lemma rawTriV0_polyTM : PolyTM encRawIntTri encGaussianInt rawTriV0 :=
  splitEncGaussianInt.fst_concat (eb := fun p : GaussianInt × GaussianInt => encGaussianInt p.1 ++ encGaussianInt p.2)

lemma rawTriV1_polyTM : PolyTM encRawIntTri encGaussianInt rawTriV1 :=
  PolyTM.comp
    (splitEncGaussianInt.snd_concat (eb := fun p : GaussianInt × GaussianInt => encGaussianInt p.1 ++ encGaussianInt p.2))
    (splitEncGaussianInt.fst_concat (eb := encGaussianInt))

lemma rawTriV2_polyTM : PolyTM encRawIntTri encGaussianInt rawTriV2 :=
  PolyTM.comp
    (splitEncGaussianInt.snd_concat (eb := fun p : GaussianInt × GaussianInt => encGaussianInt p.1 ++ encGaussianInt p.2))
    (splitEncGaussianInt.snd_concat (eb := encGaussianInt))

def rawTriVert (t : RawIntTri) (q : ℕ) : GaussianInt :=
  if q == 0 then rawTriV0 t else if q == 1 then rawTriV1 t else rawTriV2 t

lemma rawTriVert_polyTM :
    PolyTM (encProd encRawIntTri encNat) encGaussianInt (fun p => rawTriVert p.1 p.2) := by
  let E := encProd encRawIntTri encNat
  have ht : PolyTM E encRawIntTri Prod.fst := PolyTM.fst
  have hq : PolyTM E encNat Prod.snd := PolyTM.snd
  have hv0 := PolyTM.comp ht rawTriV0_polyTM
  have hv1 := PolyTM.comp ht rawTriV1_polyTM
  have hv2 := PolyTM.comp ht rawTriV2_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite (PolyTM.comp₂ hq (PolyTM.const E encNat 0) PolyTM.natBeq) hv0
      (PolyTM.ite (PolyTM.comp₂ hq (PolyTM.const E encNat 1) PolyTM.natBeq) hv1 hv2))

lemma rawTriVert_eq (Δ : IntTriangle) (q : Fin 3) :
    rawTriVert (intTriToRaw' Δ) q.1 = Δ.v q := by
  fin_cases q <;> rfl

lemma rawSepData_polyTM :
    PolyTM (encProd (encProd (encList encRawNormPoly) (encList encRawTriPair)) encNat) encRawSepData
      (fun t => rawSepData t.1.1 t.1.2 t.2) := by
  let E := encProd (encProd (encList encRawNormPoly) (encList encRawTriPair)) encNat
  let eNN : ℕ × ℕ → List Bool := fun p => encNat p.1 ++ encNat p.2
  have hpolys : PolyTM E (encList encRawNormPoly) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have htpL : PolyTM E (encList encRawTriPair) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.2) := PolyTM.snd
  have htp : PolyTM E encRawTriPair (fun t => t.1.2.getD t.2 ((0, 0), (0, 0))) :=
    PolyTM.comp₂ htpL hpIdx (PolyTM.listGetD splitEncRawTriPair ((0, 0), (0, 0)))
  have htp1 : PolyTM E eNN (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).1) :=
    PolyTM.comp htp ((splitEncNat.append splitEncNat).fst_concat (eb := eNN))
  have htp2 : PolyTM E eNN (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).2) :=
    PolyTM.comp htp ((splitEncNat.append splitEncNat).snd_concat (eb := eNN))
  have hi : PolyTM E encNat (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).1.1) :=
    PolyTM.comp htp1 (splitEncNat.fst_concat (eb := encNat))
  have hti : PolyTM E encNat (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).1.2) :=
    PolyTM.comp htp1 (splitEncNat.snd_concat (eb := encNat))
  have hj : PolyTM E encNat (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).2.1) :=
    PolyTM.comp htp2 (splitEncNat.fst_concat (eb := encNat))
  have htj : PolyTM E encNat (fun t => (t.1.2.getD t.2 ((0, 0), (0, 0))).2.2) :=
    PolyTM.comp htp2 (splitEncNat.snd_concat (eb := encNat))
  have hPi := PolyTM.comp (PolyTM.comp₂ hpolys hi (PolyTM.listGetD splitEncRawNormPoly ([], [])))
    ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri))
  have hPj := PolyTM.comp (PolyTM.comp₂ hpolys hj (PolyTM.listGetD splitEncRawNormPoly ([], [])))
    ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri))
  have hDi := PolyTM.comp₂ hPi hti (PolyTM.listGetD splitEncRawIntTri (0, 0, 0))
  have hDj := PolyTM.comp₂ hPj htj (PolyTM.listGetD splitEncRawIntTri (0, 0, 0))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.pair hi hj) (PolyTM.pair hDi hDj))

lemma rawSepData_eq (inst : NormalizedConnInstance) (pIdx : Fin (PolyWit.PCount inst)) :
    let tp := inst.triPairs.get pIdx
    let Δi := (inst.pieces tp.i).triangles.get tp.ti
    let Δj := (inst.pieces tp.j).triangles.get tp.tj
    rawSepData (normConnToRaw inst).2 (rawTriPairs (normConnToRaw inst).2 (List.range inst.n)) pIdx.1 =
      ((tp.i.1, tp.j.1), (intTriToRaw' Δi, intTriToRaw' Δj)) := by
  rcases pIdx with ⟨k, hk⟩
  have hk' : k < inst.triPairs.length := hk
  dsimp only [rawSepData]
  rw [rawTriPairs_eq inst]
  have hlen : k < (inst.triPairs.map (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)))).length := by
    simp [hk']
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]
  dsimp only
  set tp := inst.triPairs[k]'hk'
  have hPi : ((normConnToRaw inst).2.getD tp.i.1 ([], [])).2 =
      (inst.pieces tp.i).triangles.map intTriToRaw' := by
    unfold normConnToRaw
    rw [List.getD_eq_getElem _ _ (by simp [tp.i.2])]
    simp [normPolyToRaw]
  have hPj : ((normConnToRaw inst).2.getD tp.j.1 ([], [])).2 =
      (inst.pieces tp.j).triangles.map intTriToRaw' := by
    unfold normConnToRaw
    rw [List.getD_eq_getElem _ _ (by simp [tp.j.2])]
    simp [normPolyToRaw]
  rw [hPi, hPj]
  rw [List.getD_eq_getElem _ _ (by simp [tp.ti.2]), List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simp [tp.tj.2]), List.getElem_map]
  rfl

-- Part 1a: 4 `rawSelect3Int`s for `Δi.sideVec` and `Δj.sideVec`
abbrev SepMid1a := RawCB × ((List ℕ × List ℕ) × (List ℕ × List ℕ))

def encSepMid1a : SepMid1a → List Bool :=
  encProd encRawCB (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat)))

def rawSepPart1a (P : RawParams) (c : RawCB) (pIdx : ℕ) (Δi Δj : RawIntTri) : SepMid1a :=
  let r1 := rawSelect3Int P c pIdx ((rawTriV1 Δi).re - (rawTriV0 Δi).re) ((rawTriV2 Δi).re - (rawTriV1 Δi).re) ((rawTriV0 Δi).re - (rawTriV2 Δi).re)
  let r2 := rawSelect3Int P r1.1 pIdx ((rawTriV1 Δi).im - (rawTriV0 Δi).im) ((rawTriV2 Δi).im - (rawTriV1 Δi).im) ((rawTriV0 Δi).im - (rawTriV2 Δi).im)
  let r3 := rawSelect3Int P r2.1 pIdx ((rawTriV1 Δj).re - (rawTriV0 Δj).re) ((rawTriV2 Δj).re - (rawTriV1 Δj).re) ((rawTriV0 Δj).re - (rawTriV2 Δj).re)
  let r4 := rawSelect3Int P r3.1 pIdx ((rawTriV1 Δj).im - (rawTriV0 Δj).im) ((rawTriV2 Δj).im - (rawTriV1 Δj).im) ((rawTriV0 Δj).im - (rawTriV2 Δj).im)
  (r4.1, ((r1.2, r2.2), (r3.2, r4.2)))

-- Part 1b: 4 `rawSelect3Int`s for `Δi.v` and `Δj.v`
def rawSepPart1b (P : RawParams) (c4 : RawCB) (pIdx : ℕ) (Δi Δj : RawIntTri) : SepMid1a :=
  let r5 := rawSelect3Int P c4 pIdx (rawTriV0 Δi).re (rawTriV1 Δi).re (rawTriV2 Δi).re
  let r6 := rawSelect3Int P r5.1 pIdx (rawTriV0 Δi).im (rawTriV1 Δi).im (rawTriV2 Δi).im
  let r7 := rawSelect3Int P r6.1 pIdx (rawTriV0 Δj).re (rawTriV1 Δj).re (rawTriV2 Δj).re
  let r8 := rawSelect3Int P r7.1 pIdx (rawTriV0 Δj).im (rawTriV1 Δj).im (rawTriV2 Δj).im
  (r8.1, ((r5.2, r6.2), (r7.2, r8.2)))

-- Part 2a: 2 `rcbGaussMul` + 2 `rcbIntNeg`
abbrev SepMid2a := RawCB × ((List ℕ × List ℕ) × (List ℕ × List ℕ))

def encSepMid2a : SepMid2a → List Bool := encSepMid1a

def rawSepPart2a (P : RawParams) (c8 : RawCB) (tpi tpj : ℕ)
    (siRe siIm sjRe sjIm : List ℕ) : SepMid2a :=
  let wR := rpWRange P
  let r9 := rcbGaussMul c8 wR (rawZReWires P tpi) (rawZImWires P tpi) siRe siIm
  let r10 := rcbIntNeg r9.1 wR r9.2.1
  let r11 := rcbGaussMul r10.1 wR (rawZReWires P tpj) (rawZImWires P tpj) sjRe sjIm
  let r12 := rcbIntNeg r11.1 wR r11.2.1
  (r12.1, ((r9.2.2, r10.2), (r11.2.2, r12.2)))

-- Part 2b: 6 constants (`viqRe`, `viqIm`, `vjqRe`, `vjqIm`, `tiW`, `tjW`)
abbrev SepMid2b := RawCB × (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ))

def encSepMid2b : SepMid2b → List Bool :=
  encProd encRawCB
    (encProd
      (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd (encList encNat) (encList encNat)))

def rawSepPart2b (P : RawParams) (c12 : RawCB) (tpi tpj q : ℕ) (Δi Δj : RawIntTri) : SepMid2b :=
  let wR := rpWRange P; let wnR := rpWNRange P
  let viq := rawTriVert Δi q; let vjq := rawTriVert Δj q
  let r13 := rcbIntConst c12 wR viq.re
  let r14 := rcbIntConst r13.1 wR viq.im
  let r15 := rcbIntConst r14.1 wR vjq.re
  let r16 := rcbIntConst r15.1 wR vjq.im
  let r17 := rcbConstVec r16.1 wnR tpi
  let r18 := rcbConstVec r17.1 wnR tpj
  (r18.1, (((r13.2, r14.2), (r15.2, r16.2)), (r17.2, r18.2)))

-- Part 3a: first 4 muxes (`gRe, gIm, p1Re, p1Im`)
def rawSepPart3a (P : RawParams) (c18 : RawCB) (pIdx : ℕ)
    (ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm : List ℕ) : SepMid1a :=
  let wR := rpWRange P; let own := rpOffOwner P + pIdx
  let r19 := rcbMuxVec c18 wR own zjSIm ziSIm
  let r20 := rcbMuxVec r19.1 wR own nzjSRe nziSRe
  let r21 := rcbMuxVec r20.1 wR own viqRe vjqRe
  let r22 := rcbMuxVec r21.1 wR own viqIm vjqIm
  (r22.1, ((r19.2, r20.2), (r21.2, r22.2)))

-- Part 3b: last 4 muxes (`p2Re, p2Im, iW, jW`)
def rawSepPart3b (P : RawParams) (c22 : RawCB) (pIdx : ℕ)
    (viRe viIm vjRe vjIm tiW tjW : List ℕ) : SepMid1a :=
  let wR := rpWRange P; let wnR := rpWNRange P; let own := rpOffOwner P + pIdx
  let r23 := rcbMuxVec c22 wR own vjRe viRe
  let r24 := rcbMuxVec r23.1 wR own vjIm viIm
  let r25 := rcbMuxVec r24.1 wnR own tiW tjW
  let r26 := rcbMuxVec r25.1 wnR own tjW tiW
  (r26.1, ((r23.2, r24.2), (r25.2, r26.2)))

def rawBuildSepRow (P : RawParams) (polys : List RawNormPoly) (triPairs : List RawTriPair)
    (c : RawCB) (pIdx q : ℕ) : RawCB × List (List ℕ) × List (List ℕ) :=
  let sd := rawSepData polys triPairs pIdx
  let tpi := sd.1.1; let tpj := sd.1.2; let Δi := sd.2.1; let Δj := sd.2.2
  let m1a := rawSepPart1a P c pIdx Δi Δj
  let m1b := rawSepPart1b P m1a.1 pIdx Δi Δj
  let m2a := rawSepPart2a P m1b.1 tpi tpj m1a.2.1.1 m1a.2.1.2 m1a.2.2.1 m1a.2.2.2
  let m2b := rawSepPart2b P m2a.1 tpi tpj q Δi Δj
  let m3a := rawSepPart3a P m2b.1 pIdx m2a.2.1.1 m2a.2.1.2 m2a.2.2.1 m2a.2.2.2
    m2b.2.1.1.1 m2b.2.1.1.2 m2b.2.1.2.1 m2b.2.1.2.2
  let m3b := rawSepPart3b P m3a.1 pIdx m1b.2.1.1 m1b.2.1.2 m1b.2.2.1 m1b.2.2.2
    m2b.2.2.1 m2b.2.2.2
  let args : RawDiffDotArgs :=
    (((m3a.2.1.1, m3a.2.1.2), (m3b.2.2.1, m3b.2.2.2)),
     (((m3a.2.2.1, m3a.2.2.2), (m3b.2.1.1, m3b.2.1.2)), 0))
  rawBuildDiffDotRow P m3b.1 args

set_option maxHeartbeats 400000 in
private lemma rawSepPart1a_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encProd encRawIntTri encRawIntTri))) encRawCB) encSepMid1a
      (fun t => rawSepPart1a t.1.1 t.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat (encProd encRawIntTri encRawIntTri))) encRawCB
  let T := (RawParams × ℕ × RawIntTri × RawIntTri) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hDi : PolyTM E encRawIntTri (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hDj : PolyTM E encRawIntTri (fun t => t.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  have hi0 := PolyTM.comp hDi rawTriV0_polyTM
  have hi1 := PolyTM.comp hDi rawTriV1_polyTM
  have hi2 := PolyTM.comp hDi rawTriV2_polyTM
  have hj0 := PolyTM.comp hDj rawTriV0_polyTM
  have hj1 := PolyTM.comp hDj rawTriV1_polyTM
  have hj2 := PolyTM.comp hDj rawTriV2_polyTM
  have hsiR := PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hi1 gIntRe_polyTM) (PolyTM.comp hi0 gIntRe_polyTM) PolyTM.intSub)
    (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hi2 gIntRe_polyTM) (PolyTM.comp hi1 gIntRe_polyTM) PolyTM.intSub)
      (PolyTM.comp₂ (PolyTM.comp hi0 gIntRe_polyTM) (PolyTM.comp hi2 gIntRe_polyTM) PolyTM.intSub))
  have hsiI := PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hi1 gIntIm_polyTM) (PolyTM.comp hi0 gIntIm_polyTM) PolyTM.intSub)
    (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hi2 gIntIm_polyTM) (PolyTM.comp hi1 gIntIm_polyTM) PolyTM.intSub)
      (PolyTM.comp₂ (PolyTM.comp hi0 gIntIm_polyTM) (PolyTM.comp hi2 gIntIm_polyTM) PolyTM.intSub))
  have hsjR := PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hj1 gIntRe_polyTM) (PolyTM.comp hj0 gIntRe_polyTM) PolyTM.intSub)
    (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hj2 gIntRe_polyTM) (PolyTM.comp hj1 gIntRe_polyTM) PolyTM.intSub)
      (PolyTM.comp₂ (PolyTM.comp hj0 gIntRe_polyTM) (PolyTM.comp hj2 gIntRe_polyTM) PolyTM.intSub))
  have hsjI := PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hj1 gIntIm_polyTM) (PolyTM.comp hj0 gIntIm_polyTM) PolyTM.intSub)
    (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp hj2 gIntIm_polyTM) (PolyTM.comp hj1 gIntIm_polyTM) PolyTM.intSub)
      (PolyTM.comp₂ (PolyTM.comp hj0 gIntIm_polyTM) (PolyTM.comp hj2 gIntIm_polyTM) PolyTM.intSub))
  let f1 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 t.2 t.1.2.1 ((rawTriV1 t.1.2.2.1).re - (rawTriV0 t.1.2.2.1).re) ((rawTriV2 t.1.2.2.1).re - (rawTriV1 t.1.2.2.1).re) ((rawTriV0 t.1.2.2.1).re - (rawTriV2 t.1.2.2.1).re)
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f1, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hsiR)) hc) rawSelect3Int_polyTM)
  let f2 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f1 t).1 t.1.2.1 ((rawTriV1 t.1.2.2.1).im - (rawTriV0 t.1.2.2.1).im) ((rawTriV2 t.1.2.2.1).im - (rawTriV1 t.1.2.2.1).im) ((rawTriV0 t.1.2.2.1).im - (rawTriV2 t.1.2.2.1).im)
  have hr2 : PolyTM E (encProd encRawCB (encList encNat)) f2 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f2, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hsiI)) (PolyTM.fst_of hr1)) rawSelect3Int_polyTM)
  let f3 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f2 t).1 t.1.2.1 ((rawTriV1 t.1.2.2.2).re - (rawTriV0 t.1.2.2.2).re) ((rawTriV2 t.1.2.2.2).re - (rawTriV1 t.1.2.2.2).re) ((rawTriV0 t.1.2.2.2).re - (rawTriV2 t.1.2.2.2).re)
  have hr3 : PolyTM E (encProd encRawCB (encList encNat)) f3 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f3, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hsjR)) (PolyTM.fst_of hr2)) rawSelect3Int_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f3 t).1 t.1.2.1 ((rawTriV1 t.1.2.2.2).im - (rawTriV0 t.1.2.2.2).im) ((rawTriV2 t.1.2.2.2).im - (rawTriV1 t.1.2.2.2).im) ((rawTriV0 t.1.2.2.2).im - (rawTriV2 t.1.2.2.2).im)
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f4, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hsjI)) (PolyTM.fst_of hr3)) rawSelect3Int_polyTM)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; unfold rawSepPart1a; dsimp only [f1, f2, f3, f4, Function.comp])
    (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4))))

set_option maxHeartbeats 400000 in
private lemma rawSepPart1b_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encProd encRawIntTri encRawIntTri))) encRawCB) encSepMid1a
      (fun t => rawSepPart1b t.1.1 t.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat (encProd encRawIntTri encRawIntTri))) encRawCB
  let T := (RawParams × ℕ × RawIntTri × RawIntTri) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hDi : PolyTM E encRawIntTri (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hDj : PolyTM E encRawIntTri (fun t => t.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  have hi0 := PolyTM.comp hDi rawTriV0_polyTM
  have hi1 := PolyTM.comp hDi rawTriV1_polyTM
  have hi2 := PolyTM.comp hDi rawTriV2_polyTM
  have hj0 := PolyTM.comp hDj rawTriV0_polyTM
  have hj1 := PolyTM.comp hDj rawTriV1_polyTM
  have hj2 := PolyTM.comp hDj rawTriV2_polyTM
  have hviR := PolyTM.pair (PolyTM.comp hi0 gIntRe_polyTM) (PolyTM.pair (PolyTM.comp hi1 gIntRe_polyTM) (PolyTM.comp hi2 gIntRe_polyTM))
  have hviI := PolyTM.pair (PolyTM.comp hi0 gIntIm_polyTM) (PolyTM.pair (PolyTM.comp hi1 gIntIm_polyTM) (PolyTM.comp hi2 gIntIm_polyTM))
  have hvjR := PolyTM.pair (PolyTM.comp hj0 gIntRe_polyTM) (PolyTM.pair (PolyTM.comp hj1 gIntRe_polyTM) (PolyTM.comp hj2 gIntRe_polyTM))
  have hvjI := PolyTM.pair (PolyTM.comp hj0 gIntIm_polyTM) (PolyTM.pair (PolyTM.comp hj1 gIntIm_polyTM) (PolyTM.comp hj2 gIntIm_polyTM))
  let f5 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 t.2 t.1.2.1 (rawTriV0 t.1.2.2.1).re (rawTriV1 t.1.2.2.1).re (rawTriV2 t.1.2.2.1).re
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f5, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hviR)) hc) rawSelect3Int_polyTM)
  let f6 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f5 t).1 t.1.2.1 (rawTriV0 t.1.2.2.1).im (rawTriV1 t.1.2.2.1).im (rawTriV2 t.1.2.2.1).im
  have hr6 : PolyTM E (encProd encRawCB (encList encNat)) f6 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f6, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hviI)) (PolyTM.fst_of hr5)) rawSelect3Int_polyTM)
  let f7 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f6 t).1 t.1.2.1 (rawTriV0 t.1.2.2.2).re (rawTriV1 t.1.2.2.2).re (rawTriV2 t.1.2.2.2).re
  have hr7 : PolyTM E (encProd encRawCB (encList encNat)) f7 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f7, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hvjR)) (PolyTM.fst_of hr6)) rawSelect3Int_polyTM)
  let f8 : T → RawCB × List ℕ := fun t => rawSelect3Int t.1.1 (f7 t).1 t.1.2.1 (rawTriV0 t.1.2.2.2).im (rawTriV1 t.1.2.2.2).im (rawTriV2 t.1.2.2.2).im
  have hr8 : PolyTM E (encProd encRawCB (encList encNat)) f8 :=
    PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; dsimp only [f8, Function.comp])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hvjI)) (PolyTM.fst_of hr7)) rawSelect3Int_polyTM)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, Δi, Δj⟩, c⟩; unfold rawSepPart1b; dsimp only [f5, f6, f7, f8, Function.comp])
    (PolyTM.pair (PolyTM.fst_of hr8) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr5) (PolyTM.snd_of hr6)) (PolyTM.pair (PolyTM.snd_of hr7) (PolyTM.snd_of hr8))))

private lemma rawSepPart2a_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat encNat)) encSepMid1a) encSepMid2a
      (fun t => rawSepPart2a t.1.1 t.2.1 t.1.2.1 t.1.2.2 t.2.2.1.1 t.2.2.1.2 t.2.2.2.1 t.2.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat encNat)) encSepMid1a
  let T := (RawParams × ℕ × ℕ) × SepMid1a
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have htpi : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have htpj : PolyTM E encNat (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc8 : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hsiR : PolyTM E (encList encNat) (fun t => t.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))
  have hsiI : PolyTM E (encList encNat) (fun t => t.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))
  have hsjR : PolyTM E (encList encNat) (fun t => t.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hsjI : PolyTM E (encList encNat) (fun t => t.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hziR := PolyTM.comp (PolyTM.pair hP htpi) rawZReWires_polyTM
  have hziI := PolyTM.comp (PolyTM.pair hP htpi) rawZImWires_polyTM
  have hzjR := PolyTM.comp (PolyTM.pair hP htpj) rawZReWires_polyTM
  have hzjI := PolyTM.comp (PolyTM.pair hP htpj) rawZImWires_polyTM
  let f9 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul t.2.1 (rpWRange t.1.1) (rawZReWires t.1.1 t.1.2.1) (rawZImWires t.1.1 t.1.2.1) t.2.2.1.1 t.2.2.1.2
  have hr9 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f9 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc8 hwR) (PolyTM.pair (PolyTM.pair hziR hziI) (PolyTM.pair hsiR hsiI))) rcbGaussMul_polyTM)
  let f10 : T → RawCB × List ℕ := fun t => rcbIntNeg (f9 t).1 (rpWRange t.1.1) (f9 t).2.1
  have hr10 : PolyTM E (encProd encRawCB (encList encNat)) f10 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr9) hwR) (PolyTM.fst_of (PolyTM.snd_of hr9))) rcbIntNeg_polyTM)
  let f11 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f10 t).1 (rpWRange t.1.1) (rawZReWires t.1.1 t.1.2.2) (rawZImWires t.1.1 t.1.2.2) t.2.2.2.1 t.2.2.2.2
  have hr11 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f11 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr10) hwR) (PolyTM.pair (PolyTM.pair hzjR hzjI) (PolyTM.pair hsjR hsjI))) rcbGaussMul_polyTM)
  let f12 : T → RawCB × List ℕ := fun t => rcbIntNeg (f11 t).1 (rpWRange t.1.1) (f11 t).2.1
  have hr12 : PolyTM E (encProd encRawCB (encList encNat)) f12 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr11) hwR) (PolyTM.fst_of (PolyTM.snd_of hr11))) rcbIntNeg_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr12) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hr9)) (PolyTM.snd_of hr10)) (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hr11)) (PolyTM.snd_of hr12))))

private lemma rawSepPart2b_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat encRawSepData)) encRawCB) encSepMid2b
      (fun t => rawSepPart2b t.1.1 t.2 t.1.2.2.1.1 t.1.2.2.1.2 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat encRawSepData)) encRawCB
  let T := (RawParams × ℕ × RawSepData) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hq : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hsd : PolyTM E encRawSepData (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have htpi : PolyTM E encNat (fun t => t.1.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of hsd)
  have htpj : PolyTM E encNat (fun t => t.1.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of hsd)
  have hDi : PolyTM E encRawIntTri (fun t => t.1.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of hsd)
  have hDj : PolyTM E encRawIntTri (fun t => t.1.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of hsd)
  have hc12 : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hviq := PolyTM.comp (PolyTM.pair hDi hq) rawTriVert_polyTM
  have hvjq := PolyTM.comp (PolyTM.pair hDj hq) rawTriVert_polyTM
  let f13 : T → RawCB × List ℕ := fun t => rcbIntConst t.2 (rpWRange t.1.1) (rawTriVert t.1.2.2.2.1 t.1.2.1).re
  have hr13 : PolyTM E (encProd encRawCB (encList encNat)) f13 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc12 hwR) (PolyTM.comp hviq gIntRe_polyTM)) rcbIntConst_polyTM)
  let f14 : T → RawCB × List ℕ := fun t => rcbIntConst (f13 t).1 (rpWRange t.1.1) (rawTriVert t.1.2.2.2.1 t.1.2.1).im
  have hr14 : PolyTM E (encProd encRawCB (encList encNat)) f14 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr13) hwR) (PolyTM.comp hviq gIntIm_polyTM)) rcbIntConst_polyTM)
  let f15 : T → RawCB × List ℕ := fun t => rcbIntConst (f14 t).1 (rpWRange t.1.1) (rawTriVert t.1.2.2.2.2 t.1.2.1).re
  have hr15 : PolyTM E (encProd encRawCB (encList encNat)) f15 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr14) hwR) (PolyTM.comp hvjq gIntRe_polyTM)) rcbIntConst_polyTM)
  let f16 : T → RawCB × List ℕ := fun t => rcbIntConst (f15 t).1 (rpWRange t.1.1) (rawTriVert t.1.2.2.2.2 t.1.2.1).im
  have hr16 : PolyTM E (encProd encRawCB (encList encNat)) f16 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr15) hwR) (PolyTM.comp hvjq gIntIm_polyTM)) rcbIntConst_polyTM)
  let f17 : T → RawCB × List ℕ := fun t => rcbConstVec (f16 t).1 (rpWNRange t.1.1) t.1.2.2.1.1
  have hr17 : PolyTM E (encProd encRawCB (encList encNat)) f17 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr16) hwnR) htpi) rcbConstVec_polyTM)
  let f18 : T → RawCB × List ℕ := fun t => rcbConstVec (f17 t).1 (rpWNRange t.1.1) t.1.2.2.1.2
  have hr18 : PolyTM E (encProd encRawCB (encList encNat)) f18 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr17) hwnR) htpj) rcbConstVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr18)
      (PolyTM.pair (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr13) (PolyTM.snd_of hr14)) (PolyTM.pair (PolyTM.snd_of hr15) (PolyTM.snd_of hr16)))
        (PolyTM.pair (PolyTM.snd_of hr17) (PolyTM.snd_of hr18))))

private lemma rawSepPart3a_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) (encProd encSepMid2a encSepMid2b)) encSepMid1a
      (fun t => rawSepPart3a t.1.1 t.2.2.1 t.1.2 t.2.1.2.1.1 t.2.1.2.1.2 t.2.1.2.2.1 t.2.1.2.2.2
        t.2.2.2.1.1.1 t.2.2.2.1.1.2 t.2.2.2.1.2.1 t.2.2.2.1.2.2) := by
  let E := encProd (encProd encRawParams encNat) (encProd encSepMid2a encSepMid2b)
  let T := (RawParams × ℕ) × SepMid2a × SepMid2b
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hm2a : PolyTM E encSepMid2a (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm2b : PolyTM E encSepMid2b (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hown := PolyTM.comp₂ (PolyTM.comp hP rpOffOwner_polyTM) hpIdx PolyTM.natAdd
  have hc18 := PolyTM.fst_of hm2b
  have hziSIm := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hm2a))
  have hnziSRe := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of hm2a))
  have hzjSIm := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hm2a))
  have hnzjSRe := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hm2a))
  have hviqRe := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hm2b)))
  have hviqIm := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hm2b)))
  have hvjqRe := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of hm2b)))
  have hvjqIm := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of hm2b)))
  let f19 : T → RawCB × List ℕ := fun t => rcbMuxVec t.2.2.1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.1.2.2.1 t.2.1.2.1.1
  have hr19 : PolyTM E (encProd encRawCB (encList encNat)) f19 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc18 hwR) (PolyTM.pair hown (PolyTM.pair hzjSIm hziSIm))) rcbMuxVec_polyTM)
  let f20 : T → RawCB × List ℕ := fun t => rcbMuxVec (f19 t).1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.1.2.2.2 t.2.1.2.1.2
  have hr20 : PolyTM E (encProd encRawCB (encList encNat)) f20 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr19) hwR) (PolyTM.pair hown (PolyTM.pair hnzjSRe hnziSRe))) rcbMuxVec_polyTM)
  let f21 : T → RawCB × List ℕ := fun t => rcbMuxVec (f20 t).1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.2.1.1.1 t.2.2.2.1.2.1
  have hr21 : PolyTM E (encProd encRawCB (encList encNat)) f21 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr20) hwR) (PolyTM.pair hown (PolyTM.pair hviqRe hvjqRe))) rcbMuxVec_polyTM)
  let f22 : T → RawCB × List ℕ := fun t => rcbMuxVec (f21 t).1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.2.1.1.2 t.2.2.2.1.2.2
  have hr22 : PolyTM E (encProd encRawCB (encList encNat)) f22 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr21) hwR) (PolyTM.pair hown (PolyTM.pair hviqIm hvjqIm))) rcbMuxVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr22) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr19) (PolyTM.snd_of hr20)) (PolyTM.pair (PolyTM.snd_of hr21) (PolyTM.snd_of hr22))))

private lemma rawSepPart3b_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) (encProd encRawCB (encProd encSepMid1a (encProd (encList encNat) (encList encNat))))) encSepMid1a
      (fun t => rawSepPart3b t.1.1 t.2.1 t.1.2 t.2.2.1.2.1.1 t.2.2.1.2.1.2 t.2.2.1.2.2.1 t.2.2.1.2.2.2
        t.2.2.2.1 t.2.2.2.2) := by
  let E := encProd (encProd encRawParams encNat) (encProd encRawCB (encProd encSepMid1a (encProd (encList encNat) (encList encNat))))
  let T := (RawParams × ℕ) × RawCB × SepMid1a × List ℕ × List ℕ
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc22 : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm1b : PolyTM E encSepMid1a (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have htiW : PolyTM E (encList encNat) (fun t => t.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have htjW : PolyTM E (encList encNat) (fun t => t.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hown := PolyTM.comp₂ (PolyTM.comp hP rpOffOwner_polyTM) hpIdx PolyTM.natAdd
  have hviRe := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hm1b))
  have hviIm := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of hm1b))
  have hvjRe := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hm1b))
  have hvjIm := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hm1b))
  let f23 : T → RawCB × List ℕ := fun t => rcbMuxVec t.2.1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.1.2.2.1 t.2.2.1.2.1.1
  have hr23 : PolyTM E (encProd encRawCB (encList encNat)) f23 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc22 hwR) (PolyTM.pair hown (PolyTM.pair hvjRe hviRe))) rcbMuxVec_polyTM)
  let f24 : T → RawCB × List ℕ := fun t => rcbMuxVec (f23 t).1 (rpWRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.1.2.2.2 t.2.2.1.2.1.2
  have hr24 : PolyTM E (encProd encRawCB (encList encNat)) f24 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr23) hwR) (PolyTM.pair hown (PolyTM.pair hvjIm hviIm))) rcbMuxVec_polyTM)
  let f25 : T → RawCB × List ℕ := fun t => rcbMuxVec (f24 t).1 (rpWNRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.2.1 t.2.2.2.2
  have hr25 : PolyTM E (encProd encRawCB (encList encNat)) f25 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr24) hwnR) (PolyTM.pair hown (PolyTM.pair htiW htjW))) rcbMuxVec_polyTM)
  let f26 : T → RawCB × List ℕ := fun t => rcbMuxVec (f25 t).1 (rpWNRange t.1.1) (rpOffOwner t.1.1 + t.1.2) t.2.2.2.2 t.2.2.2.1
  have hr26 : PolyTM E (encProd encRawCB (encList encNat)) f26 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr25) hwnR) (PolyTM.pair hown (PolyTM.pair htjW htiW))) rcbMuxVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr26) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr23) (PolyTM.snd_of hr24)) (PolyTM.pair (PolyTM.snd_of hr25) (PolyTM.snd_of hr26))))

private abbrev SepFullMid := SepMid1a × (SepMid2a × SepMid2b)

private def encSepFullMid : SepFullMid → List Bool :=
  encProd encSepMid1a (encProd encSepMid2a encSepMid2b)

private def rawSepFullMid (P : RawParams) (polys : List RawNormPoly) (triPairs : List RawTriPair)
    (c : RawCB) (pIdx q : ℕ) : SepFullMid :=
  let sd := rawSepData polys triPairs pIdx
  let tpi := sd.1.1; let tpj := sd.1.2; let Δi := sd.2.1; let Δj := sd.2.2
  let m1a := rawSepPart1a P c pIdx Δi Δj
  let m1b := rawSepPart1b P m1a.1 pIdx Δi Δj
  let m2a := rawSepPart2a P m1b.1 tpi tpj m1a.2.1.1 m1a.2.1.2 m1a.2.2.1 m1a.2.2.2
  let m2b := rawSepPart2b P m2a.1 tpi tpj q Δi Δj
  (m1b, (m2a, m2b))

private def rawSepMid1 (P : RawParams) (c : RawCB) (pIdx : ℕ) (sd : RawSepData) : SepMid1a × SepMid1a :=
  let m1a := rawSepPart1a P c pIdx sd.2.1 sd.2.2
  let m1b := rawSepPart1b P m1a.1 pIdx sd.2.1 sd.2.2
  (m1a, m1b)

private lemma rawSepMid1_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat encRawSepData)) encRawCB)
      (encProd encSepMid1a encSepMid1a)
      (fun t => rawSepMid1 t.1.1 t.2 t.1.2.1 t.1.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat encRawSepData)) encRawCB
  let T := (RawParams × ℕ × RawSepData) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have htris : PolyTM E (encProd encRawIntTri encRawIntTri) (fun t => t.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  let fm1a : T → SepMid1a := fun t => rawSepPart1a t.1.1 t.2 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2
  have hm1a : PolyTM E encSepMid1a fm1a :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx htris)) hc) rawSepPart1a_polyTM)
  let fm1b : T → SepMid1a := fun t => rawSepPart1b t.1.1 (fm1a t).1 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2
  have hm1b : PolyTM E encSepMid1a fm1b :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx htris)) (PolyTM.fst_of hm1a)) rawSepPart1b_polyTM)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, sd⟩, c⟩; unfold rawSepMid1; dsimp only [fm1a, fm1b])
    (PolyTM.pair hm1a hm1b)

private def rawSepMid2 (P : RawParams) (q : ℕ) (sd : RawSepData) (m1 : SepMid1a × SepMid1a) : SepFullMid :=
  let m1a := m1.1; let m1b := m1.2
  let m2a := rawSepPart2a P m1b.1 sd.1.1 sd.1.2 m1a.2.1.1 m1a.2.1.2 m1a.2.2.1 m1a.2.2.2
  let m2b := rawSepPart2b P m2a.1 sd.1.1 sd.1.2 q sd.2.1 sd.2.2
  (m1b, (m2a, m2b))

private lemma rawSepMid2_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat encRawSepData)) (encProd encSepMid1a encSepMid1a))
      encSepFullMid
      (fun t => rawSepMid2 t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  let E := encProd (encProd encRawParams (encProd encNat encRawSepData)) (encProd encSepMid1a encSepMid1a)
  let T := (RawParams × ℕ × RawSepData) × SepMid1a × SepMid1a
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hq : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hsd : PolyTM E encRawSepData (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hm1a : PolyTM E encSepMid1a (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm1b : PolyTM E encSepMid1a (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  let fm2a : T → SepMid2a := fun t => rawSepPart2a t.1.1 t.2.2.1 t.1.2.2.1.1 t.1.2.2.1.2 t.2.1.2.1.1 t.2.1.2.1.2 t.2.1.2.2.1 t.2.1.2.2.2
  have hm2a : PolyTM E encSepMid2a fm2a :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.fst_of hsd)) (PolyTM.pair (PolyTM.fst_of hm1b) (PolyTM.snd_of hm1a))) rawSepPart2a_polyTM)
  let fm2b : T → SepMid2b := fun t => rawSepPart2b t.1.1 (fm2a t).1 t.1.2.2.1.1 t.1.2.2.1.2 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2
  have hm2b : PolyTM E encSepMid2b fm2b :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hq hsd)) (PolyTM.fst_of hm2a)) rawSepPart2b_polyTM)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, q, sd⟩, m1a, m1b⟩; unfold rawSepMid2; dsimp only [fm2a, fm2b])
    (PolyTM.pair hm1b (PolyTM.pair hm2a hm2b))

private lemma rawSepFullMid_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair))) (encProd encRawCB (encProd encNat encNat)))
      encSepFullMid
      (fun t => rawSepFullMid t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair))) (encProd encRawCB (encProd encNat encNat))
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpt : PolyTM E (encProd (encList encRawNormPoly) (encList encRawTriPair)) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hpIdx : PolyTM E encNat (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hq : PolyTM E encNat (fun t => t.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hsd := PolyTM.comp (PolyTM.pair hpt hpIdx) rawSepData_polyTM
  have hm1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hpIdx hsd)) hc) rawSepMid1_polyTM
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, polys, triPairs⟩, c, pIdx, q⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hq hsd)) hm1) rawSepMid2_polyTM)

private def rawSepTail (P : RawParams) (pIdx : ℕ) (mid : SepFullMid) : RawCB × List (List ℕ) × List (List ℕ) :=
  let m1b := mid.1; let m2a := mid.2.1; let m2b := mid.2.2
  let m3a := rawSepPart3a P m2b.1 pIdx m2a.2.1.1 m2a.2.1.2 m2a.2.2.1 m2a.2.2.2
    m2b.2.1.1.1 m2b.2.1.1.2 m2b.2.1.2.1 m2b.2.1.2.2
  let m3b := rawSepPart3b P m3a.1 pIdx m1b.2.1.1 m1b.2.1.2 m1b.2.2.1 m1b.2.2.2
    m2b.2.2.1 m2b.2.2.2
  let args : RawDiffDotArgs :=
    (((m3a.2.1.1, m3a.2.1.2), (m3b.2.2.1, m3b.2.2.2)),
     (((m3a.2.2.1, m3a.2.2.2), (m3b.2.1.1, m3b.2.1.2)), 0))
  rawBuildDiffDotRow P m3b.1 args

private lemma rawSepTail_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) encSepFullMid)
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawSepTail t.1.1 t.1.2 t.2) := by
  let E := encProd (encProd encRawParams encNat) encSepFullMid
  let T := (RawParams × ℕ) × SepFullMid
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hm1b : PolyTM E encSepMid1a (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm2a : PolyTM E encSepMid2a (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hm2b : PolyTM E encSepMid2b (fun t => t.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  let fm3a : T → SepMid1a := fun t => rawSepPart3a t.1.1 t.2.2.2.1 t.1.2 t.2.2.1.2.1.1 t.2.2.1.2.1.2 t.2.2.1.2.2.1 t.2.2.1.2.2.2
    t.2.2.2.2.1.1.1 t.2.2.2.2.1.1.2 t.2.2.2.2.1.2.1 t.2.2.2.2.1.2.2
  have hm3a : PolyTM E encSepMid1a fm3a :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hpIdx) (PolyTM.pair hm2a hm2b)) rawSepPart3a_polyTM)
  let fm3b : T → SepMid1a := fun t => rawSepPart3b t.1.1 (fm3a t).1 t.1.2 t.2.1.2.1.1 t.2.1.2.1.2 t.2.1.2.2.1 t.2.1.2.2.2
    t.2.2.2.2.2.1 t.2.2.2.2.2.2
  have hm3b : PolyTM E encSepMid1a fm3b :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hpIdx) (PolyTM.pair (PolyTM.fst_of hm3a) (PolyTM.pair hm1b (PolyTM.snd_of (PolyTM.snd_of hm2b))))) rawSepPart3b_polyTM)
  have hargs : PolyTM E encRawDiffDotArgs (fun t =>
      ((((fm3a t).2.1.1, (fm3a t).2.1.2), ((fm3b t).2.2.1, (fm3b t).2.2.2)),
       ((((fm3a t).2.2.1, (fm3a t).2.2.2), ((fm3b t).2.1.1, (fm3b t).2.1.2)), 0))) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hm3a)) (PolyTM.snd_of (PolyTM.snd_of hm3b)))
      (PolyTM.pair (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hm3a)) (PolyTM.fst_of (PolyTM.snd_of hm3b))) (PolyTM.const E encInt 0))
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx⟩, mid⟩; unfold rawSepTail; dsimp only [fm3a, fm3b, Function.comp])
    (PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.fst_of hm3b) hargs)) rawBuildDiffDotRow_polyTM)

lemma rawBuildSepRow_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair))) (encProd encRawCB (encProd encNat encNat)))
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildSepRow t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair))) (encProd encRawCB (encProd encNat encNat))
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, polys, triPairs⟩, c, pIdx, q⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hpIdx) rawSepFullMid_polyTM) rawSepTail_polyTM)

private lemma rawSepPart1a_extLen (P : RawParams) (c : RawCB) (pIdx : ℕ) (Δi Δj : RawIntTri) (Wlen : ℕ)
    (h0 : 2 ≤ Wlen) (hSide : ∀ w ∈ rawSideWires P pIdx, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 4 * (24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6),
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart1a P c pIdx Δi Δj
    c.ExtLen r.1 (4 * (24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6)) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e1, hm1⟩ := rawSelect3Int_extLen P c pIdx _ _ _ Wlen h0 hSide (fun j hj => hwf j (by omega))
  rcases hr1 : rawSelect3Int P c pIdx ((rawTriV1 Δi).re - (rawTriV0 Δi).re) ((rawTriV2 Δi).re - (rawTriV1 Δi).re) ((rawTriV0 Δi).re - (rawTriV2 Δi).re) with ⟨c1, w1⟩
  rw [hr1] at e1 hm1
  obtain ⟨e2, hm2⟩ := rawSelect3Int_extLen P c1 pIdx _ _ _ Wlen h0 hSide (e1.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr2 : rawSelect3Int P c1 pIdx ((rawTriV1 Δi).im - (rawTriV0 Δi).im) ((rawTriV2 Δi).im - (rawTriV1 Δi).im) ((rawTriV0 Δi).im - (rawTriV2 Δi).im) with ⟨c2, w2⟩
  rw [hr2] at e2 hm2
  have e12 := e1.trans e2
  obtain ⟨e3, hm3⟩ := rawSelect3Int_extLen P c2 pIdx _ _ _ Wlen h0 hSide (e12.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr3 : rawSelect3Int P c2 pIdx ((rawTriV1 Δj).re - (rawTriV0 Δj).re) ((rawTriV2 Δj).re - (rawTriV1 Δj).re) ((rawTriV0 Δj).re - (rawTriV2 Δj).re) with ⟨c3, w3⟩
  rw [hr3] at e3 hm3
  have e13 := e12.trans e3
  obtain ⟨e4, hm4⟩ := rawSelect3Int_extLen P c3 pIdx _ _ _ Wlen h0 hSide (e13.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr4 : rawSelect3Int P c3 pIdx ((rawTriV1 Δj).im - (rawTriV0 Δj).im) ((rawTriV2 Δj).im - (rawTriV1 Δj).im) ((rawTriV0 Δj).im - (rawTriV2 Δj).im) with ⟨c4, w4⟩
  rw [hr4] at e4 hm4
  have heq : rawSepPart1a P c pIdx Δi Δj = (c4, ((w1, w2), (w3, w4))) := by
    unfold rawSepPart1a; dsimp only; rw [hr1, hr2, hr3, hr4]
  dsimp only; rw [heq]
  exact ⟨(e13.trans e4).mono (by omega) le_rfl, hm1, hm2, hm3, hm4⟩

private lemma rawSepPart1b_extLen (P : RawParams) (c4 : RawCB) (pIdx : ℕ) (Δi Δj : RawIntTri) (Wlen : ℕ)
    (h0 : 2 ≤ Wlen) (hSide : ∀ w ∈ rawSideWires P pIdx, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 4 * (24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6),
      (encNat (c4.1.1 + c4.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart1b P c4 pIdx Δi Δj
    c4.ExtLen r.1 (4 * (24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6)) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e5, hm5⟩ := rawSelect3Int_extLen P c4 pIdx _ _ _ Wlen h0 hSide (fun j hj => hwf j (by omega))
  rcases hr5 : rawSelect3Int P c4 pIdx (rawTriV0 Δi).re (rawTriV1 Δi).re (rawTriV2 Δi).re with ⟨c5, w5⟩
  rw [hr5] at e5 hm5
  obtain ⟨e6, hm6⟩ := rawSelect3Int_extLen P c5 pIdx _ _ _ Wlen h0 hSide (e5.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr6 : rawSelect3Int P c5 pIdx (rawTriV0 Δi).im (rawTriV1 Δi).im (rawTriV2 Δi).im with ⟨c6, w6⟩
  rw [hr6] at e6 hm6
  have e56 := e5.trans e6
  obtain ⟨e7, hm7⟩ := rawSelect3Int_extLen P c6 pIdx _ _ _ Wlen h0 hSide (e56.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr7 : rawSelect3Int P c6 pIdx (rawTriV0 Δj).re (rawTriV1 Δj).re (rawTriV2 Δj).re with ⟨c7, w7⟩
  rw [hr7] at e7 hm7
  have e57 := e56.trans e7
  obtain ⟨e8, hm8⟩ := rawSelect3Int_extLen P c7 pIdx _ _ _ Wlen h0 hSide (e57.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr8 : rawSelect3Int P c7 pIdx (rawTriV0 Δj).im (rawTriV1 Δj).im (rawTriV2 Δj).im with ⟨c8, w8⟩
  rw [hr8] at e8 hm8
  have heq : rawSepPart1b P c4 pIdx Δi Δj = (c8, ((w5, w6), (w7, w8))) := by
    unfold rawSepPart1b; dsimp only; rw [hr5, hr6, hr7, hr8]
  dsimp only; rw [heq]
  exact ⟨(e57.trans e8).mono (by omega) le_rfl, hm5, hm6, hm7, hm8⟩

private lemma rawSepPart2a_extLen (P : RawParams) (c8 : RawCB) (tpi tpj : ℕ)
    (siRe siIm sjRe sjIm : List ℕ) (Wlen : ℕ) (h0 : 2 ≤ Wlen)
    (hziR : ∀ w ∈ rawZReWires P tpi, (encNat w).length ≤ Wlen)
    (hziI : ∀ w ∈ rawZImWires P tpi, (encNat w).length ≤ Wlen)
    (hzjR : ∀ w ∈ rawZReWires P tpj, (encNat w).length ≤ Wlen)
    (hzjI : ∀ w ∈ rawZImWires P tpj, (encNat w).length ≤ Wlen)
    (hsiR : ∀ w ∈ siRe, (encNat w).length ≤ Wlen) (hsiI : ∀ w ∈ siIm, (encNat w).length ≤ Wlen)
    (hsjR : ∀ w ∈ sjRe, (encNat w).length ≤ Wlen) (hsjI : ∀ w ∈ sjIm, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 2 * (4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
        ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1)) + 2 * (31 * (rpWRange P).length + 1),
      (encNat (c8.1.1 + c8.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart2a P c8 tpi tpj siRe siIm sjRe sjIm
    c8.ExtLen r.1 (2 * (4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
        ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1)) + 2 * (31 * (rpWRange P).length + 1)) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e9, _, _, hm9r, hm9i⟩ := rcbGaussMul_extLen c8 (rpWRange P) (rawZReWires P tpi) (rawZImWires P tpi) siRe siIm h0 hziR hziI hsiR hsiI (fun j hj => hwf j (by omega))
  rcases hr9 : rcbGaussMul c8 (rpWRange P) (rawZReWires P tpi) (rawZImWires P tpi) siRe siIm with ⟨c9, ziSR, ziSI⟩
  rw [hr9] at e9 hm9r hm9i
  obtain ⟨e10, _, hm10⟩ := rcbIntNeg_extLen c9 (rpWRange P) ziSR h0 (fun i _ => encList_getD_le_of_mem hm9r h0 i) (e9.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr10 : rcbIntNeg c9 (rpWRange P) ziSR with ⟨c10, nziSR⟩
  rw [hr10] at e10 hm10
  have e910 := e9.trans e10
  obtain ⟨e11, _, _, hm11r, hm11i⟩ := rcbGaussMul_extLen c10 (rpWRange P) (rawZReWires P tpj) (rawZImWires P tpj) sjRe sjIm h0 hzjR hzjI hsjR hsjI (e910.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr11 : rcbGaussMul c10 (rpWRange P) (rawZReWires P tpj) (rawZImWires P tpj) sjRe sjIm with ⟨c11, zjSR, zjSI⟩
  rw [hr11] at e11 hm11r hm11i
  have e911 := e910.trans e11
  obtain ⟨e12, _, hm12⟩ := rcbIntNeg_extLen c11 (rpWRange P) zjSR h0 (fun i _ => encList_getD_le_of_mem hm11r h0 i) (e911.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr12 : rcbIntNeg c11 (rpWRange P) zjSR with ⟨c12, nzjSR⟩
  rw [hr12] at e12 hm12
  have heq : rawSepPart2a P c8 tpi tpj siRe siIm sjRe sjIm = (c12, ((ziSI, nziSR), (zjSI, nzjSR))) := by
    unfold rawSepPart2a; dsimp only; rw [hr9, hr10, hr11, hr12]
  dsimp only; rw [heq]
  exact ⟨(e911.trans e12).mono (by omega) le_rfl, hm9i, hm10, hm11i, hm12⟩

private lemma rawSepPart2b_extLen (P : RawParams) (c12 : RawCB) (tpi tpj q : ℕ) (Δi Δj : RawIntTri) (Wlen : ℕ)
    (hwf : ∀ j ≤ 4 * (rpWRange P).length + 2 * (rpWNRange P).length,
      (encNat (c12.1.1 + c12.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart2b P c12 tpi tpj q Δi Δj
    c12.ExtLen r.1 (4 * (rpWRange P).length + 2 * (rpWNRange P).length) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.1.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e13, _, hm13⟩ := rcbIntConst_extLen c12 (rpWRange P) (rawTriVert Δi q).re (fun j hj => hwf j (by omega))
  rcases hr13 : rcbIntConst c12 (rpWRange P) (rawTriVert Δi q).re with ⟨c13, w13⟩
  rw [hr13] at e13 hm13
  obtain ⟨e14, _, hm14⟩ := rcbIntConst_extLen c13 (rpWRange P) (rawTriVert Δi q).im (e13.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr14 : rcbIntConst c13 (rpWRange P) (rawTriVert Δi q).im with ⟨c14, w14⟩
  rw [hr14] at e14 hm14
  have e134 := e13.trans e14
  obtain ⟨e15, _, hm15⟩ := rcbIntConst_extLen c14 (rpWRange P) (rawTriVert Δj q).re (e134.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr15 : rcbIntConst c14 (rpWRange P) (rawTriVert Δj q).re with ⟨c15, w15⟩
  rw [hr15] at e15 hm15
  have e135 := e134.trans e15
  obtain ⟨e16, _, hm16⟩ := rcbIntConst_extLen c15 (rpWRange P) (rawTriVert Δj q).im (e135.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr16 : rcbIntConst c15 (rpWRange P) (rawTriVert Δj q).im with ⟨c16, w16⟩
  rw [hr16] at e16 hm16
  have e136 := e135.trans e16
  obtain ⟨e17, _, hm17⟩ := rcbConstVec_extLen c16 (rpWNRange P) tpi (e136.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr17 : rcbConstVec c16 (rpWNRange P) tpi with ⟨c17, w17⟩
  rw [hr17] at e17 hm17
  have e137 := e136.trans e17
  obtain ⟨e18, _, hm18⟩ := rcbConstVec_extLen c17 (rpWNRange P) tpj (e137.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr18 : rcbConstVec c17 (rpWNRange P) tpj with ⟨c18, w18⟩
  rw [hr18] at e18 hm18
  have heq : rawSepPart2b P c12 tpi tpj q Δi Δj = (c18, (((w13, w14), (w15, w16)), (w17, w18))) := by
    unfold rawSepPart2b; dsimp only; rw [hr13, hr14, hr15, hr16, hr17, hr18]
  dsimp only; rw [heq]
  exact ⟨(e137.trans e18).mono (by omega) le_rfl, hm13, hm14, hm15, hm16, hm17, hm18⟩

private lemma rawSepPart3a_extLen (P : RawParams) (c18 : RawCB) (pIdx : ℕ)
    (ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm : List ℕ) (Wlen : ℕ) (h0 : 2 ≤ Wlen)
    (hOwn : (encNat (rpOffOwner P + pIdx)).length ≤ Wlen)
    (h1 : ∀ w ∈ ziSIm, (encNat w).length ≤ Wlen) (h2 : ∀ w ∈ nziSRe, (encNat w).length ≤ Wlen)
    (h3 : ∀ w ∈ zjSIm, (encNat w).length ≤ Wlen) (h4 : ∀ w ∈ nzjSRe, (encNat w).length ≤ Wlen)
    (h5 : ∀ w ∈ viqRe, (encNat w).length ≤ Wlen) (h6 : ∀ w ∈ viqIm, (encNat w).length ≤ Wlen)
    (h7 : ∀ w ∈ vjqRe, (encNat w).length ≤ Wlen) (h8 : ∀ w ∈ vjqIm, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 28 * (rpWRange P).length, (encNat (c18.1.1 + c18.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart3a P c18 pIdx ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm
    c18.ExtLen r.1 (28 * (rpWRange P).length) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e19, _, hm19⟩ := rcbMuxVec_extLen c18 (rpWRange P) (rpOffOwner P + pIdx) zjSIm ziSIm hOwn
    (fun i _ => encList_getD_le_of_mem h3 h0 i) (fun i _ => encList_getD_le_of_mem h1 h0 i) (fun j hj => hwf j (by omega))
  rcases hr19 : rcbMuxVec c18 (rpWRange P) (rpOffOwner P + pIdx) zjSIm ziSIm with ⟨c19, w19⟩
  rw [hr19] at e19 hm19
  obtain ⟨e20, _, hm20⟩ := rcbMuxVec_extLen c19 (rpWRange P) (rpOffOwner P + pIdx) nzjSRe nziSRe hOwn
    (fun i _ => encList_getD_le_of_mem h4 h0 i) (fun i _ => encList_getD_le_of_mem h2 h0 i) (e19.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr20 : rcbMuxVec c19 (rpWRange P) (rpOffOwner P + pIdx) nzjSRe nziSRe with ⟨c20, w20⟩
  rw [hr20] at e20 hm20
  have e190 := e19.trans e20
  obtain ⟨e21, _, hm21⟩ := rcbMuxVec_extLen c20 (rpWRange P) (rpOffOwner P + pIdx) viqRe vjqRe hOwn
    (fun i _ => encList_getD_le_of_mem h5 h0 i) (fun i _ => encList_getD_le_of_mem h7 h0 i) (e190.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr21 : rcbMuxVec c20 (rpWRange P) (rpOffOwner P + pIdx) viqRe vjqRe with ⟨c21, w21⟩
  rw [hr21] at e21 hm21
  have e191 := e190.trans e21
  obtain ⟨e22, _, hm22⟩ := rcbMuxVec_extLen c21 (rpWRange P) (rpOffOwner P + pIdx) viqIm vjqIm hOwn
    (fun i _ => encList_getD_le_of_mem h6 h0 i) (fun i _ => encList_getD_le_of_mem h8 h0 i) (e191.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr22 : rcbMuxVec c21 (rpWRange P) (rpOffOwner P + pIdx) viqIm vjqIm with ⟨c22, w22⟩
  rw [hr22] at e22 hm22
  have heq : rawSepPart3a P c18 pIdx ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm = (c22, ((w19, w20), (w21, w22))) := by
    unfold rawSepPart3a; dsimp only; rw [hr19, hr20, hr21, hr22]
  dsimp only; rw [heq]
  exact ⟨(e191.trans e22).mono (by omega) le_rfl, hm19, hm20, hm21, hm22⟩

private lemma rawSepPart3b_extLen (P : RawParams) (c22 : RawCB) (pIdx : ℕ)
    (viRe viIm vjRe vjIm tiW tjW : List ℕ) (Wlen : ℕ) (h0 : 2 ≤ Wlen)
    (hOwn : (encNat (rpOffOwner P + pIdx)).length ≤ Wlen)
    (h1 : ∀ w ∈ viRe, (encNat w).length ≤ Wlen) (h2 : ∀ w ∈ viIm, (encNat w).length ≤ Wlen)
    (h3 : ∀ w ∈ vjRe, (encNat w).length ≤ Wlen) (h4 : ∀ w ∈ vjIm, (encNat w).length ≤ Wlen)
    (h5 : ∀ w ∈ tiW, (encNat w).length ≤ Wlen) (h6 : ∀ w ∈ tjW, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 14 * (rpWRange P).length + 14 * (rpWNRange P).length, (encNat (c22.1.1 + c22.1.2 + j)).length ≤ Wlen) :
    let r := rawSepPart3b P c22 pIdx viRe viIm vjRe vjIm tiW tjW
    c22.ExtLen r.1 (14 * (rpWRange P).length + 14 * (rpWNRange P).length) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2.2, (encNat w).length ≤ Wlen) := by
  obtain ⟨e23, _, hm23⟩ := rcbMuxVec_extLen c22 (rpWRange P) (rpOffOwner P + pIdx) vjRe viRe hOwn
    (fun i _ => encList_getD_le_of_mem h3 h0 i) (fun i _ => encList_getD_le_of_mem h1 h0 i) (fun j hj => hwf j (by omega))
  rcases hr23 : rcbMuxVec c22 (rpWRange P) (rpOffOwner P + pIdx) vjRe viRe with ⟨c23, w23⟩
  rw [hr23] at e23 hm23
  obtain ⟨e24, _, hm24⟩ := rcbMuxVec_extLen c23 (rpWRange P) (rpOffOwner P + pIdx) vjIm viIm hOwn
    (fun i _ => encList_getD_le_of_mem h4 h0 i) (fun i _ => encList_getD_le_of_mem h2 h0 i) (e23.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr24 : rcbMuxVec c23 (rpWRange P) (rpOffOwner P + pIdx) vjIm viIm with ⟨c24, w24⟩
  rw [hr24] at e24 hm24
  have e234 := e23.trans e24
  obtain ⟨e25, _, hm25⟩ := rcbMuxVec_extLen c24 (rpWNRange P) (rpOffOwner P + pIdx) tiW tjW hOwn
    (fun i _ => encList_getD_le_of_mem h5 h0 i) (fun i _ => encList_getD_le_of_mem h6 h0 i) (e234.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr25 : rcbMuxVec c24 (rpWNRange P) (rpOffOwner P + pIdx) tiW tjW with ⟨c25, w25⟩
  rw [hr25] at e25 hm25
  have e235 := e234.trans e25
  obtain ⟨e26, _, hm26⟩ := rcbMuxVec_extLen c25 (rpWNRange P) (rpOffOwner P + pIdx) tjW tiW hOwn
    (fun i _ => encList_getD_le_of_mem h6 h0 i) (fun i _ => encList_getD_le_of_mem h5 h0 i) (e235.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hr26 : rcbMuxVec c25 (rpWNRange P) (rpOffOwner P + pIdx) tjW tiW with ⟨c26, w26⟩
  rw [hr26] at e26 hm26
  have heq : rawSepPart3b P c22 pIdx viRe viIm vjRe vjIm tiW tjW = (c26, ((w23, w24), (w25, w26))) := by
    unfold rawSepPart3b; dsimp only; rw [hr23, hr24, hr25, hr26]
  dsimp only; rw [heq]
  exact ⟨(e235.trans e26).mono (by omega) le_rfl, hm23, hm24, hm25, hm26⟩

lemma rawBuildSepRow_extLen (P : RawParams) (polys : List RawNormPoly) (triPairs : List RawTriPair)
    (c : RawCB) (pIdx q Wlen : ℕ)
    (hW : 10 * (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length +
        10 * natBitLen pIdx + 20 ≤ Wlen)
    (hwf : ∀ k ≤ 1500 * (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length *
        (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length +
        1200 * (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length + 200,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    let r := rawBuildSepRow P polys triPairs c pIdx q
    c.ExtLen r.1 (1500 * (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length *
        (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length +
        1200 * (encProd encRawParams (encProd (encList encRawNormPoly) (encList encRawTriPair)) (P, polys, triPairs)).length + 200) (2 * Wlen + 2) ∧
    r.2.1.length = (rpDRange P).length ∧
    r.2.2.length = (rpNRange P).length ∧
    (∀ row ∈ r.2.1, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ row ∈ r.2.2, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  let E2 := encProd (encList encRawNormPoly) (encList encRawTriPair)
  set M := (encProd encRawParams E2 (P, (polys, triPairs))).length
  set M2 := M * M
  have hM2 : 1500 * M * M = 1500 * M2 := by dsimp only [M2]; ring
  rw [hM2] at hwf ⊢
  have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams E2 (P, (polys, triPairs))
  have htpL_le : (encList encRawTriPair triPairs).length ≤ M :=
    le_trans (right_le_encProd_length (encList encRawNormPoly) (encList encRawTriPair) (polys, triPairs))
      (right_le_encProd_length encRawParams E2 (P, (polys, triPairs)))
  have hRL := rp_range_lens_le P
  have hRg := rp_ranges_le P
  have hOff := rp_offs_le P
  have hDim := rp_scalars_le P
  have h0 : 2 ≤ Wlen := by omega
  have hM_pos : 1 ≤ M := by dsimp only [M, encProd]; simp only [encPair_length]; omega
  set sd := rawSepData polys triPairs pIdx
  have htp_le : natBitLen sd.1.1 ≤ M ∧ natBitLen sd.1.2 ≤ M := by
    dsimp only [sd, rawSepData]
    by_cases hk : pIdx < triPairs.length
    · rw [List.getD_eq_getElem _ _ hk]
      have hmem := List.getElem_mem hk
      have htp_enc : (encRawTriPair triPairs[pIdx]).length ≤ M :=
        le_trans (encA_le_encList encRawTriPair hmem) htpL_le
      simp only [encRawTriPair, List.length_append] at htp_enc
      have hb1 := natBitLen_le_encNat_length triPairs[pIdx].1.1
      have hb2 := natBitLen_le_encNat_length triPairs[pIdx].2.1
      omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      have h0b : natBitLen 0 = 1 := by decide
      dsimp only; omega
  have hSide : ∀ w ∈ rawSideWires P pIdx, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le (rpOffSide P + pIdx * 2) (rpW2Range P) hw
    have h2 := natBitLen_add_le_up (rpOffSide P) (pIdx * 2)
    have h3 := natBitLen_mul_le_tri pIdx 2; have h4 : natBitLen 2 = 2 := by decide
    have h6 := natBitLen_add_le_up (rpOffSide P + pIdx * 2) (rpW2Range P).length
    have h7 : natBitLen (rpW2Range P).length ≤ (rpW2Range P).length + 1 := by
      unfold natBitLen; have := Nat.log_le_self 2 (rpW2Range P).length; omega
    omega
  have hOwn : (encNat (rpOffOwner P + pIdx)).length ≤ Wlen := by
    have h1 := encNat_length_le (rpOffOwner P + pIdx)
    have h2 := natBitLen_add_le_up (rpOffOwner P) pIdx
    omega
  have hZRe_m : ∀ k, natBitLen k ≤ M → ∀ w ∈ rawZReWires P k, (encNat w).length ≤ Wlen := fun k hk w hw => by
    have h1 := rawSignExtWires_mem_le (rpOffZRe P + k * (rpBz P + 1)) (rpBz P + 1) (rpWRange P) hw
    have h2 := natBitLen_add_le_up (rpOffZRe P) (k * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri k (rpBz P + 1)
    have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
    have h6 := natBitLen_add_le_up (rpOffZRe P + k * (rpBz P + 1)) (rpBz P + 1)
    omega
  have hZIm_m : ∀ k, natBitLen k ≤ M → ∀ w ∈ rawZImWires P k, (encNat w).length ≤ Wlen := fun k hk w hw => by
    have h1 := rawSignExtWires_mem_le (rpOffZIm P + k * (rpBz P + 1)) (rpBz P + 1) (rpWRange P) hw
    have h2 := natBitLen_add_le_up (rpOffZIm P) (k * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri k (rpBz P + 1)
    have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
    have h6 := natBitLen_add_le_up (rpOffZIm P + k * (rpBz P + 1)) (rpBz P + 1)
    omega
  have hGMul : 4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
      ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1) ≤ 112 * M2 + 74 * M + 3 := by
    have h1 : (rpWRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (show (rpWRange P).length ≤ M by omega) (show (rpWRange P).length ≤ M by omega)
    have h2 : 4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) =
        112 * ((rpWRange P).length * (rpWRange P).length) + 12 * (rpWRange P).length := by ring
    omega
  have hDD_le : 1000 * (encRawParams P).length * (encRawParams P).length + 400 * (encRawParams P).length + 50 ≤ 1000 * M2 + 400 * M + 50 := by
    have h1 : (encRawParams P).length * (encRawParams P).length ≤ M2 := Nat.mul_le_mul hP_le hP_le
    have h2 : 1000 * (encRawParams P).length * (encRawParams P).length = 1000 * ((encRawParams P).length * (encRawParams P).length) := by ring
    omega
  obtain ⟨e1a, hsiR, hsiI, hsjR, hsjI⟩ := rawSepPart1a_extLen P c pIdx sd.2.1 sd.2.2 Wlen h0 hSide (fun k hk => hwf k (by omega))
  rcases hr1a : rawSepPart1a P c pIdx sd.2.1 sd.2.2 with ⟨c4, ⟨siRe, siIm⟩, ⟨sjRe, sjIm⟩⟩
  rw [hr1a] at e1a hsiR hsiI hsjR hsjI
  obtain ⟨e1b, hviR, hviI, hvjR, hvjI⟩ := rawSepPart1b_extLen P c4 pIdx sd.2.1 sd.2.2 Wlen h0 hSide (e1a.fresh_shift (fun k hk => hwf k (by omega)))
  rcases hr1b : rawSepPart1b P c4 pIdx sd.2.1 sd.2.2 with ⟨c8, ⟨viRe, viIm⟩, ⟨vjRe, vjIm⟩⟩
  rw [hr1b] at e1b hviR hviI hvjR hvjI
  have e1 := e1a.trans e1b
  obtain ⟨e2a, hziSI, hnziSR, hzjSI, hnzjSR⟩ := rawSepPart2a_extLen P c8 sd.1.1 sd.1.2 siRe siIm sjRe sjIm Wlen h0
    (hZRe_m sd.1.1 htp_le.1) (hZIm_m sd.1.1 htp_le.1) (hZRe_m sd.1.2 htp_le.2) (hZIm_m sd.1.2 htp_le.2)
    hsiR hsiI hsjR hsjI (e1.fresh_shift (fun k hk => hwf k (by omega)))
  rcases hr2a : rawSepPart2a P c8 sd.1.1 sd.1.2 siRe siIm sjRe sjIm with ⟨c12, ⟨ziSIm, nziSRe⟩, ⟨zjSIm, nzjSRe⟩⟩
  rw [hr2a] at e2a hziSI hnziSR hzjSI hnzjSR
  have e12a := e1.trans e2a
  obtain ⟨e2b, hviqR, hviqI, hvjqR, hvjqI, htiW, htjW⟩ := rawSepPart2b_extLen P c12 sd.1.1 sd.1.2 q sd.2.1 sd.2.2 Wlen
    (e12a.fresh_shift (fun k hk => hwf k (by omega)))
  rcases hr2b : rawSepPart2b P c12 sd.1.1 sd.1.2 q sd.2.1 sd.2.2 with ⟨c18, ⟨⟨viqRe, viqIm⟩, ⟨vjqRe, vjqIm⟩⟩, ⟨tiW, tjW⟩⟩
  rw [hr2b] at e2b hviqR hviqI hvjqR hvjqI htiW htjW
  have e12 := e12a.trans e2b
  obtain ⟨e3a, hgR, hgI, hp1R, hp1I⟩ := rawSepPart3a_extLen P c18 pIdx ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm Wlen h0 hOwn
    hziSI hnziSR hzjSI hnzjSR hviqR hviqI hvjqR hvjqI (e12.fresh_shift (fun k hk => hwf k (by omega)))
  rcases hr3a : rawSepPart3a P c18 pIdx ziSIm nziSRe zjSIm nzjSRe viqRe viqIm vjqRe vjqIm with ⟨c22, ⟨gReW, gImW⟩, ⟨p1ReW, p1ImW⟩⟩
  rw [hr3a] at e3a hgR hgI hp1R hp1I
  have e13a := e12.trans e3a
  obtain ⟨e3b, hp2R, hp2I, hiW, hjW⟩ := rawSepPart3b_extLen P c22 pIdx viRe viIm vjRe vjIm tiW tjW Wlen h0 hOwn
    hviR hviI hvjR hvjI htiW htjW (e13a.fresh_shift (fun k hk => hwf k (by omega)))
  rcases hr3b : rawSepPart3b P c22 pIdx viRe viIm vjRe vjIm tiW tjW with ⟨c26, ⟨p2ReW, p2ImW⟩, ⟨iW_, jW_⟩⟩
  rw [hr3b] at e3b hp2R hp2I hiW hjW
  have e13 := e13a.trans e3b
  set args : RawDiffDotArgs := (((gReW, gImW), (iW_, jW_)), (((p1ReW, p1ImW), (p2ReW, p2ImW)), 0))
  obtain ⟨eDD, hlA, hlB, hmA, hmB⟩ := rawBuildDiffDotRow_extLen P c26 args Wlen (by omega)
    hgR hgI hiW hjW hp1R hp1I hp2R hp2I (e13.fresh_shift (fun k hk => hwf k (by omega)))
  have heq : rawBuildSepRow P polys triPairs c pIdx q = rawBuildDiffDotRow P c26 args := by
    unfold rawBuildSepRow; dsimp only [sd, args]; rw [hr1a, hr1b, hr2a, hr2b, hr3a, hr3b]
  dsimp only; rw [heq]
  exact ⟨(e13.trans eDD).mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩

set_option maxHeartbeats 800000 in
lemma rawBuildSepRow_ofCB (inst : NormalizedConnInstance) (c : CircuitBuilder (PolyWit.witnessLen inst))
    (pIdx : Fin (PolyWit.PCount inst)) (q : Fin 3) :
    let r := PolyWit.buildSepRow inst c pIdx q
    rawBuildSepRow (buildRawParams (normConnToRaw inst)) (normConnToRaw inst).2
      (rawTriPairs (normConnToRaw inst).2 (List.range inst.n)) (ofCB c) pIdx.1 q.1 =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, _, _, _, _, _, hWR, hWNR, _, _, _⟩ := buildRawParams_ranges_eq inst
  obtain ⟨_, _, _, _, _, _, _, hOwnOff, _, _, _, _⟩ := buildRawParams_eq_offs inst
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  have hWNRP : rpWNRange P = List.range (PolyWit.wN inst) := hWNR
  have hOwnP : rpOffOwner P = PolyWit.offOwner inst := hOwnOff
  set tp := inst.triPairs.get pIdx
  set Δi := (inst.pieces tp.i).triangles.get tp.ti
  set Δj := (inst.pieces tp.j).triangles.get tp.tj
  have hsd := rawSepData_eq inst pIdx
  unfold rawBuildSepRow; dsimp only; rw [hsd]; dsimp only
  unfold PolyWit.buildSepRow
  try dsimp (config := { iota := false }) only
  split; rename_i c1 siRe e1 ltsiRe corsiRe sz1 h_s1
  try dsimp (config := { iota := false }) only
  split; rename_i c2 siIm e2 ltsiIm corsiIm sz2 h_s2
  try dsimp (config := { iota := false }) only
  split; rename_i c3 sjRe e3 ltsjRe corsjRe sz3 h_s3
  try dsimp (config := { iota := false }) only
  split; rename_i c4 sjIm e4 ltsjIm corsjIm sz4 h_s4
  have hm1a : rawSepPart1a P (ofCB c) pIdx.1 (intTriToRaw' Δi) (intTriToRaw' Δj) =
      (ofCB c4, ((vecToList siRe, vecToList siIm), (vecToList sjRe, vecToList sjIm))) := by
    unfold rawSepPart1a
    have h1 : rawSelect3Int P (ofCB c) pIdx.1 ((rawTriV1 (intTriToRaw' Δi)).re - (rawTriV0 (intTriToRaw' Δi)).re)
        ((rawTriV2 (intTriToRaw' Δi)).re - (rawTriV1 (intTriToRaw' Δi)).re)
        ((rawTriV0 (intTriToRaw' Δi)).re - (rawTriV2 (intTriToRaw' Δi)).re) = (ofCB c1, vecToList siRe) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s1; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c pIdx (fun s => (Δi.sideVec s).re)
    have h2 : rawSelect3Int P (ofCB c1) pIdx.1 ((rawTriV1 (intTriToRaw' Δi)).im - (rawTriV0 (intTriToRaw' Δi)).im)
        ((rawTriV2 (intTriToRaw' Δi)).im - (rawTriV1 (intTriToRaw' Δi)).im)
        ((rawTriV0 (intTriToRaw' Δi)).im - (rawTriV2 (intTriToRaw' Δi)).im) = (ofCB c2, vecToList siIm) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s2; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c1 pIdx (fun s => (Δi.sideVec s).im)
    have h3 : rawSelect3Int P (ofCB c2) pIdx.1 ((rawTriV1 (intTriToRaw' Δj)).re - (rawTriV0 (intTriToRaw' Δj)).re)
        ((rawTriV2 (intTriToRaw' Δj)).re - (rawTriV1 (intTriToRaw' Δj)).re)
        ((rawTriV0 (intTriToRaw' Δj)).re - (rawTriV2 (intTriToRaw' Δj)).re) = (ofCB c3, vecToList sjRe) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s3; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c2 pIdx (fun s => (Δj.sideVec s).re)
    have h4 : rawSelect3Int P (ofCB c3) pIdx.1 ((rawTriV1 (intTriToRaw' Δj)).im - (rawTriV0 (intTriToRaw' Δj)).im)
        ((rawTriV2 (intTriToRaw' Δj)).im - (rawTriV1 (intTriToRaw' Δj)).im)
        ((rawTriV0 (intTriToRaw' Δj)).im - (rawTriV2 (intTriToRaw' Δj)).im) = (ofCB c4, vecToList sjIm) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s4; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c3 pIdx (fun s => (Δj.sideVec s).im)
    dsimp only; rw [h1, h2, h3, h4]
  try dsimp (config := { iota := false }) only
  split; rename_i c5 viRe e5 ltviRe corviRe sz5 h_s5
  try dsimp (config := { iota := false }) only
  split; rename_i c6 viIm e6 ltviIm corviIm sz6 h_s6
  try dsimp (config := { iota := false }) only
  split; rename_i c7 vjRe e7 ltvjRe corvjRe sz7 h_s7
  try dsimp (config := { iota := false }) only
  split; rename_i c8 vjIm e8 ltvjIm corvjIm sz8 h_s8
  have hm1b : rawSepPart1b P (ofCB c4) pIdx.1 (intTriToRaw' Δi) (intTriToRaw' Δj) =
      (ofCB c8, ((vecToList viRe, vecToList viIm), (vecToList vjRe, vecToList vjIm))) := by
    unfold rawSepPart1b
    have h5 : rawSelect3Int P (ofCB c4) pIdx.1 (rawTriV0 (intTriToRaw' Δi)).re (rawTriV1 (intTriToRaw' Δi)).re (rawTriV2 (intTriToRaw' Δi)).re = (ofCB c5, vecToList viRe) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s5; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c4 pIdx (fun s => (Δi.v s).re)
    have h6 : rawSelect3Int P (ofCB c5) pIdx.1 (rawTriV0 (intTriToRaw' Δi)).im (rawTriV1 (intTriToRaw' Δi)).im (rawTriV2 (intTriToRaw' Δi)).im = (ofCB c6, vecToList viIm) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s6; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c5 pIdx (fun s => (Δi.v s).im)
    have h7 : rawSelect3Int P (ofCB c6) pIdx.1 (rawTriV0 (intTriToRaw' Δj)).re (rawTriV1 (intTriToRaw' Δj)).re (rawTriV2 (intTriToRaw' Δj)).re = (ofCB c7, vecToList vjRe) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s7; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c6 pIdx (fun s => (Δj.v s).re)
    have h8 : rawSelect3Int P (ofCB c7) pIdx.1 (rawTriV0 (intTriToRaw' Δj)).im (rawTriV1 (intTriToRaw' Δj)).im (rawTriV2 (intTriToRaw' Δj)).im = (ofCB c8, vecToList vjIm) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s8; dsimp only at h; rw [← h]
      exact rawSelect3Int_ofCB inst c7 pIdx (fun s => (Δj.v s).im)
    dsimp only; rw [h5, h6, h7, h8]
  try dsimp (config := { iota := false }) only
  split; rename_i c9 ziSRe ziSIm e9 ltziSRe ltziSIm corziSRe corziSIm sz9 h_s9
  try dsimp (config := { iota := false }) only
  split; rename_i c10 nziSRe e10 ltnziSRe cornziSRe sz10 h_s10
  try dsimp (config := { iota := false }) only
  split; rename_i c11 zjSRe zjSIm e11 ltzjSRe ltzjSIm corzjSRe corzjSIm sz11 h_s11
  try dsimp (config := { iota := false }) only
  split; rename_i c12 nzjSRe e12 ltnzjSRe cornzjSRe sz12 h_s12
  have hm2a : rawSepPart2a P (ofCB c8) tp.i.1 tp.j.1 (vecToList siRe) (vecToList siIm) (vecToList sjRe) (vecToList sjIm) =
      (ofCB c12, ((vecToList ziSIm, vecToList nziSRe), (vecToList zjSIm, vecToList nzjSRe))) := by
    unfold rawSepPart2a
    have h9 : rcbGaussMul (ofCB c8) (rpWRange P) (rawZReWires P tp.i.1) (rawZImWires P tp.i.1) (vecToList siRe) (vecToList siIm) = (ofCB c9, vecToList ziSRe, vecToList ziSIm) := by
      rw [hWRP, show rawZReWires P tp.i.1 = vecToList (PolyWit.zReWires inst tp.i) from rawZReWires_eq inst tp.i,
        show rawZImWires P tp.i.1 = vecToList (PolyWit.zImWires inst tp.i) from rawZImWires_eq inst tp.i]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s9; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c8 (WOf inst) (PolyWit.zReWires inst tp.i) (PolyWit.zImWires inst tp.i) siRe siIm
    have h10 : rcbIntNeg (ofCB c9) (rpWRange P) (vecToList ziSRe) = (ofCB c10, vecToList nziSRe) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s10; dsimp only at h; rw [← h]
      exact rcbSIntNeg_ofCB c9 (WOf inst) ziSRe
    have h11 : rcbGaussMul (ofCB c10) (rpWRange P) (rawZReWires P tp.j.1) (rawZImWires P tp.j.1) (vecToList sjRe) (vecToList sjIm) = (ofCB c11, vecToList zjSRe, vecToList zjSIm) := by
      rw [hWRP, show rawZReWires P tp.j.1 = vecToList (PolyWit.zReWires inst tp.j) from rawZReWires_eq inst tp.j,
        show rawZImWires P tp.j.1 = vecToList (PolyWit.zImWires inst tp.j) from rawZImWires_eq inst tp.j]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s11; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c10 (WOf inst) (PolyWit.zReWires inst tp.j) (PolyWit.zImWires inst tp.j) sjRe sjIm
    have h12 : rcbIntNeg (ofCB c11) (rpWRange P) (vecToList zjSRe) = (ofCB c12, vecToList nzjSRe) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s12; dsimp only at h; rw [← h]
      exact rcbSIntNeg_ofCB c11 (WOf inst) zjSRe
    dsimp only; rw [h9, h10, h11, h12]
  try dsimp (config := { iota := false }) only
  split; rename_i c13 viqRe e13 ltviqRe corviqRe sz13 h_s13
  try dsimp (config := { iota := false }) only
  split; rename_i c14 viqIm e14 ltviqIm corviqIm sz14 h_s14
  try dsimp (config := { iota := false }) only
  split; rename_i c15 vjqRe e15 ltvjqRe corvjqRe sz15 h_s15
  try dsimp (config := { iota := false }) only
  split; rename_i c16 vjqIm e16 ltvjqIm corvjqIm sz16 h_s16
  try dsimp (config := { iota := false }) only
  split; rename_i c17 tiW e17 lttiW cortiW sz17 h_s17
  try dsimp (config := { iota := false }) only
  split; rename_i c18 tjW e18 lttjW cortjW sz18 h_s18
  have hm2b : rawSepPart2b P (ofCB c12) tp.i.1 tp.j.1 q.1 (intTriToRaw' Δi) (intTriToRaw' Δj) =
      (ofCB c18, (((vecToList viqRe, vecToList viqIm), (vecToList vjqRe, vecToList vjqIm)), (vecToList tiW, vecToList tjW))) := by
    unfold rawSepPart2b
    have hviq := rawTriVert_eq Δi q; have hvjq := rawTriVert_eq Δj q
    have h13 : rcbIntConst (ofCB c12) (rpWRange P) (Δi.v q).re = (ofCB c13, vecToList viqRe) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s13; dsimp only at h; rw [← h]
      exact rcbIntConst_ofCB c12 (WOf inst) (Δi.v q).re
    have h14 : rcbIntConst (ofCB c13) (rpWRange P) (Δi.v q).im = (ofCB c14, vecToList viqIm) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s14; dsimp only at h; rw [← h]
      exact rcbIntConst_ofCB c13 (WOf inst) (Δi.v q).im
    have h15 : rcbIntConst (ofCB c14) (rpWRange P) (Δj.v q).re = (ofCB c15, vecToList vjqRe) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s15; dsimp only at h; rw [← h]
      exact rcbIntConst_ofCB c14 (WOf inst) (Δj.v q).re
    have h16 : rcbIntConst (ofCB c15) (rpWRange P) (Δj.v q).im = (ofCB c16, vecToList vjqIm) := by
      rw [hWRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s16; dsimp only at h; rw [← h]
      exact rcbIntConst_ofCB c15 (WOf inst) (Δj.v q).im
    have h17 : rcbConstVec (ofCB c16) (rpWNRange P) tp.i.1 = (ofCB c17, vecToList tiW) := by
      rw [hWNRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s17; dsimp only at h; rw [← h]
      exact rcbSConstVec_ofCB c16 (PolyWit.wN inst) tp.i.1
    have h18 : rcbConstVec (ofCB c17) (rpWNRange P) tp.j.1 = (ofCB c18, vecToList tjW) := by
      rw [hWNRP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s18; dsimp only at h; rw [← h]
      exact rcbSConstVec_ofCB c17 (PolyWit.wN inst) tp.j.1
    dsimp only; rw [hviq, hvjq, h13, h14, h15, h16, h17, h18]
  try dsimp (config := { iota := false }) only
  split; rename_i c19 gReW e19 ltgReW corgReW sz19 h_s19
  try dsimp (config := { iota := false }) only
  split; rename_i c20 gImW e20 ltgImW corgImW sz20 h_s20
  try dsimp (config := { iota := false }) only
  split; rename_i c21 p1ReW e21 ltp1ReW corp1ReW sz21 h_s21
  try dsimp (config := { iota := false }) only
  split; rename_i c22 p1ImW e22 ltp1ImW corp1ImW sz22 h_s22
  have hm3a : rawSepPart3a P (ofCB c18) pIdx.1 (vecToList ziSIm) (vecToList nziSRe) (vecToList zjSIm) (vecToList nzjSRe)
      (vecToList viqRe) (vecToList viqIm) (vecToList vjqRe) (vecToList vjqIm) =
      (ofCB c22, ((vecToList gReW, vecToList gImW), (vecToList p1ReW, vecToList p1ImW))) := by
    unfold rawSepPart3a
    have h19 : rcbMuxVec (ofCB c18) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList zjSIm) (vecToList ziSIm) = (ofCB c19, vecToList gReW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s19; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c18 (WOf inst) (PolyWit.offOwner inst + pIdx.1) zjSIm ziSIm
    have h20 : rcbMuxVec (ofCB c19) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList nzjSRe) (vecToList nziSRe) = (ofCB c20, vecToList gImW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s20; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c19 (WOf inst) (PolyWit.offOwner inst + pIdx.1) nzjSRe nziSRe
    have h21 : rcbMuxVec (ofCB c20) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList viqRe) (vecToList vjqRe) = (ofCB c21, vecToList p1ReW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s21; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c20 (WOf inst) (PolyWit.offOwner inst + pIdx.1) viqRe vjqRe
    have h22 : rcbMuxVec (ofCB c21) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList viqIm) (vecToList vjqIm) = (ofCB c22, vecToList p1ImW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s22; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c21 (WOf inst) (PolyWit.offOwner inst + pIdx.1) viqIm vjqIm
    dsimp only; rw [h19, h20, h21, h22]
  try dsimp (config := { iota := false }) only
  split; rename_i c23 p2ReW e23 ltp2ReW corp2ReW sz23 h_s23
  try dsimp (config := { iota := false }) only
  split; rename_i c24 p2ImW e24 ltp2ImW corp2ImW sz24 h_s24
  try dsimp (config := { iota := false }) only
  split; rename_i c25 iW_ e25 ltiW_ coriW_ sz25 h_s25
  try dsimp (config := { iota := false }) only
  split; rename_i c26 jW_ e26 ltjW_ corjW_ sz26 h_s26
  have hm3b : rawSepPart3b P (ofCB c22) pIdx.1 (vecToList viRe) (vecToList viIm) (vecToList vjRe) (vecToList vjIm)
      (vecToList tiW) (vecToList tjW) =
      (ofCB c26, ((vecToList p2ReW, vecToList p2ImW), (vecToList iW_, vecToList jW_))) := by
    unfold rawSepPart3b
    have h23 : rcbMuxVec (ofCB c22) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList vjRe) (vecToList viRe) = (ofCB c23, vecToList p2ReW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s23; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c22 (WOf inst) (PolyWit.offOwner inst + pIdx.1) vjRe viRe
    have h24 : rcbMuxVec (ofCB c23) (rpWRange P) (rpOffOwner P + pIdx.1) (vecToList vjIm) (vecToList viIm) = (ofCB c24, vecToList p2ImW) := by
      rw [hWRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s24; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c23 (WOf inst) (PolyWit.offOwner inst + pIdx.1) vjIm viIm
    have h25 : rcbMuxVec (ofCB c24) (rpWNRange P) (rpOffOwner P + pIdx.1) (vecToList tiW) (vecToList tjW) = (ofCB c25, vecToList iW_) := by
      rw [hWNRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s25; dsimp only at h; rw [← h]
      exact rcbSMuxVec_ofCB c24 (PolyWit.wN inst) (PolyWit.offOwner inst + pIdx.1) tiW tjW
    have h26 : rcbMuxVec (ofCB c25) (rpWNRange P) (rpOffOwner P + pIdx.1) (vecToList tjW) (vecToList tiW) = (ofCB c26, vecToList jW_) := by
      rw [hWNRP, hOwnP]; have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s26; dsimp only at h; rw [← h]
      exact rcbSMuxVec_ofCB c25 (PolyWit.wN inst) (PolyWit.offOwner inst + pIdx.1) tjW tiW
    dsimp only; rw [h23, h24, h25, h26]
  try dsimp (config := { iota := false }) only
  split; rename_i c27 aW bW e27 ltA ltB corA corB sz27 h_s27
  have hLHS : (let m1a := rawSepPart1a P (ofCB c) pIdx.1 (intTriToRaw' Δi) (intTriToRaw' Δj)
      let m1b := rawSepPart1b P m1a.1 pIdx.1 (intTriToRaw' Δi) (intTriToRaw' Δj)
      let m2a := rawSepPart2a P m1b.1 tp.i.1 tp.j.1 m1a.2.1.1 m1a.2.1.2 m1a.2.2.1 m1a.2.2.2
      let m2b := rawSepPart2b P m2a.1 tp.i.1 tp.j.1 q.1 (intTriToRaw' Δi) (intTriToRaw' Δj)
      let m3a := rawSepPart3a P m2b.1 pIdx.1 m2a.2.1.1 m2a.2.1.2 m2a.2.2.1 m2a.2.2.2
        m2b.2.1.1.1 m2b.2.1.1.2 m2b.2.1.2.1 m2b.2.1.2.2
      let m3b := rawSepPart3b P m3a.1 pIdx.1 m1b.2.1.1 m1b.2.1.2 m1b.2.2.1 m1b.2.2.2
        m2b.2.2.1 m2b.2.2.2
      rawBuildDiffDotRow P m3b.1
        (((m3a.2.1.1, m3a.2.1.2), (m3b.2.2.1, m3b.2.2.2)),
         (((m3a.2.2.1, m3a.2.2.2), (m3b.2.1.1, m3b.2.1.2)), 0))) =
      rawBuildDiffDotRow P (ofCB c26)
        (((vecToList gReW, vecToList gImW), (vecToList iW_, vecToList jW_)),
         (((vecToList p1ReW, vecToList p1ImW), (vecToList p2ReW, vecToList p2ImW)), 0)) := by
    dsimp only; rw [hm1a, hm1b, hm2a, hm2b, hm3a, hm3b]
  refine hLHS.trans ?_
  have h27 := congrArg (fun r => (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW)) h_s27; dsimp only at h27; rw [← h27]
  exact rawBuildDiffDotRow_ofCB inst c26 gReW gImW _ _ _ _ iW_ jW_ _ _ _ _ p1ReW p1ImW p2ReW p2ImW _ _ _ _ _ _ _ _ 0

/-! ## Section 2: `rawBuildConstRow` (marginLowRow / marginHighRow) -/

private def constRowStepA (t : (RawParams × Bool) × RawCB × ℕ) : RawCB × List ℕ :=
  let val : ℤ := if t.2.2 == 2 * rpN t.1.1 - 2 then (if t.1.2 then 1 else -1) else 0
  rcbIntConst t.2.1 (rpWRange t.1.1) val

private def constRowStepB (t : (RawParams × Bool) × RawCB × ℕ) : RawCB × List ℕ :=
  let val : ℤ := if t.1.2 then 0 else if t.2.2 == 0 then -1 else 0
  rcbIntConst t.2.1 (rpWRange t.1.1) val

def rawBuildConstRow (P : RawParams) (c : RawCB) (isLow : Bool) : RawCB × List (List ℕ) × List (List ℕ) :=
  let rA := rcbBuildVecArray constRowStepA (P, isLow) c (rpDRange P)
  let rB := rcbBuildVecArray constRowStepB (P, isLow) rA.1 (rpNRange P)
  (rB.1, rA.2, rB.2)

private lemma constRowArrA_polyTM :
    PolyTM (encProd (encProd encRawParams encBool) (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray constRowStepA p.1 p.2.1 p.2.2) := by
  have hstep : PolyTM (encProd (encProd encRawParams encBool) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) constRowStepA := by
    let E := encProd (encProd encRawParams encBool) (encProd encRawCB encNat)
    have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hlow : PolyTM E encBool (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hcond := PolyTM.comp₂ hk
      (PolyTM.comp₂ (PolyTM.comp (PolyTM.comp hP rpN_polyTM) PolyTM.natMul2) (PolyTM.const E encNat 2) PolyTM.natSub)
      PolyTM.natBeq
    have hval := PolyTM.ite hcond (PolyTM.ite hlow (PolyTM.const E encInt 1) (PolyTM.const E encInt (-1))) (PolyTM.const E encInt 0)
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.comp hP rpWRange_polyTM)) hval) rcbIntConst_polyTM)
  exact rcbBuildVecArray_polyTM hstep Polynomial.X Polynomial.X
    (fun ctx c k Wlen hW hwf => by
      rcases ctx with ⟨P, isLow⟩
      set M := (encProd encRawParams encBool (P, isLow)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams encBool (P, isLow)
      have hRL := rp_range_lens_le P
      simp only [Polynomial.eval_X] at hwf ⊢
      unfold constRowStepA; dsimp only
      obtain ⟨e1, hl1, hm1⟩ := rcbIntConst_extLen c (rpWRange P) _ (fun j hj => hwf j (by omega))
      exact ⟨e1.mono (by omega) le_rfl, by omega, hm1⟩)

private lemma constRowArrB_polyTM :
    PolyTM (encProd (encProd encRawParams encBool) (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray constRowStepB p.1 p.2.1 p.2.2) := by
  have hstep : PolyTM (encProd (encProd encRawParams encBool) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) constRowStepB := by
    let E := encProd (encProd encRawParams encBool) (encProd encRawCB encNat)
    have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hlow : PolyTM E encBool (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hval := PolyTM.ite hlow (PolyTM.const E encInt 0)
      (PolyTM.ite (PolyTM.comp₂ hm (PolyTM.const E encNat 0) PolyTM.natBeq) (PolyTM.const E encInt (-1)) (PolyTM.const E encInt 0))
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.comp hP rpWRange_polyTM)) hval) rcbIntConst_polyTM)
  exact rcbBuildVecArray_polyTM hstep Polynomial.X Polynomial.X
    (fun ctx c m Wlen hW hwf => by
      rcases ctx with ⟨P, isLow⟩
      set M := (encProd encRawParams encBool (P, isLow)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams encBool (P, isLow)
      have hRL := rp_range_lens_le P
      simp only [Polynomial.eval_X] at hwf ⊢
      unfold constRowStepB; dsimp only
      obtain ⟨e1, hl1, hm1⟩ := rcbIntConst_extLen c (rpWRange P) _ (fun j hj => hwf j (by omega))
      exact ⟨e1.mono (by omega) le_rfl, by omega, hm1⟩)

lemma rawBuildConstRow_polyTM :
    PolyTM (encProd (encProd encRawParams encBool) encRawCB)
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildConstRow t.1.1 t.2 t.1.2) := by
  let E := encProd (encProd encRawParams encBool) encRawCB
  let T := (RawParams × Bool) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  let fA : T → RawCB × List (List ℕ) := fun t => rcbBuildVecArray constRowStepA t.1 t.2 (rpDRange t.1.1)
  have hrA : PolyTM E (encProd encRawCB (encList (encList encNat))) fA :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair hc (PolyTM.comp hP rpDRange_polyTM))) constRowArrA_polyTM)
  let fB : T → RawCB × List (List ℕ) := fun t => rcbBuildVecArray constRowStepB t.1 (fA t).1 (rpNRange t.1.1)
  have hrB : PolyTM E (encProd encRawCB (encList (encList encNat))) fB :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of hrA) (PolyTM.comp hP rpNRange_polyTM))) constRowArrB_polyTM)
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, isLow⟩, c⟩; unfold rawBuildConstRow; dsimp only [fA, fB])
    (PolyTM.pair (PolyTM.fst_of hrB) (PolyTM.pair (PolyTM.snd_of hrA) (PolyTM.snd_of hrB)))

lemma rawBuildConstRow_extLen (P : RawParams) (c : RawCB) (isLow : Bool) (Wlen : ℕ)
    (hwf : ∀ j ≤ (rpDRange P).length * (rpWRange P).length + (rpNRange P).length * (rpWRange P).length,
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    let r := rawBuildConstRow P c isLow
    c.ExtLen r.1 ((rpDRange P).length * (rpWRange P).length + (rpNRange P).length * (rpWRange P).length) (2 * Wlen + 2) ∧
    r.2.1.length = (rpDRange P).length ∧
    r.2.2.length = (rpNRange P).length ∧
    (∀ row ∈ r.2.1, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ row ∈ r.2.2, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  obtain ⟨eA, hlA, hmA⟩ := rcbBuildVecArray_extLen (step := constRowStepA) (P, isLow) c (rpDRange P)
    (rpWRange P).length (rpWRange P).length Wlen
    (fun c' _ _ hwf' => by unfold constRowStepA; exact rcbIntConst_extLen c' (rpWRange P) _ hwf')
    (fun j hj => hwf j (by omega))
  rcases hrA : rcbBuildVecArray constRowStepA (P, isLow) c (rpDRange P) with ⟨cA, aW⟩
  rw [hrA] at eA hlA hmA
  obtain ⟨eB, hlB, hmB⟩ := rcbBuildVecArray_extLen (step := constRowStepB) (P, isLow) cA (rpNRange P)
    (rpWRange P).length (rpWRange P).length Wlen
    (fun c' _ _ hwf' => by unfold constRowStepB; exact rcbIntConst_extLen c' (rpWRange P) _ hwf')
    (eA.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hrB : rcbBuildVecArray constRowStepB (P, isLow) cA (rpNRange P) with ⟨cB, bW⟩
  rw [hrB] at eB hlB hmB
  have heq : rawBuildConstRow P c isLow = (cB, aW, bW) := by
    unfold rawBuildConstRow; dsimp only; rw [hrA, hrB]
  dsimp only; rw [heq]
  exact ⟨(eA.trans eB).mono le_rfl le_rfl, hlA, hlB, hmA, hmB⟩

lemma rawBuildConstRow_ofCB_low (inst : NormalizedConnInstance) (c : CircuitBuilder (PolyWit.witnessLen inst)) :
    let r := PolyWit.buildConstRow inst c (marginLowRow inst).a (fun _ => 0)
    rawBuildConstRow (buildRawParams (normConnToRaw inst)) (ofCB c) true =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, _, _, hDR, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hnP : rpN P = inst.n := hn
  have hNRP : rpNRange P = List.range inst.n := hNR
  have hDRP : rpDRange P = List.range (PolyWit.dDim inst) := hDR
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  unfold rawBuildConstRow PolyWit.buildConstRow
  try dsimp (config := { iota := false }) only
  split; rename_i c1 aW e1 ltA corA sz1 h_s1
  have hA : rcbBuildVecArray constRowStepA (P, true) (ofCB c) (rpDRange P) = (ofCB c1, vec2ToList aW) := by
    rw [hDRP]
    have h1 := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_s1; dsimp only at h1; rw [← h1]
    apply rcbBuildVecArray_ofCB constRowStepA (P, true) c (PolyWit.dDim inst) (WOf inst)
    intro k c' _
    dsimp only [constRowStepA, marginLowRow]; rw [hnP, hWRP]
    simp only [↓reduceIte]
    have hv : (if (k.1 == 2 * inst.n - 2) = true then (1 : ℤ) else 0) = if k.1 = 2 * inst.n - 2 then 1 else 0 := by
      by_cases h : k.1 = 2 * inst.n - 2 <;> simp [h]
    rw [hv]; exact rcbIntConst_ofCB c' (WOf inst) _
  try dsimp (config := { iota := false }) only
  split; rename_i c2 bW e2 ltB corB sz2 h_s2
  have hB : rcbBuildVecArray constRowStepB (P, true) (ofCB c1) (rpNRange P) = (ofCB c2, vec2ToList bW) := by
    rw [hNRP]
    have h2 := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_s2; dsimp only at h2; rw [← h2]
    apply rcbBuildVecArray_ofCB constRowStepB (P, true) c1 inst.n (WOf inst)
    intro m c' _
    dsimp only [constRowStepB]; rw [hWRP]
    exact rcbIntConst_ofCB c' (WOf inst) 0
  dsimp only; rw [hA, hB]

lemma rawBuildConstRow_ofCB_high (inst : NormalizedConnInstance) (c : CircuitBuilder (PolyWit.witnessLen inst)) :
    let r := PolyWit.buildConstRow inst c (marginHighRow inst).a (fun m => if m = ⟨0, inst.hn⟩ then -1 else 0)
    rawBuildConstRow (buildRawParams (normConnToRaw inst)) (ofCB c) false =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, _, _, hDR, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hnP : rpN P = inst.n := hn
  have hNRP : rpNRange P = List.range inst.n := hNR
  have hDRP : rpDRange P = List.range (PolyWit.dDim inst) := hDR
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  unfold rawBuildConstRow PolyWit.buildConstRow
  try dsimp (config := { iota := false }) only
  split; rename_i c1 aW e1 ltA corA sz1 h_s1
  have hA : rcbBuildVecArray constRowStepA (P, false) (ofCB c) (rpDRange P) = (ofCB c1, vec2ToList aW) := by
    rw [hDRP]
    have h1 := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_s1; dsimp only at h1; rw [← h1]
    apply rcbBuildVecArray_ofCB constRowStepA (P, false) c (PolyWit.dDim inst) (WOf inst)
    intro k c' _
    dsimp only [constRowStepA, marginHighRow]; rw [hnP, hWRP]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hv : (if (k.1 == 2 * inst.n - 2) = true then (-1 : ℤ) else 0) = if k.1 = 2 * inst.n - 2 then -1 else 0 := by
      by_cases h : k.1 = 2 * inst.n - 2 <;> simp [h]
    rw [hv]; exact rcbIntConst_ofCB c' (WOf inst) _
  try dsimp (config := { iota := false }) only
  split; rename_i c2 bW e2 ltB corB sz2 h_s2
  have hB : rcbBuildVecArray constRowStepB (P, false) (ofCB c1) (rpNRange P) = (ofCB c2, vec2ToList bW) := by
    rw [hNRP]
    have h2 := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_s2; dsimp only at h2; rw [← h2]
    apply rcbBuildVecArray_ofCB constRowStepB (P, false) c1 inst.n (WOf inst)
    intro m c' _
    dsimp only [constRowStepB]; rw [hWRP]
    have hv : (if (m.1 == 0) = true then (-1 : ℤ) else 0) = if m = ⟨0, inst.hn⟩ then -1 else 0 := by
      by_cases h : m.1 = 0
      · have hm : m = ⟨0, inst.hn⟩ := Fin.ext h; simp [hm]
      · have hm : m ≠ ⟨0, inst.hn⟩ := fun heq => h (congrArg Fin.val heq); simp [h, hm]
    rw [hv]; exact rcbIntConst_ofCB c' (WOf inst) _
  dsimp only; rw [hA, hB]

/-! ## Section 3: `rawBuildSpecRow` and `rawBuildAB` -/

abbrev ABCtx := (RawParams × RawBaseTables) × (List RawNormPoly × List RawTriPair)

def encABCtx : ABCtx → List Bool :=
  encProd (encProd encRawParams encRawBaseTables) (encProd (encList encRawNormPoly) (encList encRawTriPair))

def rawBuildSpecRow (ctx : ABCtx) (c : RawCB) (ℓ : ℕ) : RawCB × List (List ℕ) × List (List ℕ) :=
  let P := ctx.1.1; let bt := ctx.1.2; let polys := ctx.2.1; let triPairs := ctx.2.2
  let cEnd := 4 * (rpN P - 1)
  if ℓ < cEnd then
    rawBuildContactRow P bt c (ℓ / 4 + 1) (ℓ % 4)
  else if ℓ < cEnd + 3 * rpP P then
    let rem := ℓ - cEnd
    rawBuildSepRow P polys triPairs c (rem / 3) (rem % 3)
  else if ℓ == cEnd + 3 * rpP P then
    rawBuildConstRow P c true
  else
    rawBuildConstRow P c false

lemma rawBuildSpecRow_polyTM :
    PolyTM (encProd encABCtx (encProd encRawCB encNat))
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildSpecRow t.1 t.2.1 t.2.2) := by
  let E := encProd encABCtx (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hpt : PolyTM E (encProd (encList encRawNormPoly) (encList encRawTriPair)) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hℓ : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hcEnd := PolyTM.comp₂ (PolyTM.const E encNat 4)
    (PolyTM.comp₂ (PolyTM.comp hP rpN_polyTM) (PolyTM.const E encNat 1) PolyTM.natSub) PolyTM.natMul
  have hsepEnd := PolyTM.comp₂ hcEnd (PolyTM.comp₂ (PolyTM.const E encNat 3) (PolyTM.comp hP rpP_polyTM) PolyTM.natMul) PolyTM.natAdd
  have hrem := PolyTM.comp₂ hℓ hcEnd PolyTM.natSub
  have h1 := PolyTM.comp₂ hℓ hcEnd PolyTM.natBlt
  have h2 := PolyTM.comp₂ hℓ hsepEnd PolyTM.natBlt
  have h3 := PolyTM.comp₂ hℓ hsepEnd PolyTM.natBeq
  have hbContact := PolyTM.comp
    (PolyTM.pair (PolyTM.pair hP hbt)
      (PolyTM.pair hc (PolyTM.pair (PolyTM.comp (PolyTM.comp₂ hℓ (PolyTM.const E encNat 4) PolyTM.natDiv) PolyTM.natSucc)
        (PolyTM.comp₂ hℓ (PolyTM.const E encNat 4) PolyTM.natMod))))
    rawBuildContactRow_polyTM
  have hbSep := PolyTM.comp
    (PolyTM.pair (PolyTM.pair hP hpt)
      (PolyTM.pair hc (PolyTM.pair (PolyTM.comp₂ hrem (PolyTM.const E encNat 3) PolyTM.natDiv)
        (PolyTM.comp₂ hrem (PolyTM.const E encNat 3) PolyTM.natMod))))
    rawBuildSepRow_polyTM
  have hbLow := PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.const E encBool true)) hc) rawBuildConstRow_polyTM
  have hbHigh := PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.const E encBool false)) hc) rawBuildConstRow_polyTM
  refine PolyTM.of_eq (fun t => ?_) (PolyTM.ite h1 hbContact (PolyTM.ite h2 hbSep (PolyTM.ite h3 hbLow hbHigh)))
  rcases t with ⟨⟨⟨P, bt⟩, ⟨polys, triPairs⟩⟩, ⟨c, ℓ⟩⟩
  unfold rawBuildSpecRow
  by_cases hlt1 : ℓ < 4 * (rpN P - 1)
  · simp [hlt1]
  · by_cases hlt2 : ℓ < 4 * (rpN P - 1) + 3 * rpP P
    · simp [hlt1, hlt2]
    · by_cases heq3 : (ℓ == 4 * (rpN P - 1) + 3 * rpP P) = true
      · simp [hlt1, hlt2, heq3]
      · simp [hlt1, hlt2, heq3]

lemma rawBuildSpecRow_extLen (ctx : ABCtx) (c : RawCB) (ℓ Wlen : ℕ)
    (hW : 30 * (encABCtx ctx).length + 10 * natBitLen ℓ + 50 ≤ Wlen)
    (hwf : ∀ k ≤ 15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    let r := rawBuildSpecRow ctx c ℓ
    c.ExtLen r.1 (15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000) (2 * Wlen + 2) ∧
    r.2.1.length = (rpDRange ctx.1.1).length ∧
    r.2.2.length = (rpNRange ctx.1.1).length ∧
    (∀ row ∈ r.2.1, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ row ∈ r.2.2, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  rcases ctx with ⟨⟨P, bt⟩, ⟨polys, triPairs⟩⟩
  let E1 := encProd encRawParams encRawBaseTables
  let E2 := encProd (encList encRawNormPoly) (encList encRawTriPair)
  set M := (encABCtx ((P, bt), (polys, triPairs))).length
  set M2 := M * M
  have hM2 : 15000 * M * M = 15000 * M2 := by dsimp only [M2]; ring
  have hE1_le : (encProd encRawParams encRawBaseTables (P, bt)).length ≤ M := left_le_encProd_length E1 E2 ((P, bt), (polys, triPairs))
  have hE2_le : (E2 (polys, triPairs)).length ≤ M := right_le_encProd_length E1 E2 ((P, bt), (polys, triPairs))
  have hP_le : (encRawParams P).length ≤ M := le_trans (left_le_encProd_length encRawParams encRawBaseTables (P, bt)) hE1_le
  have hPE2_le : (encProd encRawParams E2 (P, (polys, triPairs))).length ≤ 3 * M + 2 := by
    simp only [encProd, encPair_length]; omega
  have hRL := rp_range_lens_le P
  rw [hM2] at hwf ⊢
  unfold rawBuildSpecRow; dsimp only
  split_ifs
  · have hj_le : natBitLen (ℓ / 4 + 1) ≤ natBitLen ℓ + 2 := by
      have h1 := natBitLen_add_le_up (ℓ / 4) 1; have h2 : natBitLen 1 = 1 := by decide
      have h3 := natBitLen_mono_up (Nat.div_le_self ℓ 4); omega
    have hG : 1500 * (encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length +
        600 * (encProd encRawParams encRawBaseTables (P, bt)).length + 100 ≤ 15000 * M2 + 25000 * M + 10000 := by
      have h1 : (encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length ≤ M2 := Nat.mul_le_mul hE1_le hE1_le
      have h2 : 1500 * (encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length =
          1500 * ((encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length) := by ring
      omega
    obtain ⟨e, hlA, hlB, hmA, hmB⟩ := rawBuildContactRow_extLen P bt c (ℓ / 4 + 1) (ℓ % 4) Wlen
      (by omega)
      (fun k hk => hwf k (by omega))
    exact ⟨e.mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩
  · have hp_le : natBitLen ((ℓ - 4 * (rpN P - 1)) / 3) ≤ natBitLen ℓ :=
      natBitLen_mono_up (le_trans (Nat.div_le_self _ 3) (Nat.sub_le _ _))
    have hG : 1500 * (encProd encRawParams E2 (P, (polys, triPairs))).length * (encProd encRawParams E2 (P, (polys, triPairs))).length +
        1200 * (encProd encRawParams E2 (P, (polys, triPairs))).length + 200 ≤ 15000 * M2 + 25000 * M + 10000 := by
      set K := (encProd encRawParams E2 (P, (polys, triPairs))).length
      have h1 : K * K ≤ (3 * M + 2) * (3 * M + 2) := Nat.mul_le_mul hPE2_le hPE2_le
      have h2 : (3 * M + 2) * (3 * M + 2) = 9 * M2 + 12 * M + 4 := by dsimp only [M2]; ring
      have h3 : 1500 * K * K = 1500 * (K * K) := by ring
      omega
    dsimp only [E2] at hG
    obtain ⟨e, hlA, hlB, hmA, hmB⟩ := rawBuildSepRow_extLen P polys triPairs c ((ℓ - 4 * (rpN P - 1)) / 3) ((ℓ - 4 * (rpN P - 1)) % 3) Wlen
      (show 10 * (encProd encRawParams E2 (P, (polys, triPairs))).length + 10 * natBitLen ((ℓ - 4 * (rpN P - 1)) / 3) + 20 ≤ Wlen by omega)
      (fun k hk => hwf k (by omega))
    exact ⟨e.mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩
  · have hG : (rpDRange P).length * (rpWRange P).length + (rpNRange P).length * (rpWRange P).length ≤ 15000 * M2 + 25000 * M + 10000 := by
      have h1 : (rpDRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (le_trans hRL.2.2.2.2.2.1 hP_le) (le_trans hRL.2.2.2.2.2.2.1 hP_le)
      have h2 : (rpNRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (le_trans hRL.2.2.2.2.2.2.1 hP_le)
      omega
    obtain ⟨e, hlA, hlB, hmA, hmB⟩ := rawBuildConstRow_extLen P c true Wlen (fun k hk => hwf k (by omega))
    exact ⟨e.mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩
  · have hG : (rpDRange P).length * (rpWRange P).length + (rpNRange P).length * (rpWRange P).length ≤ 15000 * M2 + 25000 * M + 10000 := by
      have h1 : (rpDRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (le_trans hRL.2.2.2.2.2.1 hP_le) (le_trans hRL.2.2.2.2.2.2.1 hP_le)
      have h2 : (rpNRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (le_trans hRL.2.2.2.2.2.2.1 hP_le)
      omega
    obtain ⟨e, hlA, hlB, hmA, hmB⟩ := rawBuildConstRow_extLen P c false Wlen (fun k hk => hwf k (by omega))
    exact ⟨e.mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩

lemma rawBuildSpecRow_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) (ℓ : Fin (PolyWit.KRows inst)) :
    let r := PolyWit.buildSpecRow inst bt c hec ℓ
    rawBuildSpecRow ((buildRawParams (normConnToRaw inst), baseTablesToRaw bt),
        ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB c) ℓ.1 =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hn, _, hP_, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  have hnP : rpN P = inst.n := hn
  have hPP : rpP P = PolyWit.PCount inst := hP_
  dsimp only
  by_cases h1 : ℓ.1 < 4 * (inst.n - 1)
  · have hLHS : rawBuildSpecRow ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB c) ℓ.1 =
        rawBuildContactRow P (baseTablesToRaw bt) (ofCB c) (ℓ.1 / 4 + 1) (ℓ.1 % 4) := by
      unfold rawBuildSpecRow; dsimp only; rw [hnP, if_pos h1]
    have hRHS : (ofCB (PolyWit.buildSpecRow inst bt c hec ℓ).cb', vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).aW, vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).bW) =
        (let r := PolyWit.buildContactRow inst bt c hec ⟨ℓ.1 / 4 + 1, by omega⟩ (ℓ.1 % 4); (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW)) := by
      unfold PolyWit.buildSpecRow; rw [dif_pos h1]
    rw [hLHS, hRHS]
    exact rawBuildContactRow_ofCB inst bt c hec ⟨ℓ.1 / 4 + 1, by omega⟩ (ℓ.1 % 4)
  · by_cases h2 : ℓ.1 < 4 * (inst.n - 1) + 3 * PolyWit.PCount inst
    · have hLHS : rawBuildSpecRow ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB c) ℓ.1 =
          rawBuildSepRow P (normConnToRaw inst).2 (rawTriPairs (normConnToRaw inst).2 (List.range inst.n)) (ofCB c)
            ((ℓ.1 - 4 * (inst.n - 1)) / 3) ((ℓ.1 - 4 * (inst.n - 1)) % 3) := by
        unfold rawBuildSpecRow; dsimp only; rw [hnP, hPP, if_neg h1, if_pos h2]
      have hRHS : (ofCB (PolyWit.buildSpecRow inst bt c hec ℓ).cb', vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).aW, vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).bW) =
          (let r := PolyWit.buildSepRow inst c ⟨(ℓ.1 - 4 * (inst.n - 1)) / 3, by omega⟩ ⟨(ℓ.1 - 4 * (inst.n - 1)) % 3, Nat.mod_lt _ (by norm_num)⟩; (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW)) := by
        unfold PolyWit.buildSpecRow; rw [dif_neg h1, dif_pos h2]
      rw [hLHS, hRHS]
      exact rawBuildSepRow_ofCB inst c ⟨(ℓ.1 - 4 * (inst.n - 1)) / 3, by omega⟩ ⟨(ℓ.1 - 4 * (inst.n - 1)) % 3, Nat.mod_lt _ (by norm_num)⟩
    · by_cases h3 : ℓ.1 = 4 * (inst.n - 1) + 3 * PolyWit.PCount inst
      · have hLHS : rawBuildSpecRow ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB c) ℓ.1 =
            rawBuildConstRow P (ofCB c) true := by
          unfold rawBuildSpecRow; dsimp only; rw [hnP, hPP, if_neg h1, if_neg h2]; simp [h3]
        have hRHS : (ofCB (PolyWit.buildSpecRow inst bt c hec ℓ).cb', vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).aW, vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).bW) =
            (let r := PolyWit.buildConstRow inst c (marginLowRow inst).a (fun _ => 0); (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW)) := by
          unfold PolyWit.buildSpecRow; rw [dif_neg h1, dif_neg h2, dif_pos h3]
        rw [hLHS, hRHS]
        exact rawBuildConstRow_ofCB_low inst c
      · have hLHS : rawBuildSpecRow ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB c) ℓ.1 =
            rawBuildConstRow P (ofCB c) false := by
          unfold rawBuildSpecRow; dsimp only; rw [hnP, hPP, if_neg h1, if_neg h2]
          have hbeq : (ℓ.1 == 4 * (inst.n - 1) + 3 * PolyWit.PCount inst) = false := beq_false_of_ne h3
          simp [hbeq]
        have hRHS : (ofCB (PolyWit.buildSpecRow inst bt c hec ℓ).cb', vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).aW, vec2ToList (PolyWit.buildSpecRow inst bt c hec ℓ).bW) =
            (let r := PolyWit.buildConstRow inst c (marginHighRow inst).a (fun m => if m = ⟨0, inst.hn⟩ then -1 else 0); (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW)) := by
          unfold PolyWit.buildSpecRow; rw [dif_neg h1, dif_neg h2, dif_neg h3]
        rw [hLHS, hRHS]
        exact rawBuildConstRow_ofCB_high inst c

/-! ## Section 4: `rawBuildAB` -/

abbrev RawAB := RawCB × List (List (List ℕ)) × List (List (List ℕ))

def encRawAB : RawAB → List Bool :=
  encProd encRawCB (encProd (encList (encList (encList encNat))) (encList (encList (encList encNat))))

def rawBuildABStep (t : ABCtx × RawAB × ℕ) : RawAB :=
  let r := rawBuildSpecRow t.1 t.2.1.1 t.2.2
  (r.1, r.2.1 :: t.2.1.2.1, r.2.2 :: t.2.1.2.2)

def rawBuildAB (ctx : ABCtx) (c : RawCB) : RawAB :=
  let r := (rpKRange ctx.1.1).foldl (fun st ℓ => rawBuildABStep (ctx, st, ℓ)) (c, [], [])
  (r.1, r.2.1.reverse, r.2.2.reverse)

private lemma rawBuildABStep_polyTM :
    PolyTM (encProd encABCtx (encProd encRawAB encNat)) encRawAB rawBuildABStep := by
  let E := encProd encABCtx (encProd encRawAB encNat)
  have hctx : PolyTM E encABCtx Prod.fst := PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hA : PolyTM E (encList (encList (encList encNat))) (fun t => t.2.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
  have hB : PolyTM E (encList (encList (encList encNat))) (fun t => t.2.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
  have hℓ : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hr := PolyTM.comp (PolyTM.pair hctx (PolyTM.pair hc hℓ)) rawBuildSpecRow_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr)
      (PolyTM.pair
        (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of hr)) hA (PolyTM.listCons (encList (encList encNat))))
        (PolyTM.comp₂ (PolyTM.snd_of (PolyTM.snd_of hr)) hB (PolyTM.listCons (encList (encList encNat))))))

private lemma encList_encList_le_of_bound (L : List (List ℕ)) (W Wlen : ℕ)
    (hL : ∀ row ∈ L, row.length ≤ W ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) :
    (encList (encList encNat) L).length ≤ L.length * (W * (Wlen + 1) + 2) + 1 := by
  induction L with
  | nil => simp [encList]
  | cons r t ih =>
    simp only [encList, List.length_cons, List.length_append]
    have hr := hL r List.mem_cons_self
    have hb := encList_length_le_of_bound encNat r Wlen hr.2
    have hm : r.length * (Wlen + 1) ≤ W * (Wlen + 1) := Nat.mul_le_mul_right _ hr.1
    have iht := ih (fun row hrow => hL row (List.mem_cons_of_mem r hrow))
    have hmul : (t.length + 1) * (W * (Wlen + 1) + 2) = t.length * (W * (Wlen + 1) + 2) + (W * (Wlen + 1) + 2) := by ring
    omega

set_option maxHeartbeats 800000 in
lemma rawBuildAB_polyTM :
    PolyTM (encProd encABCtx encRawCB) encRawAB (fun t => rawBuildAB t.1 t.2) := by
  let P_step : Polynomial ℕ := Polynomial.C 15000 * Polynomial.X ^ 2 + Polynomial.C 25000 * Polynomial.X + Polynomial.C 10000
  obtain ⟨C, hC⟩ := cb_fresh_wire_le_poly (Polynomial.X * P_step)
  let EA := encList (encList (encList encNat))
  let EAB := encProd EA EA
  let P_L : Polynomial ℕ := Polynomial.C (2 * C + 80) * Polynomial.X + Polynomial.C (2 * C + 106)
  let P_W : Polynomial ℕ := Polynomial.C (C + 40) * Polynomial.X + Polynomial.C (C + 52)
  let P_row : Polynomial ℕ := Polynomial.X * (Polynomial.X * (P_W + Polynomial.C 1) + Polynomial.C 2) + Polynomial.C 2
  let P_S : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.X * P_row) + Polynomial.C 4
  have hfold := rcbFoldl_polyTM (ea := encABCtx) (es := EAB) splitEncNat
    (step := fun t : ABCtx × (RawCB × (List (List (List ℕ)) × List (List (List ℕ)))) × ℕ => rawBuildABStep t)
    rawBuildABStep_polyTM
    (Polynomial.X * P_step) P_L P_S
    (fun ctx cb₀ s₀ l k _ => by
      rcases s₀ with ⟨s0A, s0B⟩
      set N := (encProd encABCtx (encProd (encProd encRawCB EAB) (encList encNat)) (ctx, (cb₀, (s0A, s0B)), l)).length
      have hctx_le : (encABCtx ctx).length ≤ N := left_le_encProd_length encABCtx _ (ctx, (cb₀, (s0A, s0B)), l)
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB EAB (cb₀, (s0A, s0B)))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, (s0A, s0B)), l)) (right_le_encProd_length encABCtx _ (ctx, (cb₀, (s0A, s0B)), l)))
      have hs0 : (EAB (s0A, s0B)).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB EAB (cb₀, (s0A, s0B)))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, (s0A, s0B)), l)) (right_le_encProd_length encABCtx _ (ctx, (cb₀, (s0A, s0B)), l)))
      have hs0A : (EA s0A).length ≤ N := le_trans (left_le_encProd_length EA EA (s0A, s0B)) hs0
      have hs0B : (EA s0B).length ≤ N := le_trans (right_le_encProd_length EA EA (s0A, s0B)) hs0
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, (s0A, s0B)), l)) (right_le_encProd_length encABCtx _ (ctx, (cb₀, (s0A, s0B)), l))
      have hlen_l : l.length ≤ N := le_trans (by have := encList_length_ge encNat l; omega) hl_enc
      have hP_le : (encRawParams ctx.1.1).length ≤ N :=
        le_trans (left_le_encProd_length encRawParams encRawBaseTables ctx.1)
          (le_trans (left_le_encProd_length _ _ ctx) hctx_le)
      have hRL := rp_range_lens_le ctx.1.1
      have hN_le : (rpNRange ctx.1.1).length ≤ N := le_trans hRL.1 hP_le
      have hD_le : (rpDRange ctx.1.1).length ≤ N := le_trans hRL.2.2.2.2.2.1 hP_le
      have hW_le : (rpWRange ctx.1.1).length ≤ N := le_trans hRL.2.2.2.2.2.2.1 hP_le
      set Wlen := (C + 40) * N + (C + 52)
      set Gstep := 15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000
      have hG_eq : P_step.eval (encABCtx ctx).length = Gstep := by
        simp only [P_step, Gstep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hG_mono : Gstep ≤ P_step.eval N := by rw [← hG_eq]; exact poly_eval_mono P_step hctx_le
      set Rbd := N * (N * (Wlen + 1) + 2) + 2
      have hgen : ∀ (xs : List ℕ) (c : RawCB) (accA accB : List (List (List ℕ))),
          (∀ x ∈ xs, (encNat x).length ≤ N) →
          (∀ j ≤ xs.length * Gstep, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => rawBuildABStep (ctx, s, i)) (c, accA, accB)
          c.ExtLen r.1 (xs.length * Gstep) (2 * Wlen + 2) ∧
          (EA r.2.1).length ≤ (EA accA).length + xs.length * Rbd ∧
          (EA r.2.2).length ≤ (EA accB).length + xs.length * Rbd := by
        intro xs
        induction xs with
        | nil => intro c accA accB _ _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, le_rfl, le_rfl⟩
        | cons i t ih =>
          intro c accA accB hxs hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * Gstep = Gstep + t.length * Gstep := by ring
          have hiN : natBitLen i ≤ N := le_trans (natBitLen_le_encNat_length i) (hxs i List.mem_cons_self)
          have hW_i : 30 * (encABCtx ctx).length + 10 * natBitLen i + 50 ≤ Wlen := by dsimp only [Wlen]; nlinarith
          obtain ⟨e1, hlA, hlB, hmA, hmB⟩ := rawBuildSpecRow_extLen ctx c i Wlen hW_i
            (fun j hj => hwl j (by omega))
          rcases hr1 : rawBuildSpecRow ctx c i with ⟨c1, aRow, bRow⟩
          rw [hr1] at e1 hlA hlB hmA hmB
          dsimp only at e1 hlA hlB hmA hmB
          have hStepEq : rawBuildABStep (ctx, (c, accA, accB), i) = (c1, aRow :: accA, bRow :: accB) := by
            unfold rawBuildABStep; dsimp only; rw [hr1]
          rw [hStepEq]
          obtain ⟨e2, hA2, hB2⟩ := ih c1 (aRow :: accA) (bRow :: accB)
            (fun x hx => hxs x (List.mem_cons_of_mem i hx))
            (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have haRow : (encList (encList encNat) aRow).length ≤ N * (N * (Wlen + 1) + 2) + 1 := by
            have h1 := encList_encList_le_of_bound aRow N Wlen (fun row hrow => ⟨by have := (hmA row hrow).1; omega, (hmA row hrow).2⟩)
            have h2 : aRow.length * (N * (Wlen + 1) + 2) ≤ N * (N * (Wlen + 1) + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hbRow : (encList (encList encNat) bRow).length ≤ N * (N * (Wlen + 1) + 2) + 1 := by
            have h1 := encList_encList_le_of_bound bRow N Wlen (fun row hrow => ⟨by have := (hmB row hrow).1; omega, (hmB row hrow).2⟩)
            have h2 : bRow.length * (N * (Wlen + 1) + 2) ≤ N * (N * (Wlen + 1) + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hconsA : (EA (aRow :: accA)).length ≤ (EA accA).length + Rbd := by
            simp only [EA, encList, List.length_cons, List.length_append, Rbd]; omega
          have hconsB : (EA (bRow :: accB)).length ≤ (EA accB).length + Rbd := by
            simp only [EA, encList, List.length_cons, List.length_append, Rbd]; omega
          have hmulR : (t.length + 1) * Rbd = t.length * Rbd + Rbd := by ring
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega, by omega⟩
      have htake_mem : ∀ x ∈ l.take k, (encNat x).length ≤ N := fun x hx =>
        le_trans (encA_le_encList encNat (List.mem_of_mem_take hx)) hl_enc
      have hfresh : ∀ j ≤ (l.take k).length * Gstep, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := fun j hj => by
        have hj' : j ≤ (Polynomial.X * P_step).eval N := by
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          simp only [List.length_take] at hj
          exact le_trans hj (Nat.mul_le_mul (by omega) hG_mono)
        have := hC cb₀ N j hcb0 hj'
        dsimp only [Wlen]; nlinarith
      obtain ⟨e, hA, hB⟩ := hgen (l.take k) cb₀ s0A s0B htake_mem hfresh
      simp only [List.length_take] at e hA hB
      have hgate : min k l.length * Gstep ≤ (Polynomial.X * P_step).eval N := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        exact Nat.mul_le_mul (by omega) hG_mono
      have hlenL : 2 * Wlen + 2 ≤ P_L.eval N := by
        simp only [P_L, Wlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; nlinarith
      have hS_bd : (EAB ((l.take k).foldl (fun s i => rawBuildABStep (ctx, s, i)) (cb₀, s0A, s0B)).2).length ≤ P_S.eval N := by
        have hpair : (EAB ((l.take k).foldl (fun s i => rawBuildABStep (ctx, s, i)) (cb₀, s0A, s0B)).2).length ≤
            2 * (EA ((l.take k).foldl (fun s i => rawBuildABStep (ctx, s, i)) (cb₀, s0A, s0B)).2.1).length +
            (EA ((l.take k).foldl (fun s i => rawBuildABStep (ctx, s, i)) (cb₀, s0A, s0B)).2.2).length + 2 := by
          simp only [EAB, encProd, encPair_length]; omega
        have hminR : min k l.length * Rbd ≤ N * Rbd := Nat.mul_le_mul_right Rbd (by omega)
        have hPS_eq : P_S.eval N = 4 * (N + N * Rbd) + 4 := by
          simp only [P_S, P_row, P_W, Rbd, Wlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact ⟨e.mono hgate hlenL, hS_bd⟩)
  let E0 := encProd encABCtx encRawCB
  have hP0 : PolyTM E0 encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hK0 : PolyTM E0 (encList encNat) (fun p => rpKRange p.1.1.1) :=
    PolyTM.comp (g := rpKRange) hP0 rpKRange_polyTM
  have hprep : PolyTM E0 (encProd encABCtx (encProd (encProd encRawCB EAB) (encList encNat)))
      (fun p => (p.1, ((p.2, ([], [])), rpKRange p.1.1.1))) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.pair (PolyTM.pair PolyTM.snd (PolyTM.const E0 EAB ([], []))) hK0)
  have hrun := PolyTM.comp hprep hfold
  have hrevA := PolyTM.comp (PolyTM.fst_of (PolyTM.snd_of hrun)) (PolyTM.listReverse (splitEncList (splitEncList splitEncNat)))
  have hrevB := PolyTM.comp (PolyTM.snd_of (PolyTM.snd_of hrun)) (PolyTM.listReverse (splitEncList (splitEncList splitEncNat)))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hrun) (PolyTM.pair hrevA hrevB))

lemma rawBuildAB_extLen (ctx : ABCtx) (c : RawCB) (Wlen : ℕ)
    (hW : 30 * (encABCtx ctx).length + 10 * (encRawParams ctx.1.1).length + 60 ≤ Wlen)
    (hwf : ∀ j ≤ (rpKRange ctx.1.1).length * (15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000),
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    let r := rawBuildAB ctx c
    c.ExtLen r.1 ((rpKRange ctx.1.1).length * (15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000)) (2 * Wlen + 2) ∧
    r.2.1.length = (rpKRange ctx.1.1).length ∧
    r.2.2.length = (rpKRange ctx.1.1).length ∧
    (∀ mat ∈ r.2.1, mat.length = (rpDRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ mat ∈ r.2.2, mat.length = (rpNRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  set Gstep := 15000 * (encABCtx ctx).length * (encABCtx ctx).length + 25000 * (encABCtx ctx).length + 10000
  have hRg := rp_ranges_le ctx.1.1
  have hgen : ∀ (xs : List ℕ) (cb : RawCB) (accA accB : List (List (List ℕ))),
      (∀ x ∈ xs, natBitLen x ≤ (encRawParams ctx.1.1).length) →
      (∀ mat ∈ accA, mat.length = (rpDRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) →
      (∀ mat ∈ accB, mat.length = (rpNRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) →
      (∀ j ≤ xs.length * Gstep, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) →
      let r := xs.foldl (fun st ℓ => rawBuildABStep (ctx, st, ℓ)) (cb, accA, accB)
      cb.ExtLen r.1 (xs.length * Gstep) (2 * Wlen + 2) ∧
      r.2.1.length = accA.length + xs.length ∧
      r.2.2.length = accB.length + xs.length ∧
      (∀ mat ∈ r.2.1, mat.length = (rpDRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
      (∀ mat ∈ r.2.2, mat.length = (rpNRange ctx.1.1).length ∧ ∀ row ∈ mat, row.length = (rpWRange ctx.1.1).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
    intro xs
    induction xs with
    | nil =>
      intro cb accA accB _ hA hB _
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]
      exact ⟨RawCB.ExtLen.refl cb _, trivial, trivial, hA, hB⟩
    | cons ℓ t ih =>
      intro cb accA accB hxs hA hB hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * Gstep = Gstep + t.length * Gstep := by ring
      have hℓ_le := hxs ℓ List.mem_cons_self
      obtain ⟨e1, hlA, hlB, hmA, hmB⟩ := rawBuildSpecRow_extLen ctx cb ℓ Wlen (by omega) (fun j hj => hwl j (by omega))
      rcases hr1 : rawBuildSpecRow ctx cb ℓ with ⟨c1, aRow, bRow⟩
      rw [hr1] at e1 hlA hlB hmA hmB
      have hStepEq : rawBuildABStep (ctx, (cb, accA, accB), ℓ) = (c1, aRow :: accA, bRow :: accB) := by
        unfold rawBuildABStep; dsimp only; rw [hr1]
      rw [hStepEq]
      obtain ⟨e2, hL1, hL2, hA2, hB2⟩ := ih c1 (aRow :: accA) (bRow :: accB)
        (fun x hx => hxs x (List.mem_cons_of_mem ℓ hx))
        (fun mat hmat => by rcases List.mem_cons.mp hmat with rfl | h'; exact ⟨hlA, hmA⟩; exact hA mat h')
        (fun mat hmat => by rcases List.mem_cons.mp hmat with rfl | h'; exact ⟨hlB, hmB⟩; exact hB mat h')
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      simp only [List.length_cons] at hL1 hL2
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega, by omega, hA2, hB2⟩
  have hKmem : ∀ x ∈ rpKRange ctx.1.1, natBitLen x ≤ (encRawParams ctx.1.1).length := fun x hx =>
    le_trans (natBitLen_le_encNat_length x) (le_trans (encA_le_encList encNat hx) hRg.2.2.2.2.1)
  obtain ⟨e, hL1, hL2, hA, hB⟩ := hgen (rpKRange ctx.1.1) c [] [] hKmem (fun _ h => by cases h) (fun _ h => by cases h) hwf
  unfold rawBuildAB; dsimp only at e hL1 hL2 hA hB ⊢
  exact ⟨e, by simp [hL1], by simp [hL2], fun mat hmat => hA mat (by simpa using hmat), fun mat hmat => hB mat (by simpa using hmat)⟩

private lemma buildAB_go_succ_fst (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (cb : CircuitBuilder (PolyWit.witnessLen inst)) (hcb : bt.cb.Extends cb)
    (k : ℕ) (hk : k + 1 ≤ PolyWit.KRows inst) :
    let prev := PolyWit.buildAB.go inst bt cb hcb k (by omega)
    let sr := PolyWit.buildSpecRow inst bt prev.1.1 (hcb.trans prev.2.1) ⟨k, Nat.lt_of_succ_le hk⟩
    (PolyWit.buildAB.go inst bt cb hcb (k + 1) hk).1 =
      (sr.cb',
       (fun ℓ : Fin (k + 1) => if h : ℓ.1 < k then prev.1.2.1 ⟨ℓ.1, h⟩ else sr.aW),
       (fun ℓ : Fin (k + 1) => if h : ℓ.1 < k then prev.1.2.2 ⟨ℓ.1, h⟩ else sr.bW)) := by
  dsimp only
  conv_lhs => unfold PolyWit.buildAB.go
  rcases PolyWit.buildAB.go inst bt cb hcb k (by omega) with ⟨⟨cb1, a1, b1⟩, ext1, ltA1, ltB1, corA1, corB1, sz1⟩
  dsimp only

lemma rawBuildAB_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (cb : CircuitBuilder (PolyWit.witnessLen inst)) (hcb : bt.cb.Extends cb) :
    let r := PolyWit.buildAB inst bt cb hcb
    rawBuildAB ((buildRawParams (normConnToRaw inst), baseTablesToRaw bt),
        ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n))) (ofCB cb) =
      (ofCB r.cb', vec3ToList r.aW, vec3ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  set ctx : ABCtx := ((P, baseTablesToRaw bt), ((normConnToRaw inst).2, rawTriPairs (normConnToRaw inst).2 (List.range inst.n)))
  obtain ⟨_, _, _, _, _, hKR, _, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hKRP : rpKRange P = List.range (PolyWit.KRows inst) := hKR
  have hgen : ∀ (k : ℕ) (hk : k ≤ PolyWit.KRows inst),
      let res := (List.range k).foldl (fun st ℓ => rawBuildABStep (ctx, st, ℓ)) (ofCB cb, [], [])
      let g := PolyWit.buildAB.go inst bt cb hcb k hk
      res.1 = ofCB g.1.1 ∧
      res.2.1.reverse = vec3ToList g.1.2.1 ∧
      res.2.2.reverse = vec3ToList g.1.2.2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set res := (List.range k).foldl (fun st ℓ => rawBuildABStep (ctx, st, ℓ)) (ofCB cb, [], [])
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      change res.1 = _ at h1; change res.2.1.reverse = _ at h2; change res.2.2.reverse = _ at h3
      set prev := PolyWit.buildAB.go inst bt cb hcb k (by omega)
      set sr := PolyWit.buildSpecRow inst bt prev.1.1 (hcb.trans prev.2.1) ⟨k, Nat.lt_of_succ_le hk⟩
      have hstep : rawBuildSpecRow ctx (ofCB prev.1.1) k = (ofCB sr.cb', vec2ToList sr.aW, vec2ToList sr.bW) :=
        rawBuildSpecRow_ofCB inst bt prev.1.1 (hcb.trans prev.2.1) ⟨k, Nat.lt_of_succ_le hk⟩
      have hgo := buildAB_go_succ_fst inst bt cb hcb k hk
      dsimp only [rawBuildABStep]
      rw [h1, hstep, hgo]
      refine ⟨rfl, ?_, ?_⟩
      · rw [List.reverse_cons, h2]
        unfold vec3ToList
        rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · apply List.map_congr_left; intro i _; simp only [Function.comp_apply, Fin.val_castSucc, i.2, ↓reduceDIte]; rfl
        · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl
      · rw [List.reverse_cons, h3]
        unfold vec3ToList
        rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · apply List.map_congr_left; intro i _; simp only [Function.comp_apply, Fin.val_castSucc, i.2, ↓reduceDIte]; rfl
        · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl
  unfold rawBuildAB
  rw [show rpKRange ctx.1.1 = List.range (PolyWit.KRows inst) from hKRP]
  obtain ⟨h1, h2, h3⟩ := hgen (PolyWit.KRows inst) le_rfl
  rcases hfin : PolyWit.buildAB.go inst bt cb hcb (PolyWit.KRows inst) le_rfl with
    ⟨⟨cbF, aF, bF⟩, extF, ltAF, ltBF, corAF, corBF, szF⟩
  rw [hfin] at h1 h2 h3
  dsimp only [PolyWit.buildAB] at h1 h2 h3 ⊢
  rw [hfin]
  exact Prod.ext h1 (Prod.ext h2 h3)

end ConnLean

