import ConnLean.TM2UpperStages03

/-!
# Stage 4A: `buildDiffDotRow`, `buildContactRow`, `sSelect3Int`

Raw `PolyTM` implementations, `ExtLen` bounds, and exact `ofCB` agreement lemmas for
`PolyWit.buildDiffDotRow`, `PolyWit.buildContactRow`, and `PolyWit.sSelect3Int`.
-/

namespace ConnLean

lemma rcbSMuxVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W c : ℕ) {hc} {sc} {hsc}
    (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sMuxVec W c hc (sc := sc) hsc a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbMuxVec (ofCB cb) (List.range W) c (vecToList a) (vecToList b) =
      (ofCB r.cb', vecToList r.wires) :=
  rcbMuxVec_ofCB cb W c hc hsc a b ha hb hsa hsb

lemma rcbSGaussMul_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (aRe aIm bRe bIm : Fin W → ℕ) {haRe haIm hbRe hbIm} {sa sb} {hsaRe hsaIm hsbRe hsbIm} :
    let r := PolyWit.sGaussMul cb W aRe aIm bRe bIm haRe haIm hbRe hbIm (sa := sa) (sb := sb) hsaRe hsaIm hsbRe hsbIm
    rcbGaussMul (ofCB cb) (List.range W) (vecToList aRe) (vecToList aIm) (vecToList bRe) (vecToList bIm) =
      (ofCB r.cb', vecToList r.reW, vecToList r.imW) :=
  rcbGaussMul_ofCB cb W aRe aIm bRe bIm haRe haIm hbRe hbIm hsaRe hsaIm hsbRe hsbIm

lemma rcbSIntSub_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sIntSub W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbIntSub (ofCB cb) (List.range W) (vecToList a) (vecToList b) =
      (ofCB r.cb', vecToList r.wires) :=
  rcbIntSub_ofCB cb W a b ha hb hsa hsb

/-! ## Section 1: `rawBuildDiffDotRow` -/

abbrev RawDiffDotArgs :=
  ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
  (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℤ)

def encRawDiffDotArgs : RawDiffDotArgs → List Bool :=
  encProd
    (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat)))
    (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) encInt)

abbrev ddGRe (a : RawDiffDotArgs) : List ℕ := a.1.1.1
abbrev ddGIm (a : RawDiffDotArgs) : List ℕ := a.1.1.2
abbrev ddIW (a : RawDiffDotArgs) : List ℕ := a.1.2.1
abbrev ddJW (a : RawDiffDotArgs) : List ℕ := a.1.2.2
abbrev ddP1Re (a : RawDiffDotArgs) : List ℕ := a.2.1.1.1
abbrev ddP1Im (a : RawDiffDotArgs) : List ℕ := a.2.1.1.2
abbrev ddP2Re (a : RawDiffDotArgs) : List ℕ := a.2.1.2.1
abbrev ddP2Im (a : RawDiffDotArgs) : List ℕ := a.2.1.2.2
abbrev ddCZeta (a : RawDiffDotArgs) : ℤ := a.2.2

private lemma dd_fields_le (a : RawDiffDotArgs) :
    let M := (encRawDiffDotArgs a).length
    (encList encNat (ddGRe a)).length ≤ M ∧
    (encList encNat (ddGIm a)).length ≤ M ∧
    (encList encNat (ddIW a)).length ≤ M ∧
    (encList encNat (ddJW a)).length ≤ M ∧
    (encList encNat (ddP1Re a)).length ≤ M ∧
    (encList encNat (ddP1Im a)).length ≤ M ∧
    (encList encNat (ddP2Re a)).length ≤ M ∧
    (encList encNat (ddP2Im a)).length ≤ M ∧
    (encInt (ddCZeta a)).length ≤ M := by
  let EL := encList encNat
  let EL2 := encProd EL EL
  let EL4 := encProd EL2 EL2
  let E2 := encProd EL4 encInt
  have h1 := left_le_encProd_length EL4 E2 a
  have h2 := right_le_encProd_length EL4 E2 a
  have h11 := le_trans (left_le_encProd_length EL2 EL2 a.1) h1
  have h12 := le_trans (right_le_encProd_length EL2 EL2 a.1) h1
  have h21 := le_trans (left_le_encProd_length EL4 encInt a.2) h2
  have h22 := le_trans (right_le_encProd_length EL4 encInt a.2) h2
  have h211 := le_trans (left_le_encProd_length EL2 EL2 a.2.1) h21
  have h212 := le_trans (right_le_encProd_length EL2 EL2 a.2.1) h21
  exact ⟨le_trans (left_le_encProd_length EL EL a.1.1) h11,
         le_trans (right_le_encProd_length EL EL a.1.1) h11,
         le_trans (left_le_encProd_length EL EL a.1.2) h12,
         le_trans (right_le_encProd_length EL EL a.1.2) h12,
         le_trans (left_le_encProd_length EL EL a.2.1.1) h211,
         le_trans (right_le_encProd_length EL EL a.2.1.1) h211,
         le_trans (left_le_encProd_length EL EL a.2.1.2) h212,
         le_trans (right_le_encProd_length EL EL a.2.1.2) h212,
         h22⟩

private def ddStepA (t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1; let a := t.1.2.1; let zeroW := t.1.2.2; let c' := t.2.1; let k := t.2.2
  if k == 2 * rpN P - 2 then
    rcbIntConst c' (rpWRange P) (ddCZeta a)
  else
    let mIdx := k / 2 + 1
    let valW := if k % 2 == 0 then ddGRe a else ddGIm a
    let r1 := rcbConstVec c' (rpWNRange P) mIdx
    let r2 := rcbEqVec r1.1 (rpWNRange P) (ddIW a) r1.2
    let r3 := rcbEqVec r2.1 (rpWNRange P) (ddJW a) r1.2
    let r4 := rcbMuxVec r3.1 (rpWRange P) r2.2 valW zeroW
    let r5 := rcbMuxVec r4.1 (rpWRange P) r3.2 valW zeroW
    rcbIntSub r5.1 (rpWRange P) r4.2 r5.2

def rawBuildDiffDotRowA (P : RawParams) (a : RawDiffDotArgs) (c0 : RawCB) (zeroW : List ℕ) :
    RawCB × List (List ℕ) :=
  rcbBuildVecArray ddStepA (P, a, zeroW) c0 (rpDRange P)

def rawBuildDiffDotRowV1 (P : RawParams) (a : RawDiffDotArgs) (cA : RawCB) :
    RawCB × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ :=
  let wR := rpWRange P; let wnR := rpWNRange P; let nR := rpNRange P
  let r1 := rcbSelectVec cA wR wnR nR (ddIW a) (rawZReTable P)
  let r2 := rcbSelectVec r1.1 wR wnR nR (ddIW a) (rawZImTable P)
  let r3 := rcbSelectVec r2.1 wR wnR nR (ddJW a) (rawZReTable P)
  let r4 := rcbSelectVec r3.1 wR wnR nR (ddJW a) (rawZImTable P)
  let r5 := rcbIntNeg r4.1 wR (ddGIm a)
  (r5.1, ((r1.2, r2.2), (r3.2, r4.2)), r5.2)

private def rcbGaussMul2 (c : RawCB) (wR aRe aIm bRe bIm cRe cIm : List ℕ) : RawCB × List ℕ × List ℕ :=
  let r1 := rcbGaussMul c wR aRe aIm bRe bIm
  rcbGaussMul r1.1 wR r1.2.1 r1.2.2 cRe cIm

def rawBuildDiffDotRowV2 (P : RawParams) (a : RawDiffDotArgs) (c5 : RawCB)
    (ziRe ziIm zjRe zjIm gcIm : List ℕ) : RawCB × List ℕ × List ℕ :=
  let wR := rpWRange P
  let r7 := rcbGaussMul2 c5 wR (ddGRe a) gcIm ziRe ziIm (ddP1Re a) (ddP1Im a)
  let r9 := rcbGaussMul2 r7.1 wR (ddGRe a) gcIm zjRe zjIm (ddP2Re a) (ddP2Im a)
  (r9.1, r7.2.1, r9.2.1)

private def ddStepB (t : (RawParams × RawDiffDotArgs × List ℕ × List ℕ × List ℕ) × RawCB × ℕ) :
    RawCB × List ℕ :=
  let P := t.1.1; let a := t.1.2.1; let zeroW := t.1.2.2.1
  let v1Re := t.1.2.2.2.1; let v2Re := t.1.2.2.2.2; let c' := t.2.1; let m := t.2.2
  let r1 := rcbConstVec c' (rpWNRange P) m
  let r2 := rcbEqVec r1.1 (rpWNRange P) (ddJW a) r1.2
  let r3 := rcbEqVec r2.1 (rpWNRange P) (ddIW a) r1.2
  let r4 := rcbMuxVec r3.1 (rpWRange P) r2.2 v2Re zeroW
  let r5 := rcbMuxVec r4.1 (rpWRange P) r3.2 v1Re zeroW
  rcbIntSub r5.1 (rpWRange P) r4.2 r5.2

def rawBuildDiffDotRowB (P : RawParams) (a : RawDiffDotArgs) (c9 : RawCB)
    (zeroW v1Re v2Re : List ℕ) : RawCB × List (List ℕ) :=
  rcbBuildVecArray ddStepB (P, a, zeroW, v1Re, v2Re) c9 (rpNRange P)

def rawBuildDiffDotRow (P : RawParams) (c : RawCB) (a : RawDiffDotArgs) :
    RawCB × List (List ℕ) × List (List ℕ) :=
  let r0 := rcbIntConst c (rpWRange P) 0
  let rA := rawBuildDiffDotRowA P a r0.1 r0.2
  let rV1 := rawBuildDiffDotRowV1 P a rA.1
  let rV2 := rawBuildDiffDotRowV2 P a rV1.1 rV1.2.1.1.1 rV1.2.1.1.2 rV1.2.1.2.1 rV1.2.1.2.2 rV1.2.2
  let rB := rawBuildDiffDotRowB P a rV2.1 r0.2 rV2.2.1 rV2.2.2
  (rB.1, rA.2, rB.2)

private lemma ddStepA_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encRawDiffDotArgs (encList encNat))) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) ddStepA := by
  let E := encProd (encProd encRawParams (encProd encRawDiffDotArgs (encList encNat))) (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have ha : PolyTM E encRawDiffDotArgs (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hZ : PolyTM E (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hcond := PolyTM.comp₂ hk
    (PolyTM.comp₂ (PolyTM.comp (PolyTM.comp hP rpN_polyTM) PolyTM.natMul2) (PolyTM.const E encNat 2) PolyTM.natSub)
    PolyTM.natBeq
  have hThen := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.snd_of (PolyTM.snd_of ha))) rcbIntConst_polyTM
  have hmIdx := PolyTM.comp (PolyTM.comp hk PolyTM.natDiv2) PolyTM.natSucc
  have hvalW := PolyTM.ite (PolyTM.comp₂ (PolyTM.comp hk PolyTM.natMod2) (PolyTM.const E encNat 0) PolyTM.natBeq)
    (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of ha)))
    (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of ha)))
  have hiW : PolyTM E (encList encNat) (fun t => ddIW t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of ha))
  have hjW : PolyTM E (encList encNat) (fun t => ddJW t.1.2.1) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of ha))
  let f1 := fun t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ => rcbConstVec t.2.1 (rpWNRange t.1.1) (t.2.2 / 2 + 1)
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwnR) hmIdx) rcbConstVec_polyTM)
  let f2 := fun t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ => rcbEqVec (f1 t).1 (rpWNRange t.1.1) (ddIW t.1.2.1) (f1 t).2
  have hr2 : PolyTM E (encProd encRawCB encNat) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hwnR) (PolyTM.pair hiW (PolyTM.snd_of hr1))) rcbEqVec_polyTM)
  let f3 := fun t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ => rcbEqVec (f2 t).1 (rpWNRange t.1.1) (ddJW t.1.2.1) (f1 t).2
  have hr3 : PolyTM E (encProd encRawCB encNat) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) hwnR) (PolyTM.pair hjW (PolyTM.snd_of hr1))) rcbEqVec_polyTM)
  let f4 := fun t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ =>
    rcbMuxVec (f3 t).1 (rpWRange t.1.1) (f2 t).2 (if (t.2.2 % 2 == 0) = true then ddGRe t.1.2.1 else ddGIm t.1.2.1) t.1.2.2
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) hwR) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.pair hvalW hZ))) rcbMuxVec_polyTM)
  let f5 := fun t : (RawParams × RawDiffDotArgs × List ℕ) × RawCB × ℕ =>
    rcbMuxVec (f4 t).1 (rpWRange t.1.1) (f3 t).2 (if (t.2.2 % 2 == 0) = true then ddGRe t.1.2.1 else ddGIm t.1.2.1) t.1.2.2
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) hwR) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.pair hvalW hZ))) rcbMuxVec_polyTM)
  have hElse := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr5) hwR) (PolyTM.pair (PolyTM.snd_of hr4) (PolyTM.snd_of hr5))) rcbIntSub_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite hcond hThen hElse)

private lemma ddStepA_extLen (P : RawParams) (a : RawDiffDotArgs) (zeroW : List ℕ) (c : RawCB) (k Wlen : ℕ)
    (h0 : 2 ≤ Wlen)
    (hGRe : ∀ w ∈ ddGRe a, (encNat w).length ≤ Wlen) (hGIm : ∀ w ∈ ddGIm a, (encNat w).length ≤ Wlen)
    (hIW : ∀ w ∈ ddIW a, (encNat w).length ≤ Wlen) (hJW : ∀ w ∈ ddJW a, (encNat w).length ≤ Wlen)
    (hZ : ∀ w ∈ zeroW, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    c.ExtLen (ddStepA ((P, a, zeroW), c, k)).1 (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) (2 * Wlen + 2) ∧
    (ddStepA ((P, a, zeroW), c, k)).2.length = (rpWRange P).length ∧
    ∀ w ∈ (ddStepA ((P, a, zeroW), c, k)).2, (encNat w).length ≤ Wlen := by
  unfold ddStepA
  by_cases hk : (k == 2 * rpN P - 2) = true
  · simp only [hk, ↓reduceIte]
    obtain ⟨e1, hl1, hm1⟩ := rcbIntConst_extLen c (rpWRange P) (ddCZeta a) (fun j hj => hwf j (by omega))
    exact ⟨e1.mono (by omega) le_rfl, hl1, hm1⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    have hVal : ∀ w ∈ (if (k % 2 == 0) = true then ddGRe a else ddGIm a), (encNat w).length ≤ Wlen := by
      split_ifs <;> assumption
    let valW := if (k % 2 == 0) = true then ddGRe a else ddGIm a
    let r1 := rcbConstVec c (rpWNRange P) (k / 2 + 1)
    let r2 := rcbEqVec r1.1 (rpWNRange P) (ddIW a) r1.2
    let r3 := rcbEqVec r2.1 (rpWNRange P) (ddJW a) r1.2
    let r4 := rcbMuxVec r3.1 (rpWRange P) r2.2 valW zeroW
    let r5 := rcbMuxVec r4.1 (rpWRange P) r3.2 valW zeroW
    obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWNRange P) (k / 2 + 1) (fun j hj => hwf j (by omega))
    obtain ⟨e2, w2⟩ := rcbEqVec_extLen r1.1 (rpWNRange P) (ddIW a) r1.2
      (fun i _ => encList_getD_le_of_mem hIW h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
      (e1.fresh_shift (fun j hj => hwf j (by omega)))
    have e12 := e1.trans e2
    obtain ⟨e3, w3⟩ := rcbEqVec_extLen r2.1 (rpWNRange P) (ddJW a) r1.2
      (fun i _ => encList_getD_le_of_mem hJW h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
      (e12.fresh_shift (fun j hj => hwf j (by omega)))
    have e13 := e12.trans e3
    obtain ⟨e4, _, hm4⟩ := rcbMuxVec_extLen r3.1 (rpWRange P) r2.2 valW zeroW w2
      (fun i _ => encList_getD_le_of_mem hVal h0 i) (fun i _ => encList_getD_le_of_mem hZ h0 i)
      (e13.fresh_shift (fun j hj => hwf j (by omega)))
    have e14 := e13.trans e4
    obtain ⟨e5, _, hm5⟩ := rcbMuxVec_extLen r4.1 (rpWRange P) r3.2 valW zeroW w3
      (fun i _ => encList_getD_le_of_mem hVal h0 i) (fun i _ => encList_getD_le_of_mem hZ h0 i)
      (e14.fresh_shift (fun j hj => hwf j (by omega)))
    have e15 := e14.trans e5
    obtain ⟨e6, hl6, hm6⟩ := rcbIntSub_extLen r5.1 (rpWRange P) r4.2 r5.2 h0
      (fun i _ => encList_getD_le_of_mem hm4 h0 i) (fun i _ => encList_getD_le_of_mem hm5 h0 i)
      (e15.fresh_shift (fun j hj => hwf j (by omega)))
    exact ⟨(e15.trans e6).mono (by omega) le_rfl, hl6, hm6⟩

lemma rawBuildDiffDotRowA_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encRawDiffDotArgs (encList encNat))) encRawCB)
      (encProd encRawCB (encList (encList encNat)))
      (fun t => rawBuildDiffDotRowA t.1.1 t.1.2.1 t.2 t.1.2.2) := by
  have hArr := rcbBuildVecArray_polyTM ddStepA_polyTM (Polynomial.C 90 * Polynomial.X + Polynomial.C 10) Polynomial.X
    (fun ctx c k Wlen hW hwf => by
      rcases ctx with ⟨P, a, zeroW⟩
      set M := (encProd encRawParams (encProd encRawDiffDotArgs (encList encNat)) (P, a, zeroW)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams _ (P, (a, zeroW))
      have ha_le : (encRawDiffDotArgs a).length ≤ M := le_trans (left_le_encProd_length encRawDiffDotArgs (encList encNat) (a, zeroW)) (right_le_encProd_length encRawParams _ (P, (a, zeroW)))
      have hZ_le : (encList encNat zeroW).length ≤ M := le_trans (right_le_encProd_length encRawDiffDotArgs (encList encNat) (a, zeroW)) (right_le_encProd_length encRawParams _ (P, (a, zeroW)))
      have hRL := rp_range_lens_le P
      have hdf := dd_fields_le a
      have h0 : 2 ≤ Wlen := by omega
      have hG : (Polynomial.C 90 * Polynomial.X + Polynomial.C 10).eval M = 90 * M + 10 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hG] at hwf ⊢
      obtain ⟨e1, hl1, hm1⟩ := ddStepA_extLen P a zeroW c k Wlen h0
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun j hj => hwf j (by omega))
      exact ⟨e1.mono (by omega) le_rfl, by simp only [Polynomial.eval_X]; omega, hm1⟩)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.comp (PolyTM.fst_of PolyTM.fst) rpDRange_polyTM))) hArr)

lemma rawBuildDiffDotRowV1_polyTM :
    PolyTM (encProd (encProd encRawParams encRawDiffDotArgs) encRawCB)
      (encProd encRawCB (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) (encList encNat)))
      (fun t => rawBuildDiffDotRowV1 t.1.1 t.1.2 t.2) := by
  let E := encProd (encProd encRawParams encRawDiffDotArgs) encRawCB
  let T := (RawParams × RawDiffDotArgs) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have ha : PolyTM E encRawDiffDotArgs (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hnR := PolyTM.comp hP rpNRange_polyTM
  have hiW : PolyTM E (encList encNat) (fun t => ddIW t.1.2) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of ha))
  have hjW : PolyTM E (encList encNat) (fun t => ddJW t.1.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of ha))
  have hgIm : PolyTM E (encList encNat) (fun t => ddGIm t.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of ha))
  have hZRe := PolyTM.comp hP rawZReTable_polyTM
  have hZIm := PolyTM.comp hP rawZImTable_polyTM
  let f1 : T → RawCB × List ℕ := fun t => rcbSelectVec t.2 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (ddIW t.1.2) (rawZReTable t.1.1)
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hiW hZRe)) rcbSelectVec_polyTM)
  let f2 : T → RawCB × List ℕ := fun t => rcbSelectVec (f1 t).1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (ddIW t.1.2) (rawZImTable t.1.1)
  have hr2 : PolyTM E (encProd encRawCB (encList encNat)) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hiW hZIm)) rcbSelectVec_polyTM)
  let f3 : T → RawCB × List ℕ := fun t => rcbSelectVec (f2 t).1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (ddJW t.1.2) (rawZReTable t.1.1)
  have hr3 : PolyTM E (encProd encRawCB (encList encNat)) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hjW hZRe)) rcbSelectVec_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rcbSelectVec (f3 t).1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (ddJW t.1.2) (rawZImTable t.1.1)
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hjW hZIm)) rcbSelectVec_polyTM)
  let f5 : T → RawCB × List ℕ := fun t => rcbIntNeg (f4 t).1 (rpWRange t.1.1) (ddGIm t.1.2)
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) hwR) hgIm) rcbIntNeg_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4))) (PolyTM.snd_of hr5)))

lemma rawBuildDiffDotRowV2_polyTM :
    PolyTM (encProd (encProd encRawParams encRawDiffDotArgs)
        (encProd encRawCB (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) (encList encNat))))
      (encProd encRawCB (encProd (encList encNat) (encList encNat)))
      (fun t => rawBuildDiffDotRowV2 t.1.1 t.1.2 t.2.1 t.2.2.1.1.1 t.2.2.1.1.2 t.2.2.1.2.1 t.2.2.1.2.2 t.2.2.2) := by
  let E := encProd (encProd encRawParams encRawDiffDotArgs)
    (encProd encRawCB (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) (encList encNat)))
  let T := (RawParams × RawDiffDotArgs) × (RawCB × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have ha : PolyTM E encRawDiffDotArgs (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hziRe : PolyTM E (encList encNat) (fun t => t.2.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hziIm : PolyTM E (encList encNat) (fun t => t.2.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hzjRe : PolyTM E (encList encNat) (fun t => t.2.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hzjIm : PolyTM E (encList encNat) (fun t => t.2.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hgcIm : PolyTM E (encList encNat) (fun t => t.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hgRe : PolyTM E (encList encNat) (fun t => ddGRe t.1.2) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of ha))
  have hp1Re : PolyTM E (encList encNat) (fun t => ddP1Re t.1.2) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of ha)))
  have hp1Im : PolyTM E (encList encNat) (fun t => ddP1Im t.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of ha)))
  have hp2Re : PolyTM E (encList encNat) (fun t => ddP2Re t.1.2) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of ha)))
  have hp2Im : PolyTM E (encList encNat) (fun t => ddP2Im t.1.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of ha)))
  let f6 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul t.2.1 (rpWRange t.1.1) (ddGRe t.1.2) t.2.2.2 t.2.2.1.1.1 t.2.2.1.1.2
  have hr6 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f6 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.pair (PolyTM.pair hgRe hgcIm) (PolyTM.pair hziRe hziIm))) rcbGaussMul_polyTM)
  let f7 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f6 t).1 (rpWRange t.1.1) (f6 t).2.1 (f6 t).2.2 (ddP1Re t.1.2) (ddP1Im t.1.2)
  have hr7 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f7 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr6) hwR) (PolyTM.pair (PolyTM.snd_of hr6) (PolyTM.pair hp1Re hp1Im))) rcbGaussMul_polyTM)
  let f8 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f7 t).1 (rpWRange t.1.1) (ddGRe t.1.2) t.2.2.2 t.2.2.1.2.1 t.2.2.1.2.2
  have hr8 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f8 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr7) hwR) (PolyTM.pair (PolyTM.pair hgRe hgcIm) (PolyTM.pair hzjRe hzjIm))) rcbGaussMul_polyTM)
  let f9 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f8 t).1 (rpWRange t.1.1) (f8 t).2.1 (f8 t).2.2 (ddP2Re t.1.2) (ddP2Im t.1.2)
  have hr9 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f9 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr8) hwR) (PolyTM.pair (PolyTM.snd_of hr8) (PolyTM.pair hp2Re hp2Im))) rcbGaussMul_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hr9) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hr7)) (PolyTM.fst_of (PolyTM.snd_of hr9))))

private lemma ddStepB_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encRawDiffDotArgs (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) ddStepB := by
  let E := encProd (encProd encRawParams (encProd encRawDiffDotArgs (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))) (encProd encRawCB encNat)
  let T := (RawParams × RawDiffDotArgs × List ℕ × List ℕ × List ℕ) × RawCB × ℕ
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have ha : PolyTM E encRawDiffDotArgs (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hZ : PolyTM E (encList encNat) (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hv1 : PolyTM E (encList encNat) (fun t => t.1.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
  have hv2 : PolyTM E (encList encNat) (fun t => t.1.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hiW : PolyTM E (encList encNat) (fun t => ddIW t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of ha))
  have hjW : PolyTM E (encList encNat) (fun t => ddJW t.1.2.1) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of ha))
  let f1 : T → RawCB × List ℕ := fun t => rcbConstVec t.2.1 (rpWNRange t.1.1) t.2.2
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwnR) hm) rcbConstVec_polyTM)
  let f2 : T → RawCB × ℕ := fun t => rcbEqVec (f1 t).1 (rpWNRange t.1.1) (ddJW t.1.2.1) (f1 t).2
  have hr2 : PolyTM E (encProd encRawCB encNat) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hwnR) (PolyTM.pair hjW (PolyTM.snd_of hr1))) rcbEqVec_polyTM)
  let f3 : T → RawCB × ℕ := fun t => rcbEqVec (f2 t).1 (rpWNRange t.1.1) (ddIW t.1.2.1) (f1 t).2
  have hr3 : PolyTM E (encProd encRawCB encNat) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) hwnR) (PolyTM.pair hiW (PolyTM.snd_of hr1))) rcbEqVec_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rcbMuxVec (f3 t).1 (rpWRange t.1.1) (f2 t).2 t.1.2.2.2.2 t.1.2.2.1
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) hwR) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.pair hv2 hZ))) rcbMuxVec_polyTM)
  let f5 : T → RawCB × List ℕ := fun t => rcbMuxVec (f4 t).1 (rpWRange t.1.1) (f3 t).2 t.1.2.2.2.1 t.1.2.2.1
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) hwR) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.pair hv1 hZ))) rcbMuxVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr5) hwR) (PolyTM.pair (PolyTM.snd_of hr4) (PolyTM.snd_of hr5))) rcbIntSub_polyTM)

private lemma ddStepB_extLen (P : RawParams) (a : RawDiffDotArgs) (zeroW v1Re v2Re : List ℕ) (c : RawCB) (m Wlen : ℕ)
    (h0 : 2 ≤ Wlen)
    (hIW : ∀ w ∈ ddIW a, (encNat w).length ≤ Wlen) (hJW : ∀ w ∈ ddJW a, (encNat w).length ≤ Wlen)
    (hZ : ∀ w ∈ zeroW, (encNat w).length ≤ Wlen)
    (hv1 : ∀ w ∈ v1Re, (encNat w).length ≤ Wlen) (hv2 : ∀ w ∈ v2Re, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    c.ExtLen (ddStepB ((P, a, zeroW, v1Re, v2Re), c, m)).1 (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) (2 * Wlen + 2) ∧
    (ddStepB ((P, a, zeroW, v1Re, v2Re), c, m)).2.length = (rpWRange P).length ∧
    ∀ w ∈ (ddStepB ((P, a, zeroW, v1Re, v2Re), c, m)).2, (encNat w).length ≤ Wlen := by
  unfold ddStepB; dsimp only
  set r1 := rcbConstVec c (rpWNRange P) m
  set r2 := rcbEqVec r1.1 (rpWNRange P) (ddJW a) r1.2
  set r3 := rcbEqVec r2.1 (rpWNRange P) (ddIW a) r1.2
  set r4 := rcbMuxVec r3.1 (rpWRange P) r2.2 v2Re zeroW
  set r5 := rcbMuxVec r4.1 (rpWRange P) r3.2 v1Re zeroW
  set r6 := rcbIntSub r5.1 (rpWRange P) r4.2 r5.2
  obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWNRange P) m (fun j hj => hwf j (by omega))
  obtain ⟨e2, w2⟩ := rcbEqVec_extLen r1.1 (rpWNRange P) (ddJW a) r1.2
    (fun i _ => encList_getD_le_of_mem hJW h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e1.fresh_shift (fun j hj => hwf j (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, w3⟩ := rcbEqVec_extLen r2.1 (rpWNRange P) (ddIW a) r1.2
    (fun i _ => encList_getD_le_of_mem hIW h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e12.fresh_shift (fun j hj => hwf j (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, _, hm4⟩ := rcbMuxVec_extLen r3.1 (rpWRange P) r2.2 v2Re zeroW w2
    (fun i _ => encList_getD_le_of_mem hv2 h0 i) (fun i _ => encList_getD_le_of_mem hZ h0 i)
    (e13.fresh_shift (fun j hj => hwf j (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, _, hm5⟩ := rcbMuxVec_extLen r4.1 (rpWRange P) r3.2 v1Re zeroW w3
    (fun i _ => encList_getD_le_of_mem hv1 h0 i) (fun i _ => encList_getD_le_of_mem hZ h0 i)
    (e14.fresh_shift (fun j hj => hwf j (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, hl6, hm6⟩ := rcbIntSub_extLen r5.1 (rpWRange P) r4.2 r5.2 h0
    (fun i _ => encList_getD_le_of_mem hm4 h0 i) (fun i _ => encList_getD_le_of_mem hm5 h0 i)
    (e15.fresh_shift (fun j hj => hwf j (by omega)))
  exact ⟨(e15.trans e6).mono (by omega) le_rfl, hl6, hm6⟩

lemma rawBuildDiffDotRowB_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encRawDiffDotArgs (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))) encRawCB)
      (encProd encRawCB (encList (encList encNat)))
      (fun t => rawBuildDiffDotRowB t.1.1 t.1.2.1 t.2 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2) := by
  have hArr := rcbBuildVecArray_polyTM ddStepB_polyTM (Polynomial.C 90 * Polynomial.X + Polynomial.C 10) Polynomial.X
    (fun ctx c m Wlen hW hwf => by
      rcases ctx with ⟨P, a, zeroW, v1Re, v2Re⟩
      let E3 := encProd (encList encNat) (encProd (encList encNat) (encList encNat))
      let E2 := encProd encRawDiffDotArgs E3
      set M := (encProd encRawParams E2 (P, (a, (zeroW, (v1Re, v2Re))))).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams E2 (P, (a, (zeroW, (v1Re, v2Re))))
      have h2_le : (E2 (a, (zeroW, (v1Re, v2Re)))).length ≤ M := right_le_encProd_length encRawParams E2 (P, (a, (zeroW, (v1Re, v2Re))))
      have ha_le : (encRawDiffDotArgs a).length ≤ M := le_trans (left_le_encProd_length encRawDiffDotArgs E3 (a, (zeroW, (v1Re, v2Re)))) h2_le
      have h3_le : (E3 (zeroW, (v1Re, v2Re))).length ≤ M := le_trans (right_le_encProd_length encRawDiffDotArgs E3 (a, (zeroW, (v1Re, v2Re)))) h2_le
      have hZ_le : (encList encNat zeroW).length ≤ M := le_trans (left_le_encProd_length (encList encNat) _ (zeroW, (v1Re, v2Re))) h3_le
      have hv12_le := le_trans (right_le_encProd_length (encList encNat) (encProd (encList encNat) (encList encNat)) (zeroW, (v1Re, v2Re))) h3_le
      have hv1_le : (encList encNat v1Re).length ≤ M := le_trans (left_le_encProd_length (encList encNat) (encList encNat) (v1Re, v2Re)) hv12_le
      have hv2_le : (encList encNat v2Re).length ≤ M := le_trans (right_le_encProd_length (encList encNat) (encList encNat) (v1Re, v2Re)) hv12_le
      have hRL := rp_range_lens_le P
      have hdf := dd_fields_le a
      have h0 : 2 ≤ Wlen := by omega
      have hG : (Polynomial.C 90 * Polynomial.X + Polynomial.C 10).eval M = 90 * M + 10 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hG] at hwf ⊢
      obtain ⟨e1, hl1, hm1⟩ := ddStepB_extLen P a zeroW v1Re v2Re c m Wlen h0
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun w hw => le_trans (encA_le_encList encNat hw) (by omega))
        (fun j hj => hwf j (by omega))
      exact ⟨e1.mono (by omega) le_rfl, by simp only [Polynomial.eval_X]; omega, hm1⟩)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.comp (PolyTM.fst_of PolyTM.fst) rpNRange_polyTM))) hArr)

lemma rawBuildDiffDotRow_polyTM :
    PolyTM (encProd encRawParams (encProd encRawCB encRawDiffDotArgs))
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildDiffDotRow t.1 t.2.1 t.2.2) := by
  let E := encProd encRawParams (encProd encRawCB encRawDiffDotArgs)
  let T := RawParams × RawCB × RawDiffDotArgs
  have hP : PolyTM E encRawParams (fun t => t.1) := PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have ha : PolyTM E encRawDiffDotArgs (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  let f0 : T → RawCB × List ℕ := fun t => rcbIntConst t.2.1 (rpWRange t.1) 0
  have hr0 : PolyTM E (encProd encRawCB (encList encNat)) f0 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.const E encInt 0)) rcbIntConst_polyTM)
  let fA : T → RawCB × List (List ℕ) := fun t => rawBuildDiffDotRowA t.1 t.2.2 (f0 t).1 (f0 t).2
  have hrA : PolyTM E (encProd encRawCB (encList (encList encNat))) fA :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair ha (PolyTM.snd_of hr0))) (PolyTM.fst_of hr0)) rawBuildDiffDotRowA_polyTM)
  let fV1 : T → RawCB × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ := fun t => rawBuildDiffDotRowV1 t.1 t.2.2 (fA t).1
  have hrV1 : PolyTM E (encProd encRawCB (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) (encList encNat))) fV1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP ha) (PolyTM.fst_of hrA)) rawBuildDiffDotRowV1_polyTM)
  let fV2 : T → RawCB × List ℕ × List ℕ := fun t =>
    rawBuildDiffDotRowV2 t.1 t.2.2 (fV1 t).1 (fV1 t).2.1.1.1 (fV1 t).2.1.1.2 (fV1 t).2.1.2.1 (fV1 t).2.1.2.2 (fV1 t).2.2
  have hrV2 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) fV2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP ha) hrV1) rawBuildDiffDotRowV2_polyTM)
  let fB : T → RawCB × List (List ℕ) := fun t => rawBuildDiffDotRowB t.1 t.2.2 (fV2 t).1 (f0 t).2 (fV2 t).2.1 (fV2 t).2.2
  have hrB : PolyTM E (encProd encRawCB (encList (encList encNat))) fB :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair ha (PolyTM.pair (PolyTM.snd_of hr0) (PolyTM.snd_of hrV2)))) (PolyTM.fst_of hrV2)) rawBuildDiffDotRowB_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hrB) (PolyTM.pair (PolyTM.snd_of hrA) (PolyTM.snd_of hrB)))

private lemma rawBuildDiffDotRowV1_extLen (P : RawParams) (a : RawDiffDotArgs) (cA : RawCB) (Wlen : ℕ)
    (h0 : 2 ≤ Wlen)
    (hGIm : ∀ w ∈ ddGIm a, (encNat w).length ≤ Wlen)
    (hIW : ∀ w ∈ ddIW a, (encNat w).length ≤ Wlen) (hJW : ∀ w ∈ ddJW a, (encNat w).length ≤ Wlen)
    (hZRe_m : ∀ k, ∀ w ∈ (rawZReTable P).getD k [], (encNat w).length ≤ Wlen)
    (hZIm_m : ∀ k, ∀ w ∈ (rawZImTable P).getD k [], (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 4 * ((rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1)) + (31 * (rpWRange P).length + 1),
      (encNat (cA.1.1 + cA.1.2 + j)).length ≤ Wlen) :
    let r := rawBuildDiffDotRowV1 P a cA
    cA.ExtLen r.1 (4 * ((rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1)) + (31 * (rpWRange P).length + 1)) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1.1.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.1.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.1.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.1.2.2, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ r.2.2, (encNat w).length ≤ Wlen) := by
  unfold rawBuildDiffDotRowV1
  let r1 := rcbSelectVec cA (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZReTable P)
  let r2 := rcbSelectVec r1.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZImTable P)
  let r3 := rcbSelectVec r2.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZReTable P)
  let r4 := rcbSelectVec r3.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZImTable P)
  obtain ⟨e1, hm1⟩ := rcbSelectVec_extLen cA (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZReTable P) h0
    (fun i _ => encList_getD_le_of_mem hIW h0 i) hZRe_m (fun j hj => hwf j (by omega))
  obtain ⟨e2, hm2⟩ := rcbSelectVec_extLen r1.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZImTable P) h0
    (fun i _ => encList_getD_le_of_mem hIW h0 i) hZIm_m (e1.fresh_shift (fun j hj => hwf j (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, hm3⟩ := rcbSelectVec_extLen r2.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZReTable P) h0
    (fun i _ => encList_getD_le_of_mem hJW h0 i) hZRe_m (e12.fresh_shift (fun j hj => hwf j (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, hm4⟩ := rcbSelectVec_extLen r3.1 (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZImTable P) h0
    (fun i _ => encList_getD_le_of_mem hJW h0 i) hZIm_m (e13.fresh_shift (fun j hj => hwf j (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, _, hm5⟩ := rcbIntNeg_extLen r4.1 (rpWRange P) (ddGIm a) h0
    (fun i _ => encList_getD_le_of_mem hGIm h0 i) (e14.fresh_shift (fun j hj => hwf j (by omega)))
  exact ⟨(e14.trans e5).mono (by omega) le_rfl, hm1, hm2, hm3, hm4, hm5⟩

private lemma rcbGaussMul2_extLen (c : RawCB) (wR aRe aIm bRe bIm cRe cIm : List ℕ) (Wlen : ℕ) (h0 : 2 ≤ Wlen)
    (haRe : ∀ w ∈ aRe, (encNat w).length ≤ Wlen) (haIm : ∀ w ∈ aIm, (encNat w).length ≤ Wlen)
    (hbRe : ∀ w ∈ bRe, (encNat w).length ≤ Wlen) (hbIm : ∀ w ∈ bIm, (encNat w).length ≤ Wlen)
    (hcRe : ∀ w ∈ cRe, (encNat w).length ≤ Wlen) (hcIm : ∀ w ∈ cIm, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 2 * (4 * (wR.length + wR.length * (wR.length * 28 + 2)) + (wR.length * 42 + 2) + (wR.length * 20 + 1)),
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    let r := rcbGaussMul2 c wR aRe aIm bRe bIm cRe cIm
    c.ExtLen r.1 (2 * (4 * (wR.length + wR.length * (wR.length * 28 + 2)) + (wR.length * 42 + 2) + (wR.length * 20 + 1))) (2 * Wlen + 2) ∧
    (∀ w ∈ r.2.1, (encNat w).length ≤ Wlen) := by
  unfold rcbGaussMul2
  obtain ⟨e1, _, _, hm1r, hm1i⟩ := rcbGaussMul_extLen c wR aRe aIm bRe bIm h0 haRe haIm hbRe hbIm
    (fun j hj => hwf j (by omega))
  obtain ⟨e2, _, _, hm2r, _⟩ := rcbGaussMul_extLen _ wR _ _ cRe cIm h0 hm1r hm1i hcRe hcIm
    (e1.fresh_shift (fun j hj => hwf j (by omega)))
  exact ⟨(e1.trans e2).mono (by omega) le_rfl, hm2r⟩

lemma rawBuildDiffDotRow_extLen (P : RawParams) (c : RawCB) (a : RawDiffDotArgs) (Wlen : ℕ)
    (hW : 10 * (encRawParams P).length + 20 ≤ Wlen)
    (hGRe : ∀ w ∈ ddGRe a, (encNat w).length ≤ Wlen) (hGIm : ∀ w ∈ ddGIm a, (encNat w).length ≤ Wlen)
    (hIW : ∀ w ∈ ddIW a, (encNat w).length ≤ Wlen) (hJW : ∀ w ∈ ddJW a, (encNat w).length ≤ Wlen)
    (hP1Re : ∀ w ∈ ddP1Re a, (encNat w).length ≤ Wlen) (hP1Im : ∀ w ∈ ddP1Im a, (encNat w).length ≤ Wlen)
    (hP2Re : ∀ w ∈ ddP2Re a, (encNat w).length ≤ Wlen) (hP2Im : ∀ w ∈ ddP2Im a, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 1000 * (encRawParams P).length * (encRawParams P).length + 400 * (encRawParams P).length + 50,
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    let r := rawBuildDiffDotRow P c a
    c.ExtLen r.1 (1000 * (encRawParams P).length * (encRawParams P).length + 400 * (encRawParams P).length + 50) (2 * Wlen + 2) ∧
    r.2.1.length = (rpDRange P).length ∧
    r.2.2.length = (rpNRange P).length ∧
    (∀ row ∈ r.2.1, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ row ∈ r.2.2, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  set M := (encRawParams P).length
  set M2 := M * M
  have hM2 : 1000 * M * M = 1000 * M2 := by dsimp only [M2]; ring
  rw [hM2] at hwf ⊢
  have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
  have h0 : 2 ≤ Wlen := by omega
  have hZRe_m : ∀ k, ∀ w ∈ (rawZReTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZReTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw
      simp only [rawZReTable, List.getElem_map] at hw
      have hmem : (rpNRange P)[k]'(by simpa [rawZReTable] using hk) ∈ rpNRange P := List.getElem_mem _
      have hk_le : (encNat ((rpNRange P)[k]'(by simpa [rawZReTable] using hk))).length ≤ M :=
        le_trans (encA_le_encList encNat hmem) hRg.1
      have h1 := rawSignExtWires_mem_le _ _ _ hw
      have h2 := natBitLen_add_le_up (rpOffZRe P) (((rpNRange P)[k]'(by simpa [rawZReTable] using hk)) * (rpBz P + 1))
      have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa [rawZReTable] using hk)) (rpBz P + 1)
      have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
      have h6 := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa [rawZReTable] using hk)); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  have hZIm_m : ∀ k, ∀ w ∈ (rawZImTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZImTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw
      simp only [rawZImTable, List.getElem_map] at hw
      have hmem : (rpNRange P)[k]'(by simpa [rawZImTable] using hk) ∈ rpNRange P := List.getElem_mem _
      have hk_le : (encNat ((rpNRange P)[k]'(by simpa [rawZImTable] using hk))).length ≤ M :=
        le_trans (encA_le_encList encNat hmem) hRg.1
      have h1 := rawSignExtWires_mem_le _ _ _ hw
      have h2 := natBitLen_add_le_up (rpOffZIm P) (((rpNRange P)[k]'(by simpa [rawZImTable] using hk)) * (rpBz P + 1))
      have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa [rawZImTable] using hk)) (rpBz P + 1)
      have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
      have h6 := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa [rawZImTable] using hk)); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  -- Polynomial bounds
  have hD_step : (rpDRange P).length * (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) ≤ 90 * M2 + 10 * M := by
    have h1 := Nat.mul_le_mul (show (rpDRange P).length ≤ M by omega) (show 20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10 ≤ 90 * M + 10 by omega)
    have h2 : M * (90 * M + 10) = 90 * M2 + 10 * M := by simp only [M2]; ring
    omega
  have hN_step : (rpNRange P).length * (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) ≤ 90 * M2 + 10 * M := by
    have h1 := Nat.mul_le_mul (show (rpNRange P).length ≤ M by omega) (show 20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10 ≤ 90 * M + 10 by omega)
    have h2 : M * (90 * M + 10) = 90 * M2 + 10 * M := by simp only [M2]; ring
    omega
  have hSelN : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (show (rpNRange P).length ≤ M by omega) (show 10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hGMul : 4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
      ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1) ≤ 112 * M2 + 74 * M + 3 := by
    have h1 : (rpWRange P).length * (rpWRange P).length ≤ M2 := Nat.mul_le_mul (show (rpWRange P).length ≤ M by omega) (show (rpWRange P).length ≤ M by omega)
    have h2 : 4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) =
        112 * ((rpWRange P).length * (rpWRange P).length) + 12 * (rpWRange P).length := by ring
    omega
  have hV2_ext : ∀ (c5 : RawCB) (ziRe ziIm zjRe zjIm gcIm : List ℕ),
      (∀ w ∈ ziRe, (encNat w).length ≤ Wlen) → (∀ w ∈ ziIm, (encNat w).length ≤ Wlen) →
      (∀ w ∈ zjRe, (encNat w).length ≤ Wlen) → (∀ w ∈ zjIm, (encNat w).length ≤ Wlen) →
      (∀ w ∈ gcIm, (encNat w).length ≤ Wlen) →
      (∀ j ≤ 4 * (4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
          ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1)),
        (encNat (c5.1.1 + c5.1.2 + j)).length ≤ Wlen) →
      let r := rawBuildDiffDotRowV2 P a c5 ziRe ziIm zjRe zjIm gcIm
      c5.ExtLen r.1 (4 * (4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
          ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1))) (2 * Wlen + 2) ∧
      (∀ w ∈ r.2.1, (encNat w).length ≤ Wlen) ∧ (∀ w ∈ r.2.2, (encNat w).length ≤ Wlen) := by
    intro c5 ziRe ziIm zjRe zjIm gcIm hziR hziI hzjR hzjI hgc hwf5
    obtain ⟨e7, hm7r⟩ := rcbGaussMul2_extLen c5 (rpWRange P) (ddGRe a) gcIm ziRe ziIm (ddP1Re a) (ddP1Im a)
      Wlen h0 hGRe hgc hziR hziI hP1Re hP1Im (fun j hj => hwf5 j (by omega))
    rcases hr7 : rcbGaussMul2 c5 (rpWRange P) (ddGRe a) gcIm ziRe ziIm (ddP1Re a) (ddP1Im a) with ⟨c7, v1Re, v1Im⟩
    rw [hr7] at e7 hm7r
    obtain ⟨e9, hm9r⟩ := rcbGaussMul2_extLen c7 (rpWRange P) (ddGRe a) gcIm zjRe zjIm (ddP2Re a) (ddP2Im a)
      Wlen h0 hGRe hgc hzjR hzjI hP2Re hP2Im (e7.fresh_shift (fun j hj => hwf5 j (by omega)))
    rcases hr9 : rcbGaussMul2 c7 (rpWRange P) (ddGRe a) gcIm zjRe zjIm (ddP2Re a) (ddP2Im a) with ⟨c9, v2Re, v2Im⟩
    rw [hr9] at e9 hm9r
    have heq : rawBuildDiffDotRowV2 P a c5 ziRe ziIm zjRe zjIm gcIm = (c9, v1Re, v2Re) := by
      unfold rawBuildDiffDotRowV2; dsimp only; rw [hr7, hr9]
    dsimp only; rw [heq]
    exact ⟨(e7.trans e9).mono (by omega) le_rfl, hm7r, hm9r⟩
  obtain ⟨e0, _, hm0⟩ := rcbIntConst_extLen c (rpWRange P) 0 (fun j hj => hwf j (by omega))
  rcases hr0 : rcbIntConst c (rpWRange P) 0 with ⟨c0, zeroW⟩
  rw [hr0] at e0 hm0
  obtain ⟨eA, hlA, hmA⟩ := rcbBuildVecArray_extLen (step := ddStepA) (P, a, zeroW) c0 (rpDRange P)
    (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) (rpWRange P).length Wlen
    (fun c' k _ hwf' => ddStepA_extLen P a zeroW c' k Wlen h0 hGRe hGIm hIW hJW hm0 hwf')
    (e0.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hrA : rawBuildDiffDotRowA P a c0 zeroW with ⟨cA, aW⟩
  have hrA' : rcbBuildVecArray ddStepA (P, a, zeroW) c0 (rpDRange P) = (cA, aW) := hrA
  rw [hrA'] at eA hlA hmA
  have e0A := e0.trans eA
  obtain ⟨eV1, hm1, hm2, hm3, hm4, hm5⟩ := rawBuildDiffDotRowV1_extLen P a cA Wlen h0 hGIm hIW hJW hZRe_m hZIm_m
    (e0A.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hrV1 : rawBuildDiffDotRowV1 P a cA with ⟨c5, ⟨⟨ziRe, ziIm⟩, ⟨zjRe, zjIm⟩⟩, gcIm⟩
  rw [hrV1] at eV1 hm1 hm2 hm3 hm4 hm5
  have e0V1 := e0A.trans eV1
  obtain ⟨eV2, hm7r, hm9r⟩ := hV2_ext c5 ziRe ziIm zjRe zjIm gcIm hm1 hm2 hm3 hm4 hm5
    (e0V1.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hrV2 : rawBuildDiffDotRowV2 P a c5 ziRe ziIm zjRe zjIm gcIm with ⟨c9, v1Re, v2Re⟩
  rw [hrV2] at eV2 hm7r hm9r
  have e0V2 := e0V1.trans eV2
  obtain ⟨eB, hlB, hmB⟩ := rcbBuildVecArray_extLen (step := ddStepB) (P, a, zeroW, v1Re, v2Re) c9 (rpNRange P)
    (20 * (rpWNRange P).length + 70 * (rpWRange P).length + 10) (rpWRange P).length Wlen
    (fun c' m _ hwf' => ddStepB_extLen P a zeroW v1Re v2Re c' m Wlen h0 hIW hJW hm0 hm7r hm9r hwf')
    (e0V2.fresh_shift (fun j hj => hwf j (by omega)))
  rcases hrB : rawBuildDiffDotRowB P a c9 zeroW v1Re v2Re with ⟨cB, bW⟩
  have hrB' : rcbBuildVecArray ddStepB (P, a, zeroW, v1Re, v2Re) c9 (rpNRange P) = (cB, bW) := hrB
  rw [hrB'] at eB hlB hmB
  have hDD : rawBuildDiffDotRow P c a = (cB, aW, bW) := by
    unfold rawBuildDiffDotRow; dsimp only; rw [hr0, hrA, hrV1, hrV2, hrB]
  dsimp only; rw [hDD]
  exact ⟨(e0V2.trans eB).mono (by omega) le_rfl, hlA, hlB, hmA, hmB⟩

set_option maxHeartbeats 800000 in
lemma rawBuildDiffDotRow_ofCB (inst : NormalizedConnInstance) (c : CircuitBuilder (PolyWit.witnessLen inst))
    (gRe gIm : Fin (WOf inst) → ℕ)
    (hgRe : ∀ b, gRe b < c.numWires) (hgIm : ∀ b, gIm b < c.numWires)
    {sg : (Fin (PolyWit.witnessLen inst) → Bool) → GaussianInt}
    (hsgRe : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (gRe b) (hgRe b)) = CircuitBuilder.intToTwosNat (WOf inst) (sg w).re % 2 ^ WOf inst)
    (hsgIm : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (gIm b) (hgIm b)) = CircuitBuilder.intToTwosNat (WOf inst) (sg w).im % 2 ^ WOf inst)
    (iW jW : Fin (PolyWit.wN inst) → ℕ)
    (hiW : ∀ b, iW b < c.numWires) (hjW : ∀ b, jW b < c.numWires)
    {si sj : (Fin (PolyWit.witnessLen inst) → Bool) → Fin inst.n}
    (hsi : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (iW b) (hiW b)) = (si w).1 % 2 ^ PolyWit.wN inst)
    (hsj : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (jW b) (hjW b)) = (sj w).1 % 2 ^ PolyWit.wN inst)
    (p1Re p1Im p2Re p2Im : Fin (WOf inst) → ℕ)
    (hp1Re : ∀ b, p1Re b < c.numWires) (hp1Im : ∀ b, p1Im b < c.numWires)
    (hp2Re : ∀ b, p2Re b < c.numWires) (hp2Im : ∀ b, p2Im b < c.numWires)
    {sp1 sp2 : (Fin (PolyWit.witnessLen inst) → Bool) → GaussianInt}
    (hsp1Re : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (p1Re b) (hp1Re b)) = CircuitBuilder.intToTwosNat (WOf inst) (sp1 w).re % 2 ^ WOf inst)
    (hsp1Im : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (p1Im b) (hp1Im b)) = CircuitBuilder.intToTwosNat (WOf inst) (sp1 w).im % 2 ^ WOf inst)
    (hsp2Re : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (p2Re b) (hp2Re b)) = CircuitBuilder.intToTwosNat (WOf inst) (sp2 w).re % 2 ^ WOf inst)
    (hsp2Im : ∀ w, CircuitBuilder.natVal (fun b => c.eval w (p2Im b) (hp2Im b)) = CircuitBuilder.intToTwosNat (WOf inst) (sp2 w).im % 2 ^ WOf inst)
    (cζ : ℤ) :
    let r := PolyWit.buildDiffDotRow inst c gRe gIm hgRe hgIm hsgRe hsgIm iW jW hiW hjW hsi hsj
      p1Re p1Im p2Re p2Im hp1Re hp1Im hp2Re hp2Im hsp1Re hsp1Im hsp2Re hsp2Im cζ
    rawBuildDiffDotRow (buildRawParams (normConnToRaw inst)) (ofCB c)
      (((vecToList gRe, vecToList gIm), (vecToList iW, vecToList jW)),
       (((vecToList p1Re, vecToList p1Im), (vecToList p2Re, vecToList p2Im)), cζ)) =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  set a : RawDiffDotArgs := (((vecToList gRe, vecToList gIm), (vecToList iW, vecToList jW)),
    (((vecToList p1Re, vecToList p1Im), (vecToList p2Re, vecToList p2Im)), cζ))
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, _, _, hDR, _, hWR, hWNR, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hnP : rpN P = inst.n := hn
  have hNRP : rpNRange P = List.range inst.n := hNR
  have hDRP : rpDRange P = List.range (PolyWit.dDim inst) := hDR
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  have hWNRP : rpWNRange P = List.range (PolyWit.wN inst) := hWNR
  let r0 := rcbIntConst (ofCB c) (rpWRange P) 0
  let rA := rawBuildDiffDotRowA P a r0.1 r0.2
  let rV1 := rawBuildDiffDotRowV1 P a rA.1
  let rV2 := rawBuildDiffDotRowV2 P a rV1.1 rV1.2.1.1.1 rV1.2.1.1.2 rV1.2.1.2.1 rV1.2.1.2.2 rV1.2.2
  let rB := rawBuildDiffDotRowB P a rV2.1 r0.2 rV2.2.1 rV2.2.2
  change (rB.1, rA.2, rB.2) = _
  unfold PolyWit.buildDiffDotRow
  try dsimp (config := { iota := false }) only
  split; rename_i c0 zeroW e0 ltZero corZero sz0 h_s0
  have h0 : r0 = (ofCB c0, vecToList zeroW) := by
    dsimp only [r0]; rw [hWRP]
    have h := rcbIntConst_ofCB c (WOf inst) 0; dsimp only at h; rw [h_s0] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i cA aW eA ltA corA szA h_sA
  have hA : rA = (ofCB cA, vec2ToList aW) := by
    dsimp only [rA, rawBuildDiffDotRowA]; rw [h0, hDRP]
    have hA' := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_sA; dsimp (config := { iota := false }) only at hA'; rw [← hA']
    apply rcbBuildVecArray_ofCB ddStepA (P, a, vecToList zeroW) c0 (PolyWit.dDim inst) (WOf inst)
    intro k c' hc'
    by_cases hk : k.1 = 2 * inst.n - 2
    · have hLHS : ddStepA ((P, a, vecToList zeroW), ofCB c', k.1) = rcbIntConst (ofCB c') (List.range (WOf inst)) cζ := by
        unfold ddStepA; dsimp only [a, ddCZeta]; rw [hnP, hWRP, hk]; simp
      refine hLHS.trans ?_; simp only [hk, ↓reduceDIte]
      exact rcbIntConst_ofCB c' (WOf inst) cζ
    · have hbeq : (k.1 == 2 * inst.n - 2) = false := beq_false_of_ne hk
      have hval : (if (k.1 % 2 == 0) = true then ddGRe a else ddGIm a) =
          vecToList (if k.1 % 2 = 0 then gRe else gIm) := by
        dsimp only [a, ddGRe, ddGIm]; by_cases he : k.1 % 2 = 0 <;> simp [he]
      have hiW_a : ddIW a = vecToList iW := rfl
      have hjW_a : ddJW a = vecToList jW := rfl
      let s1 := rcbConstVec (ofCB c') (List.range (PolyWit.wN inst)) (k.1 / 2 + 1)
      let s2 := rcbEqVec s1.1 (List.range (PolyWit.wN inst)) (vecToList iW) s1.2
      let s3 := rcbEqVec s2.1 (List.range (PolyWit.wN inst)) (vecToList jW) s1.2
      let s4 := rcbMuxVec s3.1 (List.range (WOf inst)) s2.2 (vecToList (if k.1 % 2 = 0 then gRe else gIm)) (vecToList zeroW)
      let s5 := rcbMuxVec s4.1 (List.range (WOf inst)) s3.2 (vecToList (if k.1 % 2 = 0 then gRe else gIm)) (vecToList zeroW)
      let s6 := rcbIntSub s5.1 (List.range (WOf inst)) s4.2 s5.2
      have hLHS : ddStepA ((P, a, vecToList zeroW), ofCB c', k.1) = s6 := by
        unfold ddStepA
        have hkP : (k.1 == 2 * rpN P - 2) = false := by rw [hnP]; exact hbeq
        simp only [hkP, Bool.false_eq_true, ↓reduceIte]
        dsimp only [s6, s5, s4, s3, s2, s1]; rw [hval, hiW_a, hjW_a, hWNRP, hWRP]
      refine hLHS.trans ?_; rw [dif_neg hk]
      try dsimp (config := { iota := false }) only
      split; rename_i c1 wM_ e1 ltM corM sz1 h_s1
      have h1 : s1 = (ofCB c1, vecToList wM_) := by
        have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s1; dsimp only at h; rw [← h]
        exact rcbSConstVec_ofCB c' (PolyWit.wN inst) (k.1 / 2 + 1)
      try dsimp (config := { iota := false }) only
      split; rename_i c2 eqI e2 lteqI coreqI sz2 h_s2
      have h2 : s2 = (ofCB c2, eqI) := by
        dsimp only [s2]; rw [h1]
        have h := congrArg (fun r => (ofCB r.cb', r.wire)) h_s2; dsimp only at h; rw [← h]
        exact rcbSEqVec_ofCB c1 (PolyWit.wN inst) iW wM_
      try dsimp (config := { iota := false }) only
      split; rename_i c3 eqJ e3 lteqJ coreqJ sz3 h_s3
      have h3 : s3 = (ofCB c3, eqJ) := by
        dsimp only [s3]; rw [h2, h1]
        have h := congrArg (fun r => (ofCB r.cb', r.wire)) h_s3; dsimp only at h; rw [← h]
        exact rcbSEqVec_ofCB c2 (PolyWit.wN inst) jW wM_
      try dsimp (config := { iota := false }) only
      split; rename_i c4 tI e4 lttI cortI sz4 h_s4
      have h4 : s4 = (ofCB c4, vecToList tI) := by
        dsimp only [s4]; rw [h3, h2]
        have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s4; dsimp only at h; rw [← h]
        exact rcbSIntMux_ofCB c3 (WOf inst) eqI (if k.1 % 2 = 0 then gRe else gIm) zeroW
      try dsimp (config := { iota := false }) only
      split; rename_i c5 tJ e5 lttJ cortJ sz5 h_s5
      have h5 : s5 = (ofCB c5, vecToList tJ) := by
        dsimp only [s5]; rw [h4, h3]
        have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s5; dsimp only at h; rw [← h]
        exact rcbSIntMux_ofCB c4 (WOf inst) eqJ (if k.1 % 2 = 0 then gRe else gIm) zeroW
      try dsimp (config := { iota := false }) only
      split; rename_i c6 diffW e6 ltdiff cordiff sz6 h_s6
      dsimp only [s6]; rw [h5, h4]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s6; dsimp only at h; rw [← h]
      exact rcbSIntSub_ofCB c5 (WOf inst) tI tJ
  try dsimp (config := { iota := false }) only
  split; rename_i c1 ziRe e1 ltziRe corziRe sz1 h_s1
  try dsimp (config := { iota := false }) only
  split; rename_i c2 ziIm e2 ltziIm corziIm sz2 h_s2
  try dsimp (config := { iota := false }) only
  split; rename_i c3 zjRe e3 ltzjRe corzjRe sz3 h_s3
  try dsimp (config := { iota := false }) only
  split; rename_i c4 zjIm e4 ltzjIm corzjIm sz4 h_s4
  try dsimp (config := { iota := false }) only
  split; rename_i c5 gcIm e5 ltgcIm corgcIm sz5 h_s5
  have hV1 : rV1 = (ofCB c5, ((vecToList ziRe, vecToList ziIm), (vecToList zjRe, vecToList zjIm)), vecToList gcIm) := by
    dsimp only [rV1]; rw [hA]; unfold rawBuildDiffDotRowV1
    have h1 : rcbSelectVec (ofCB cA) (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZReTable P) = (ofCB c1, vecToList ziRe) := by
      dsimp only [a, ddIW]; rw [hWR, hWNR, hNR, rawZReTable_eq inst]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s1; dsimp only at h; rw [← h]
      exact rcbSSelectVec_ofCB cA (WOf inst) (PolyWit.wN inst) inst.n iW (PolyWit.zReWires inst)
    have h2 : rcbSelectVec (ofCB c1) (rpWRange P) (rpWNRange P) (rpNRange P) (ddIW a) (rawZImTable P) = (ofCB c2, vecToList ziIm) := by
      dsimp only [a, ddIW]; rw [hWR, hWNR, hNR, rawZImTable_eq inst]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s2; dsimp only at h; rw [← h]
      exact rcbSSelectVec_ofCB c1 (WOf inst) (PolyWit.wN inst) inst.n iW (PolyWit.zImWires inst)
    have h3 : rcbSelectVec (ofCB c2) (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZReTable P) = (ofCB c3, vecToList zjRe) := by
      dsimp only [a, ddJW]; rw [hWR, hWNR, hNR, rawZReTable_eq inst]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s3; dsimp only at h; rw [← h]
      exact rcbSSelectVec_ofCB c2 (WOf inst) (PolyWit.wN inst) inst.n jW (PolyWit.zReWires inst)
    have h4 : rcbSelectVec (ofCB c3) (rpWRange P) (rpWNRange P) (rpNRange P) (ddJW a) (rawZImTable P) = (ofCB c4, vecToList zjIm) := by
      dsimp only [a, ddJW]; rw [hWR, hWNR, hNR, rawZImTable_eq inst]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s4; dsimp only at h; rw [← h]
      exact rcbSSelectVec_ofCB c3 (WOf inst) (PolyWit.wN inst) inst.n jW (PolyWit.zImWires inst)
    have h5 : rcbIntNeg (ofCB c4) (rpWRange P) (ddGIm a) = (ofCB c5, vecToList gcIm) := by
      dsimp only [a, ddGIm]; rw [hWR]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s5; dsimp only at h; rw [← h]
      exact rcbSIntNeg_ofCB c4 (WOf inst) gIm
    dsimp only; rw [h1, h2, h3, h4, h5]
  try dsimp (config := { iota := false }) only
  split; rename_i c6 gziRe gziIm e6 ltgziRe ltgziIm corgziRe corgziIm sz6 h_s6
  try dsimp (config := { iota := false }) only
  split; rename_i c7 v1Re v1Im e7 ltv1Re ltv1Im corv1Re corv1Im sz7 h_s7
  try dsimp (config := { iota := false }) only
  split; rename_i c8 gzjRe gzjIm e8 ltgzjRe ltgzjIm corgzjRe corgzjIm sz8 h_s8
  try dsimp (config := { iota := false }) only
  split; rename_i c9 v2Re v2Im e9 ltv2Re ltv2Im corv2Re corv2Im sz9 h_s9
  have hV2 : rV2 = (ofCB c9, vecToList v1Re, vecToList v2Re) := by
    dsimp only [rV2]; rw [hV1]; unfold rawBuildDiffDotRowV2 rcbGaussMul2
    have h6 : rcbGaussMul (ofCB c5) (rpWRange P) (ddGRe a) (vecToList gcIm) (vecToList ziRe) (vecToList ziIm) = (ofCB c6, vecToList gziRe, vecToList gziIm) := by
      dsimp only [a, ddGRe]; rw [hWR]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s6; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c5 (WOf inst) gRe gcIm ziRe ziIm
    have h7 : rcbGaussMul (ofCB c6) (rpWRange P) (vecToList gziRe) (vecToList gziIm) (ddP1Re a) (ddP1Im a) = (ofCB c7, vecToList v1Re, vecToList v1Im) := by
      dsimp only [a, ddP1Re, ddP1Im]; rw [hWR]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s7; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c6 (WOf inst) gziRe gziIm p1Re p1Im
    have h8 : rcbGaussMul (ofCB c7) (rpWRange P) (ddGRe a) (vecToList gcIm) (vecToList zjRe) (vecToList zjIm) = (ofCB c8, vecToList gzjRe, vecToList gzjIm) := by
      dsimp only [a, ddGRe]; rw [hWR]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s8; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c7 (WOf inst) gRe gcIm zjRe zjIm
    have h9 : rcbGaussMul (ofCB c8) (rpWRange P) (vecToList gzjRe) (vecToList gzjIm) (ddP2Re a) (ddP2Im a) = (ofCB c9, vecToList v2Re, vecToList v2Im) := by
      dsimp only [a, ddP2Re, ddP2Im]; rw [hWR]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s9; dsimp only at h; rw [← h]
      exact rcbSGaussMul_ofCB c8 (WOf inst) gzjRe gzjIm p2Re p2Im
    dsimp only; rw [h6, h7, h8, h9]
  try dsimp (config := { iota := false }) only
  split; rename_i cB bW eB ltB corB szB h_sB
  have hB : rB = (ofCB cB, vec2ToList bW) := by
    dsimp only [rB, rawBuildDiffDotRowB]; rw [hV2, h0, hNRP]
    have hB' := congrArg (fun r => (ofCB r.cb', vec2ToList r.wires)) h_sB; dsimp (config := { iota := false }) only at hB'; rw [← hB']
    apply rcbBuildVecArray_ofCB ddStepB (P, a, vecToList zeroW, vecToList v1Re, vecToList v2Re) c9 inst.n (WOf inst)
    intro m c' hc'
    have hiW_a : ddIW a = vecToList iW := rfl
    have hjW_a : ddJW a = vecToList jW := rfl
    let s1 := rcbConstVec (ofCB c') (List.range (PolyWit.wN inst)) m.1
    let s2 := rcbEqVec s1.1 (List.range (PolyWit.wN inst)) (vecToList jW) s1.2
    let s3 := rcbEqVec s2.1 (List.range (PolyWit.wN inst)) (vecToList iW) s1.2
    let s4 := rcbMuxVec s3.1 (List.range (WOf inst)) s2.2 (vecToList v2Re) (vecToList zeroW)
    let s5 := rcbMuxVec s4.1 (List.range (WOf inst)) s3.2 (vecToList v1Re) (vecToList zeroW)
    let s6 := rcbIntSub s5.1 (List.range (WOf inst)) s4.2 s5.2
    have hLHS : ddStepB ((P, a, vecToList zeroW, vecToList v1Re, vecToList v2Re), ofCB c', m.1) = s6 := by
      unfold ddStepB; dsimp only [s6, s5, s4, s3, s2, s1]; rw [hiW_a, hjW_a, hWNRP, hWRP]
    refine hLHS.trans ?_
    try dsimp (config := { iota := false }) only
    split; rename_i c'1 wM_ e'1 ltM corM sz'1 h_s1
    have h1 : s1 = (ofCB c'1, vecToList wM_) := by
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s1; dsimp only at h; rw [← h]
      exact rcbSConstVec_ofCB c' (PolyWit.wN inst) m.1
    try dsimp (config := { iota := false }) only
    split; rename_i c'2 eqJ e'2 lteqJ coreqJ sz'2 h_s2
    have h2 : s2 = (ofCB c'2, eqJ) := by
      dsimp only [s2]; rw [h1]
      have h := congrArg (fun r => (ofCB r.cb', r.wire)) h_s2; dsimp only at h; rw [← h]
      exact rcbSEqVec_ofCB c'1 (PolyWit.wN inst) jW wM_
    try dsimp (config := { iota := false }) only
    split; rename_i c'3 eqI e'3 lteqI coreqI sz'3 h_s3
    have h3 : s3 = (ofCB c'3, eqI) := by
      dsimp only [s3]; rw [h2, h1]
      have h := congrArg (fun r => (ofCB r.cb', r.wire)) h_s3; dsimp only at h; rw [← h]
      exact rcbSEqVec_ofCB c'2 (PolyWit.wN inst) iW wM_
    try dsimp (config := { iota := false }) only
    split; rename_i c'4 tJ e'4 lttJ cortJ sz'4 h_s4
    have h4 : s4 = (ofCB c'4, vecToList tJ) := by
      dsimp only [s4]; rw [h3, h2]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s4; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c'3 (WOf inst) eqJ v2Re zeroW
    try dsimp (config := { iota := false }) only
    split; rename_i c'5 tI e'5 lttI cortI sz'5 h_s5
    have h5 : s5 = (ofCB c'5, vecToList tI) := by
      dsimp only [s5]; rw [h4, h3]
      have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s5; dsimp only at h; rw [← h]
      exact rcbSIntMux_ofCB c'4 (WOf inst) eqI v1Re zeroW
    try dsimp (config := { iota := false }) only
    split; rename_i c'6 diffW e'6 ltdiff cordiff sz'6 h_s6
    dsimp only [s6]; rw [h5, h4]
    have h := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s6; dsimp only at h; rw [← h]
    exact rcbSIntSub_ofCB c'5 (WOf inst) tJ tI
  dsimp only; rw [hB, hA]

/-! ## Section 2: `rawBuildContactRow` -/

abbrev ContactMid1 :=
  RawCB × (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))

def encContactMid1 : ContactMid1 → List Bool :=
  encProd encRawCB
    (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))))

def rawBuildContactRow1 (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j sub : ℕ) : ContactMid1 :=
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j; let peW := rawPEdgeWires P j; let ceW := rawCEdgeWires P j
  let r1 := rcbSelectVec c wR wnR nR pjW (rawZReTable P)
  let r2 := rcbSelectVec r1.1 wR wnR nR pjW (rawZImTable P)
  let r3 := rcbSelectVec r2.1 wR wmR mR peW (btEVReW bt)
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btEVImW bt)
  let pTabRe := if 3 ≤ sub then btEBReW bt else btEAReW bt
  let pTabIm := if 3 ≤ sub then btEBImW bt else btEAImW bt
  let r5 := rcbSelectVec r4.1 wR wmR mR peW pTabRe
  let r6 := rcbSelectVec r5.1 wR wmR mR peW pTabIm
  let r7 := rcbSelectVec r6.1 wR wmR mR ceW pTabRe
  let r8 := rcbSelectVec r7.1 wR wmR mR ceW pTabIm
  (r8.1, (((r1.2, r2.2), (r3.2, r4.2)), ((r5.2, r6.2), (r7.2, r8.2))))

abbrev ContactMid2 :=
  RawCB × ((List ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ)

def encContactMid2 : ContactMid2 → List Bool :=
  encProd encRawCB (encProd (encProd (encProd (encList encNat) (encList encNat)) (encList encNat)) (encProd (encList encNat) (encList encNat)))

def rawBuildContactRow2a (P : RawParams) (j : ℕ) (m1 : ContactMid1) : ContactMid2 :=
  let wR := rpWRange P; let wnR := rpWNRange P; let pjW := rawParentWires P j
  let c8 := m1.1
  let ziRe := m1.2.1.1.1; let ziIm := m1.2.1.1.2; let vRe := m1.2.1.2.1; let vIm := m1.2.1.2.2
  let r9 := rcbGaussMul c8 wR ziRe ziIm vRe vIm
  let r10 := rcbIntNeg r9.1 wR r9.2.2
  let r11 := rcbConstVec r10.1 wnR j
  let r12 := rcbConstVec r11.1 wnR (rpN P)
  let r13 := rcbLtVec r12.1 wnR pjW r12.2
  let r14 := rcbConstVec r13.1 wnR 0
  let r15 := rcbMuxVec r14.1 wnR r13.2 pjW r14.2
  (r15.1, ((r9.2.1, r9.2.2), r10.2), (r11.2, r15.2))

def rawBuildContactRow2b (P : RawParams) (sub : ℕ)
    (ep ec : List ℕ × List ℕ) (m2 : ContactMid2) :
    RawCB × List (List ℕ) × List (List ℕ) :=
  let c15 := m2.1; let gp := m2.2.1.1; let ngpIm := m2.2.1.2
  let jConstW := m2.2.2.1; let iSafeW := m2.2.2.2
  let args : RawDiffDotArgs :=
    if sub == 0 then (((ngpIm, gp.1), (iSafeW, jConstW)), ((ep, ec), 0))
    else if sub == 1 then (((ngpIm, gp.1), (jConstW, iSafeW)), ((ec, ep), 0))
    else if sub == 2 then ((gp, (jConstW, iSafeW)), ((ec, ep), -1))
    else ((gp, (iSafeW, jConstW)), ((ep, ec), -1))
  rawBuildDiffDotRow P c15 args

def rawBuildContactRow2 (P : RawParams) (j sub : ℕ) (m1 : ContactMid1) :
    RawCB × List (List ℕ) × List (List ℕ) :=
  rawBuildContactRow2b P sub m1.2.2.1 m1.2.2.2 (rawBuildContactRow2a P j m1)

def rawBuildContactRow (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j sub : ℕ) :
    RawCB × List (List ℕ) × List (List ℕ) :=
  rawBuildContactRow2 P j sub (rawBuildContactRow1 P bt c j sub)

lemma rawBuildContactRow1_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB (encProd encNat encNat)))
      encContactMid1
      (fun t => rawBuildContactRow1 t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB (encProd encNat encNat))
  let T := (RawParams × RawBaseTables) × RawCB × ℕ × ℕ
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hj : PolyTM E encNat (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hsub : PolyTM E encNat (fun t => t.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hwmR := PolyTM.comp hP rpWMRange_polyTM
  have hnR := PolyTM.comp hP rpNRange_polyTM
  have hmR := PolyTM.comp hP rpMRange_polyTM
  have hPj := PolyTM.comp (PolyTM.pair hP hj) rawParentWires_polyTM
  have hPE := PolyTM.comp (PolyTM.pair hP hj) rawPEdgeWires_polyTM
  have hCE := PolyTM.comp (PolyTM.pair hP hj) rawCEdgeWires_polyTM
  have hZRe := PolyTM.comp hP rawZReTable_polyTM
  have hZIm := PolyTM.comp hP rawZImTable_polyTM
  have hEVRe := PolyTM.comp hbt btEVReW_polyTM
  have hEVIm := PolyTM.comp hbt btEVImW_polyTM
  have hUseB := PolyTM.comp₂ (PolyTM.const E encNat 3) hsub PolyTM.natBle
  have hpTabRe := PolyTM.ite hUseB (PolyTM.comp hbt btEBReW_polyTM) (PolyTM.comp hbt btEAReW_polyTM)
  have hpTabIm := PolyTM.ite hUseB (PolyTM.comp hbt btEBImW_polyTM) (PolyTM.comp hbt btEAImW_polyTM)
  let f1 : T → RawCB × List ℕ := fun t => rcbSelectVec t.2.1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2.1) (rawZReTable t.1.1)
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hZRe)) rcbSelectVec_polyTM)
  let f2 : T → RawCB × List ℕ := fun t => rcbSelectVec (f1 t).1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2.1) (rawZImTable t.1.1)
  have hr2 : PolyTM E (encProd encRawCB (encList encNat)) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hZIm)) rcbSelectVec_polyTM)
  let f3 : T → RawCB × List ℕ := fun t => rcbSelectVec (f2 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2.1) (btEVReW t.1.2)
  have hr3 : PolyTM E (encProd encRawCB (encList encNat)) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hEVRe)) rcbSelectVec_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rcbSelectVec (f3 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2.1) (btEVImW t.1.2)
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hEVIm)) rcbSelectVec_polyTM)
  let f5 : T → RawCB × List ℕ := fun t => rcbSelectVec (f4 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2.1) (if 3 ≤ t.2.2.2 then btEBReW t.1.2 else btEAReW t.1.2)
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun t => by dsimp only [f5]; by_cases h : 3 ≤ t.2.2.2 <;> simp [h])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hpTabRe)) rcbSelectVec_polyTM)
  let f6 : T → RawCB × List ℕ := fun t => rcbSelectVec (f5 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2.1) (if 3 ≤ t.2.2.2 then btEBImW t.1.2 else btEAImW t.1.2)
  have hr6 : PolyTM E (encProd encRawCB (encList encNat)) f6 :=
    PolyTM.of_eq (fun t => by dsimp only [f6]; by_cases h : 3 ≤ t.2.2.2 <;> simp [h])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hpTabIm)) rcbSelectVec_polyTM)
  let f7 : T → RawCB × List ℕ := fun t => rcbSelectVec (f6 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawCEdgeWires t.1.1 t.2.2.1) (if 3 ≤ t.2.2.2 then btEBReW t.1.2 else btEAReW t.1.2)
  have hr7 : PolyTM E (encProd encRawCB (encList encNat)) f7 :=
    PolyTM.of_eq (fun t => by dsimp only [f7]; by_cases h : 3 ≤ t.2.2.2 <;> simp [h])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr6) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hCE hpTabRe)) rcbSelectVec_polyTM)
  let f8 : T → RawCB × List ℕ := fun t => rcbSelectVec (f7 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawCEdgeWires t.1.1 t.2.2.1) (if 3 ≤ t.2.2.2 then btEBImW t.1.2 else btEAImW t.1.2)
  have hr8 : PolyTM E (encProd encRawCB (encList encNat)) f8 :=
    PolyTM.of_eq (fun t => by dsimp only [f8]; by_cases h : 3 ≤ t.2.2.2 <;> simp [h])
      (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr7) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hCE hpTabIm)) rcbSelectVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr8)
      (PolyTM.pair (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4)))
        (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr5) (PolyTM.snd_of hr6)) (PolyTM.pair (PolyTM.snd_of hr7) (PolyTM.snd_of hr8)))))

lemma rawBuildContactRow2a_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) encContactMid1)
      encContactMid2
      (fun t => rawBuildContactRow2a t.1.1 t.1.2 t.2) := by
  let E := encProd (encProd encRawParams encNat) encContactMid1
  let T := (RawParams × ℕ) × ContactMid1
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hj : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc8 : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hziRe : PolyTM E (encList encNat) (fun t => t.2.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hziIm : PolyTM E (encList encNat) (fun t => t.2.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hvRe : PolyTM E (encList encNat) (fun t => t.2.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hvIm : PolyTM E (encList encNat) (fun t => t.2.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hPj := PolyTM.comp (PolyTM.pair hP hj) rawParentWires_polyTM
  let f9 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul t.2.1 (rpWRange t.1.1) t.2.2.1.1.1 t.2.2.1.1.2 t.2.2.1.2.1 t.2.2.1.2.2
  have hr9 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f9 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc8 hwR) (PolyTM.pair (PolyTM.pair hziRe hziIm) (PolyTM.pair hvRe hvIm))) rcbGaussMul_polyTM)
  let f10 : T → RawCB × List ℕ := fun t => rcbIntNeg (f9 t).1 (rpWRange t.1.1) (f9 t).2.2
  have hr10 : PolyTM E (encProd encRawCB (encList encNat)) f10 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr9) hwR) (PolyTM.snd_of (PolyTM.snd_of hr9))) rcbIntNeg_polyTM)
  let f11 : T → RawCB × List ℕ := fun t => rcbConstVec (f10 t).1 (rpWNRange t.1.1) t.1.2
  have hr11 : PolyTM E (encProd encRawCB (encList encNat)) f11 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr10) hwnR) hj) rcbConstVec_polyTM)
  let f12 : T → RawCB × List ℕ := fun t => rcbConstVec (f11 t).1 (rpWNRange t.1.1) (rpN t.1.1)
  have hr12 : PolyTM E (encProd encRawCB (encList encNat)) f12 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr11) hwnR) (PolyTM.comp hP rpN_polyTM)) rcbConstVec_polyTM)
  let f13 : T → RawCB × ℕ := fun t => rcbLtVec (f12 t).1 (rpWNRange t.1.1) (rawParentWires t.1.1 t.1.2) (f12 t).2
  have hr13 : PolyTM E (encProd encRawCB encNat) f13 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr12) hwnR) (PolyTM.pair hPj (PolyTM.snd_of hr12))) rcbLtVec_polyTM)
  let f14 : T → RawCB × List ℕ := fun t => rcbConstVec (f13 t).1 (rpWNRange t.1.1) 0
  have hr14 : PolyTM E (encProd encRawCB (encList encNat)) f14 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr13) hwnR) (PolyTM.const E encNat 0)) rcbConstVec_polyTM)
  let f15 : T → RawCB × List ℕ := fun t => rcbMuxVec (f14 t).1 (rpWNRange t.1.1) (f13 t).2 (rawParentWires t.1.1 t.1.2) (f14 t).2
  have hr15 : PolyTM E (encProd encRawCB (encList encNat)) f15 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr14) hwnR) (PolyTM.pair (PolyTM.snd_of hr13) (PolyTM.pair hPj (PolyTM.snd_of hr14)))) rcbMuxVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr15) (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr9) (PolyTM.snd_of hr10)) (PolyTM.pair (PolyTM.snd_of hr11) (PolyTM.snd_of hr15))))

lemma rawBuildContactRow2b_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) encContactMid2))
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildContactRow2b t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2) := by
  let E := encProd (encProd encRawParams encNat) (encProd (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) encContactMid2)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hsub : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hep : PolyTM E (encProd (encList encNat) (encList encNat)) (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hec : PolyTM E (encProd (encList encNat) (encList encNat)) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hc15 : PolyTM E encRawCB (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hgp : PolyTM E (encProd (encList encNat) (encList encNat)) (fun t => t.2.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hngpIm : PolyTM E (encList encNat) (fun t => t.2.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hjC : PolyTM E (encList encNat) (fun t => t.2.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hiS : PolyTM E (encList encNat) (fun t => t.2.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hgPerp := PolyTM.pair hngpIm (PolyTM.fst_of hgp)
  have hij := PolyTM.pair hiS hjC
  have hji := PolyTM.pair hjC hiS
  have h0_ := PolyTM.const E encInt 0
  have hm1 := PolyTM.const E encInt (-1)
  have hargs0 := PolyTM.pair (PolyTM.pair hgPerp hij) (PolyTM.pair (PolyTM.pair hep hec) h0_)
  have hargs1 := PolyTM.pair (PolyTM.pair hgPerp hji) (PolyTM.pair (PolyTM.pair hec hep) h0_)
  have hargs2 := PolyTM.pair (PolyTM.pair hgp hji) (PolyTM.pair (PolyTM.pair hec hep) hm1)
  have hargs3 := PolyTM.pair (PolyTM.pair hgp hij) (PolyTM.pair (PolyTM.pair hep hec) hm1)
  have hargs := PolyTM.ite (PolyTM.comp₂ hsub (PolyTM.const E encNat 0) PolyTM.natBeq) hargs0
    (PolyTM.ite (PolyTM.comp₂ hsub (PolyTM.const E encNat 1) PolyTM.natBeq) hargs1
      (PolyTM.ite (PolyTM.comp₂ hsub (PolyTM.const E encNat 2) PolyTM.natBeq) hargs2 hargs3))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hP (PolyTM.pair hc15 hargs)) rawBuildDiffDotRow_polyTM)

lemma rawBuildContactRow2_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat encNat)) encContactMid1)
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildContactRow2 t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  let E := encProd (encProd encRawParams (encProd encNat encNat)) encContactMid1
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hj : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hsub : PolyTM E encNat (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hm1 : PolyTM E encContactMid1 (fun t => t.2) := PolyTM.snd
  have hm2 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hj) hm1) rawBuildContactRow2a_polyTM
  have hepc : PolyTM E (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))) (fun t => t.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of hm1)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hsub) (PolyTM.pair hepc hm2)) rawBuildContactRow2b_polyTM)

lemma rawBuildContactRow_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB (encProd encNat encNat)))
      (encProd encRawCB (encProd (encList (encList encNat)) (encList (encList encNat))))
      (fun t => rawBuildContactRow t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2) := by
  have h := PolyTM.comp
    (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)) rawBuildContactRow1_polyTM)
    rawBuildContactRow2_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawBuildContactRow_extLen (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j sub Wlen : ℕ)
    (hW : 10 * (encProd encRawParams encRawBaseTables (P, bt)).length + 10 * natBitLen j + 20 ≤ Wlen)
    (hwf : ∀ k ≤ 1500 * (encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length +
        600 * (encProd encRawParams encRawBaseTables (P, bt)).length + 100,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    let r := rawBuildContactRow P bt c j sub
    c.ExtLen r.1 (1500 * (encProd encRawParams encRawBaseTables (P, bt)).length * (encProd encRawParams encRawBaseTables (P, bt)).length +
        600 * (encProd encRawParams encRawBaseTables (P, bt)).length + 100) (2 * Wlen + 2) ∧
    r.2.1.length = (rpDRange P).length ∧
    r.2.2.length = (rpNRange P).length ∧
    (∀ row ∈ r.2.1, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
    (∀ row ∈ r.2.2, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := by
  set M := (encProd encRawParams encRawBaseTables (P, bt)).length
  set M2 := M * M
  have hM2 : 1500 * M * M = 1500 * M2 := by dsimp only [M2]; ring
  rw [hM2] at hwf ⊢
  have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams encRawBaseTables (P, bt)
  have hbt_le : (encRawBaseTables bt).length ≤ M := right_le_encProd_length encRawParams encRawBaseTables (P, bt)
  have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
  have hbtF := bt_fields_le bt
  have h0 : 2 ≤ Wlen := by omega
  have hPj_m : ∀ w ∈ rawParentWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_mul_le_tri j (rpWN P); omega
  have hPE_m : ∀ w ∈ rawPEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffPEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hCE_m : ∀ w ∈ rawCEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffCEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hZRe_m : ∀ k, ∀ w ∈ (rawZReTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZReTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw; simp only [rawZReTable, List.getElem_map] at hw
      have hmem := List.getElem_mem (show k < (rpNRange P).length by simpa [rawZReTable] using hk)
      have hk_le : (encNat ((rpNRange P)[k]'(by simpa [rawZReTable] using hk))).length ≤ M := le_trans (encA_le_encList encNat hmem) (le_trans hRg.1 hP_le)
      have h1 := rawSignExtWires_mem_le _ _ _ hw
      have h2 := natBitLen_add_le_up (rpOffZRe P) (((rpNRange P)[k]'(by simpa [rawZReTable] using hk)) * (rpBz P + 1))
      have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa [rawZReTable] using hk)) (rpBz P + 1)
      have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
      have h6 := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa [rawZReTable] using hk)); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  have hZIm_m : ∀ k, ∀ w ∈ (rawZImTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZImTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw; simp only [rawZImTable, List.getElem_map] at hw
      have hmem := List.getElem_mem (show k < (rpNRange P).length by simpa [rawZImTable] using hk)
      have hk_le : (encNat ((rpNRange P)[k]'(by simpa [rawZImTable] using hk))).length ≤ M := le_trans (encA_le_encList encNat hmem) (le_trans hRg.1 hP_le)
      have h1 := rawSignExtWires_mem_le _ _ _ hw
      have h2 := natBitLen_add_le_up (rpOffZIm P) (((rpNRange P)[k]'(by simpa [rawZImTable] using hk)) * (rpBz P + 1))
      have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa [rawZImTable] using hk)) (rpBz P + 1)
      have h4 := natBitLen_add_le_up (rpBz P) 1; have h5 : natBitLen 1 = 1 := by decide
      have h6 := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa [rawZImTable] using hk)); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  have hTab_m : ∀ (L : List (List ℕ)), (encList (encList encNat) L).length ≤ M → ∀ k, ∀ w ∈ L.getD k [], (encNat w).length ≤ Wlen := fun L hL k w hw => by
    by_cases hk : k < L.length
    · rw [List.getD_eq_getElem _ _ hk] at hw
      have h1 := encA_le_encList encNat hw
      have h2 := encA_le_encList (encList encNat) (List.getElem_mem hk); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  have hEVRe_m := hTab_m (btEVReW bt) (le_trans hbtF.2.2.2.2.2.2.2.1 hbt_le)
  have hEVIm_m := hTab_m (btEVImW bt) (le_trans hbtF.2.2.2.2.2.2.2.2.1 hbt_le)
  have hTabRe_m : ∀ k, ∀ w ∈ (if 3 ≤ sub then btEBReW bt else btEAReW bt).getD k [], (encNat w).length ≤ Wlen := by
    split_ifs
    · exact hTab_m (btEBReW bt) (le_trans hbtF.2.2.2.2.2.1 hbt_le)
    · exact hTab_m (btEAReW bt) (le_trans hbtF.2.2.2.1 hbt_le)
  have hTabIm_m : ∀ k, ∀ w ∈ (if 3 ≤ sub then btEBImW bt else btEAImW bt).getD k [], (encNat w).length ≤ Wlen := by
    split_ifs
    · exact hTab_m (btEBImW bt) (le_trans hbtF.2.2.2.2.2.2.1 hbt_le)
    · exact hTab_m (btEAImW bt) (le_trans hbtF.2.2.2.2.1 hbt_le)
  -- Polynomial bounds
  have hSelN : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (show (rpNRange P).length ≤ M by omega) (show 10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hSelM : (rpMRange P).length * (10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (show (rpMRange P).length ≤ M by omega) (show 10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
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
  unfold rawBuildContactRow rawBuildContactRow1 rawBuildContactRow2 rawBuildContactRow2a rawBuildContactRow2b; dsimp only
  set pTabRe := if 3 ≤ sub then btEBReW bt else btEAReW bt
  set pTabIm := if 3 ≤ sub then btEBImW bt else btEAImW bt
  set r1 := rcbSelectVec c (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZReTable P)
  set r2 := rcbSelectVec r1.1 (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZImTable P)
  set r3 := rcbSelectVec r2.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVReW bt)
  set r4 := rcbSelectVec r3.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVImW bt)
  set r5 := rcbSelectVec r4.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) pTabRe
  set r6 := rcbSelectVec r5.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) pTabIm
  set r7 := rcbSelectVec r6.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) pTabRe
  set r8 := rcbSelectVec r7.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) pTabIm
  set r9 := rcbGaussMul r8.1 (rpWRange P) r1.2 r2.2 r3.2 r4.2
  set r10 := rcbIntNeg r9.1 (rpWRange P) r9.2.2
  set r11 := rcbConstVec r10.1 (rpWNRange P) j
  set r12 := rcbConstVec r11.1 (rpWNRange P) (rpN P)
  set r13 := rcbLtVec r12.1 (rpWNRange P) (rawParentWires P j) r12.2
  set r14 := rcbConstVec r13.1 (rpWNRange P) 0
  set r15 := rcbMuxVec r14.1 (rpWNRange P) r13.2 (rawParentWires P j) r14.2
  obtain ⟨e1, hm1⟩ := rcbSelectVec_extLen c (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZReTable P) h0
    (fun i _ => encList_getD_le_of_mem hPj_m h0 i) hZRe_m (fun k hk => hwf k (by omega))
  obtain ⟨e2, hm2⟩ := rcbSelectVec_extLen r1.1 (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZImTable P) h0
    (fun i _ => encList_getD_le_of_mem hPj_m h0 i) hZIm_m (e1.fresh_shift (fun k hk => hwf k (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, hm3⟩ := rcbSelectVec_extLen r2.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVReW bt) h0
    (fun i _ => encList_getD_le_of_mem hPE_m h0 i) hEVRe_m (e12.fresh_shift (fun k hk => hwf k (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, hm4⟩ := rcbSelectVec_extLen r3.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVImW bt) h0
    (fun i _ => encList_getD_le_of_mem hPE_m h0 i) hEVIm_m (e13.fresh_shift (fun k hk => hwf k (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, hm5⟩ := rcbSelectVec_extLen r4.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) pTabRe h0
    (fun i _ => encList_getD_le_of_mem hPE_m h0 i) hTabRe_m (e14.fresh_shift (fun k hk => hwf k (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, hm6⟩ := rcbSelectVec_extLen r5.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) pTabIm h0
    (fun i _ => encList_getD_le_of_mem hPE_m h0 i) hTabIm_m (e15.fresh_shift (fun k hk => hwf k (by omega)))
  have e16 := e15.trans e6
  obtain ⟨e7, hm7⟩ := rcbSelectVec_extLen r6.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) pTabRe h0
    (fun i _ => encList_getD_le_of_mem hCE_m h0 i) hTabRe_m (e16.fresh_shift (fun k hk => hwf k (by omega)))
  have e17 := e16.trans e7
  obtain ⟨e8, hm8⟩ := rcbSelectVec_extLen r7.1 (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) pTabIm h0
    (fun i _ => encList_getD_le_of_mem hCE_m h0 i) hTabIm_m (e17.fresh_shift (fun k hk => hwf k (by omega)))
  have e18 := e17.trans e8
  obtain ⟨e9, _, _, hm9r, hm9i⟩ := rcbGaussMul_extLen r8.1 (rpWRange P) r1.2 r2.2 r3.2 r4.2 h0 hm1 hm2 hm3 hm4 (e18.fresh_shift (fun k hk => hwf k (by omega)))
  have e19 := e18.trans e9
  obtain ⟨e10, _, hm10⟩ := rcbIntNeg_extLen r9.1 (rpWRange P) r9.2.2 h0 (fun i _ => encList_getD_le_of_mem hm9i h0 i) (e19.fresh_shift (fun k hk => hwf k (by omega)))
  have e110 := e19.trans e10
  obtain ⟨e11, _, hm11⟩ := rcbConstVec_extLen r10.1 (rpWNRange P) j (e110.fresh_shift (fun k hk => hwf k (by omega)))
  have e111 := e110.trans e11
  obtain ⟨e12', _, hm12⟩ := rcbConstVec_extLen r11.1 (rpWNRange P) (rpN P) (e111.fresh_shift (fun k hk => hwf k (by omega)))
  have e112 := e111.trans e12'
  obtain ⟨e13', w13⟩ := rcbLtVec_extLen r12.1 (rpWNRange P) (rawParentWires P j) r12.2 h0
    (fun i _ => encList_getD_le_of_mem hPj_m h0 i) (fun i _ => encList_getD_le_of_mem hm12 h0 i) (e112.fresh_shift (fun k hk => hwf k (by omega)))
  have e113 := e112.trans e13'
  obtain ⟨e14', _, hm14⟩ := rcbConstVec_extLen r13.1 (rpWNRange P) 0 (e113.fresh_shift (fun k hk => hwf k (by omega)))
  have e114 := e113.trans e14'
  obtain ⟨e15', _, hm15⟩ := rcbMuxVec_extLen r14.1 (rpWNRange P) r13.2 (rawParentWires P j) r14.2 w13
    (fun i _ => encList_getD_le_of_mem hPj_m h0 i) (fun i _ => encList_getD_le_of_mem hm14 h0 i) (e114.fresh_shift (fun k hk => hwf k (by omega)))
  have e115 := e114.trans e15'
  have hDD : ∀ args : RawDiffDotArgs,
      (∀ w ∈ ddGRe args, (encNat w).length ≤ Wlen) → (∀ w ∈ ddGIm args, (encNat w).length ≤ Wlen) →
      (∀ w ∈ ddIW args, (encNat w).length ≤ Wlen) → (∀ w ∈ ddJW args, (encNat w).length ≤ Wlen) →
      (∀ w ∈ ddP1Re args, (encNat w).length ≤ Wlen) → (∀ w ∈ ddP1Im args, (encNat w).length ≤ Wlen) →
      (∀ w ∈ ddP2Re args, (encNat w).length ≤ Wlen) → (∀ w ∈ ddP2Im args, (encNat w).length ≤ Wlen) →
      let r := rawBuildDiffDotRow P r15.1 args
      c.ExtLen r.1 (1500 * M2 + 600 * M + 100) (2 * Wlen + 2) ∧
      r.2.1.length = (rpDRange P).length ∧
      r.2.2.length = (rpNRange P).length ∧
      (∀ row ∈ r.2.1, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) ∧
      (∀ row ∈ r.2.2, row.length = (rpWRange P).length ∧ ∀ w ∈ row, (encNat w).length ≤ Wlen) := fun args h1 h2 h3 h4 h5 h6 h7 h8 => by
    obtain ⟨ed, hlA, hlB, hA, hB⟩ := rawBuildDiffDotRow_extLen P r15.1 args Wlen (by omega) h1 h2 h3 h4 h5 h6 h7 h8
      (e115.fresh_shift (fun k hk => hwf k (by omega)))
    exact ⟨(e115.trans ed).mono (by omega) le_rfl, hlA, hlB, hA, hB⟩
  split_ifs
  · exact hDD _ hm10 hm9r hm15 hm11 hm5 hm6 hm7 hm8
  · exact hDD _ hm10 hm9r hm11 hm15 hm7 hm8 hm5 hm6
  · exact hDD _ hm9r hm9i hm11 hm15 hm7 hm8 hm5 hm6
  · exact hDD _ hm9r hm9i hm15 hm11 hm5 hm6 hm7 hm8

set_option maxHeartbeats 800000 in
lemma rawBuildContactRow_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c)
    (j : Fin inst.n) (sub : ℕ) :
    let r := PolyWit.buildContactRow inst bt c hec j sub
    rawBuildContactRow (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) j.1 sub =
      (ofCB r.cb', vec2ToList r.aW, vec2ToList r.bW) := by
  set P := buildRawParams (normConnToRaw inst)
  set btR := baseTablesToRaw bt
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, hMR, _, _, _, hWR, hWNR, hWMR, _, _⟩ := buildRawParams_ranges_eq inst
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j.1; let peW := rawPEdgeWires P j.1; let ceW := rawCEdgeWires P j.1
  let r1 := rcbSelectVec (ofCB c) wR wnR nR pjW (rawZReTable P)
  let r2 := rcbSelectVec r1.1 wR wnR nR pjW (rawZImTable P)
  let r3 := rcbSelectVec r2.1 wR wmR mR peW (btEVReW btR)
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btEVImW btR)
  let pTabRe := if 3 ≤ sub then btEBReW btR else btEAReW btR
  let pTabIm := if 3 ≤ sub then btEBImW btR else btEAImW btR
  let r5 := rcbSelectVec r4.1 wR wmR mR peW pTabRe
  let r6 := rcbSelectVec r5.1 wR wmR mR peW pTabIm
  let r7 := rcbSelectVec r6.1 wR wmR mR ceW pTabRe
  let r8 := rcbSelectVec r7.1 wR wmR mR ceW pTabIm
  let r9 := rcbGaussMul r8.1 wR r1.2 r2.2 r3.2 r4.2
  let r10 := rcbIntNeg r9.1 wR r9.2.2
  let r11 := rcbConstVec r10.1 wnR j.1
  let r12 := rcbConstVec r11.1 wnR (rpN P)
  let r13 := rcbLtVec r12.1 wnR pjW r12.2
  let r14 := rcbConstVec r13.1 wnR 0
  let r15 := rcbMuxVec r14.1 wnR r13.2 pjW r14.2
  let args : RawDiffDotArgs :=
    if sub == 0 then (((r10.2, r9.2.1), (r15.2, r11.2)), (((r5.2, r6.2), (r7.2, r8.2)), 0))
    else if sub == 1 then (((r10.2, r9.2.1), (r11.2, r15.2)), (((r7.2, r8.2), (r5.2, r6.2)), 0))
    else if sub == 2 then (((r9.2.1, r9.2.2), (r11.2, r15.2)), (((r7.2, r8.2), (r5.2, r6.2)), -1))
    else (((r9.2.1, r9.2.2), (r15.2, r11.2)), (((r5.2, r6.2), (r7.2, r8.2)), -1))
  change rawBuildDiffDotRow P r15.1 args = _
  dsimp only
  unfold PolyWit.buildContactRow
  try dsimp (config := { iota := false }) only
  split; rename_i c1 ziRe e1 ltziRe corziRe sz1 h_s1
  have h1 : r1 = (ofCB c1, vecToList ziRe) := by
    dsimp only [r1, wR, wnR, nR, pjW]; rw [hWR, hWNR, hNR, rawParentWires_eq inst j, rawZReTable_eq inst]
    have h := rcbSSelectVec_ofCB c (WOf inst) (PolyWit.wN inst) inst.n (hN := inst.hn) _ (PolyWit.zReWires inst)
      (hidx := PolyWit.parentWires_lt inst c j) (sidx := fun w => PolyWit.decParent inst w j)
      (hsidx := fun w => PolyWit.eval_sliceWires c _ (PolyWit.wN inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := PolyWit.zReWires_lt inst c)
      (svals := fun k w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).re) (hsvals := fun k w => PolyWit.eval_zReWires inst c k w)
    dsimp only at h; rw [h_s1] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c2 ziIm e2 ltziIm corziIm sz2 h_s2
  have h2 : r2 = (ofCB c2, vecToList ziIm) := by
    dsimp only [r2, wR, wnR, nR, pjW]; rw [h1, hWR, hWNR, hNR, rawParentWires_eq inst j, rawZImTable_eq inst]
    have h := rcbSSelectVec_ofCB c1 (WOf inst) (PolyWit.wN inst) inst.n (hN := inst.hn) _ (PolyWit.zImWires inst)
      (hidx := PolyWit.parentWires_lt inst c1 j) (sidx := fun w => PolyWit.decParent inst w j)
      (hsidx := fun w => PolyWit.eval_sliceWires c1 _ (PolyWit.wN inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := PolyWit.zImWires_lt inst c1)
      (svals := fun k w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).im) (hsvals := fun k w => PolyWit.eval_zImWires inst c1 k w)
    dsimp only at h; rw [h_s2] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c3 vRe e3 ltvRe corvRe sz3 h_s3
  have h3 : r3 = (ofCB c3, vecToList vRe) := by
    dsimp only [r3, wR, wmR, mR, peW, btR, btEVReW, baseTablesToRaw]; rw [h2, hWR, hWMR, hMR, rawPEdgeWires_eq inst j]
    have eB2 := hec.trans (e1.trans e2)
    have h := rcbSSelectVec_ofCB c2 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVReW
      (hidx := PolyWit.pEdgeWires_lt inst c2 j) (sidx := fun w => PolyWit.decPEdge inst w j)
      (hsidx := fun w => PolyWit.eval_sliceWires c2 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB2.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re)
      (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB2 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w])
    dsimp only at h; rw [h_s3] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c4 vIm e4 ltvIm corvIm sz4 h_s4
  have h4 : r4 = (ofCB c4, vecToList vIm) := by
    dsimp only [r4, wR, wmR, mR, peW, btR, btEVImW, baseTablesToRaw]; rw [h3, hWR, hWMR, hMR, rawPEdgeWires_eq inst j]
    have eB3 := hec.trans (e1.trans (e2.trans e3))
    have h := rcbSSelectVec_ofCB c3 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVImW
      (hidx := PolyWit.pEdgeWires_lt inst c3 j) (sidx := fun w => PolyWit.decPEdge inst w j)
      (hsidx := fun w => PolyWit.eval_sliceWires c3 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB3.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)
      (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB3 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w])
    dsimp only at h; rw [h_s4] at h; exact h
  have hpTabRe_eq : pTabRe = vec2ToList (if decide (sub ≥ 3) = true then bt.eBReW else bt.eAReW) := by
    dsimp only [pTabRe, btR, btEBReW, btEAReW, baseTablesToRaw]; by_cases h : sub ≥ 3 <;> simp [h]
  have hpTabIm_eq : pTabIm = vec2ToList (if decide (sub ≥ 3) = true then bt.eBImW else bt.eAImW) := by
    dsimp only [pTabIm, btR, btEBImW, btEAImW, baseTablesToRaw]; by_cases h : sub ≥ 3 <;> simp [h]
  try dsimp (config := { iota := false }) only
  split; rename_i c5 epRe e5 ltepRe corepRe sz5 h_s5
  have h5 : r5 = (ofCB c5, vecToList epRe) := by
    dsimp only [r5, wR, wmR, mR, peW]; rw [h4, hWR, hWMR, hMR, rawPEdgeWires_eq inst j, hpTabRe_eq]
    have h5' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s5; dsimp only at h5'; rw [← h5']
    exact rcbSSelectVec_ofCB c4 (WOf inst) (PolyWit.wM inst) inst.numEdges _ _
  try dsimp (config := { iota := false }) only
  split; rename_i c6 epIm e6 ltepIm corepIm sz6 h_s6
  have h6 : r6 = (ofCB c6, vecToList epIm) := by
    dsimp only [r6, wR, wmR, mR, peW]; rw [h5, hWR, hWMR, hMR, rawPEdgeWires_eq inst j, hpTabIm_eq]
    have h6' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s6; dsimp only at h6'; rw [← h6']
    exact rcbSSelectVec_ofCB c5 (WOf inst) (PolyWit.wM inst) inst.numEdges _ _
  try dsimp (config := { iota := false }) only
  split; rename_i c7 ecRe e7 ltecRe corecRe sz7 h_s7
  have h7 : r7 = (ofCB c7, vecToList ecRe) := by
    dsimp only [r7, wR, wmR, mR, ceW]; rw [h6, hWR, hWMR, hMR, rawCEdgeWires_eq inst j, hpTabRe_eq]
    have h7' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s7; dsimp only at h7'; rw [← h7']
    exact rcbSSelectVec_ofCB c6 (WOf inst) (PolyWit.wM inst) inst.numEdges _ _
  try dsimp (config := { iota := false }) only
  split; rename_i c8 ecIm e8 ltecIm corecIm sz8 h_s8
  have h8 : r8 = (ofCB c8, vecToList ecIm) := by
    dsimp only [r8, wR, wmR, mR, ceW]; rw [h7, hWR, hWMR, hMR, rawCEdgeWires_eq inst j, hpTabIm_eq]
    have h8' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s8; dsimp only at h8'; rw [← h8']
    exact rcbSSelectVec_ofCB c7 (WOf inst) (PolyWit.wM inst) inst.numEdges _ _
  try dsimp (config := { iota := false }) only
  split; rename_i c9 gpRe gpIm e9 ltgpRe ltgpIm corgpRe corgpIm sz9 h_s9
  have h9 : r9 = (ofCB c9, vecToList gpRe, vecToList gpIm) := by
    dsimp only [r9, wR]; rw [h8, h1, h2, h3, h4, hWR]
    have h9' := congrArg (fun r => (ofCB r.cb', vecToList r.reW, vecToList r.imW)) h_s9; dsimp only at h9'; rw [← h9']
    exact rcbGaussMul_ofCB c8 (WOf inst) ziRe ziIm vRe vIm _ _ _ _ _ _ _ _
  try dsimp (config := { iota := false }) only
  split; rename_i c10 ngpIm e10 ltngpIm corngpIm sz10 h_s10
  have h10 : r10 = (ofCB c10, vecToList ngpIm) := by
    dsimp only [r10, wR]; rw [h9, hWR]
    have h10' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s10; dsimp only at h10'; rw [← h10']
    exact rcbSIntNeg_ofCB c9 (WOf inst) gpIm
  try dsimp (config := { iota := false }) only
  split; rename_i c11 jConstW e11 ltjC corjC sz11 h_s11
  have h11 : r11 = (ofCB c11, vecToList jConstW) := by
    dsimp only [r11, wnR]; rw [h10, hWNR]
    have h11' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s11; dsimp only at h11'; rw [← h11']
    exact rcbSConstVec_ofCB c10 (PolyWit.wN inst) j.1
  try dsimp (config := { iota := false }) only
  split; rename_i c12 nConstW e12 ltnC cornC sz12 h_s12
  have h12 : r12 = (ofCB c12, vecToList nConstW) := by
    dsimp only [r12, wnR]; rw [h11, hWNR, hn]
    have h12' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s12; dsimp only at h12'; rw [← h12']
    exact rcbSConstVec_ofCB c11 (PolyWit.wN inst) inst.n
  try dsimp (config := { iota := false }) only
  split; rename_i c13 ltN e13 ltltN corltN sz13 h_s13
  have h13 : r13 = (ofCB c13, ltN) := by
    dsimp only [r13, wnR, pjW]; rw [h12, hWNR, rawParentWires_eq inst j]
    have h13' := congrArg (fun r => (ofCB r.cb', r.wire)) h_s13; dsimp only at h13'; rw [← h13']
    exact rcbSLtVec_ofCB c12 (PolyWit.wN inst) _ nConstW
  try dsimp (config := { iota := false }) only
  split; rename_i c14 zConstW e14 ltzC corzC sz14 h_s14
  have h14 : r14 = (ofCB c14, vecToList zConstW) := by
    dsimp only [r14, wnR]; rw [h13, hWNR]
    have h14' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s14; dsimp only at h14'; rw [← h14']
    exact rcbSConstVec_ofCB c13 (PolyWit.wN inst) 0
  try dsimp (config := { iota := false }) only
  split; rename_i c15 iSafeW e15 ltiSafe coriSafe sz15 h_s15
  have h15 : r15 = (ofCB c15, vecToList iSafeW) := by
    dsimp only [r15, wnR, pjW]; rw [h14, h13, hWNR, rawParentWires_eq inst j]
    have h15' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s15; dsimp only at h15'; rw [← h15']
    exact rcbSMuxVec_ofCB c14 (PolyWit.wN inst) ltN _ zConstW
  dsimp only [args]
  rw [h15, h11, h10, h9, h8, h7, h6, h5]
  rcases sub with _ | _ | _ | m
  · dsimp only [beq_self_eq_true, ↓reduceIte]
    exact rawBuildDiffDotRow_ofCB inst c15 ngpIm gpRe _ _ _ _ iSafeW jConstW _ _ _ _ epRe epIm ecRe ecIm _ _ _ _ _ _ _ _ 0
  · dsimp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact rawBuildDiffDotRow_ofCB inst c15 ngpIm gpRe _ _ _ _ jConstW iSafeW _ _ _ _ ecRe ecIm epRe epIm _ _ _ _ _ _ _ _ 0
  · dsimp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact rawBuildDiffDotRow_ofCB inst c15 gpRe gpIm _ _ _ _ jConstW iSafeW _ _ _ _ ecRe ecIm epRe epIm _ _ _ _ _ _ _ _ (-1)
  · have h0' : (m + 3 == 0) = false := beq_false_of_ne (by omega)
    have h1' : (m + 3 == 1) = false := beq_false_of_ne (by omega)
    have h2' : (m + 3 == 2) = false := beq_false_of_ne (by omega)
    simp only [h0', h1', h2', Bool.false_eq_true, ↓reduceIte]
    exact rawBuildDiffDotRow_ofCB inst c15 gpRe gpIm _ _ _ _ iSafeW jConstW _ _ _ _ epRe epIm ecRe ecIm _ _ _ _ _ _ _ _ (-1)

/-! ## Section 3: `rawSelect3Int` -/

private def select3Step (t : (RawParams × ℤ × ℤ × ℤ) × RawCB × ℕ) : RawCB × List ℕ :=
  let val := if t.2.2 == 0 then t.1.2.1 else if t.2.2 == 1 then t.1.2.2.1 else t.1.2.2.2
  rcbIntConst t.2.1 (rpWRange t.1.1) val

def rawSelect3Int (P : RawParams) (c : RawCB) (pIdx : ℕ) (v0 v1 v2 : ℤ) : RawCB × List ℕ :=
  let r1 := rcbBuildVecArray select3Step (P, v0, v1, v2) c [0, 1, 2]
  rcbSelectVec r1.1 (rpWRange P) (rpW2Range P) [0, 1, 2] (rawSideWires P pIdx) r1.2

private lemma select3Arr_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encInt (encProd encInt encInt))) (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray select3Step p.1 p.2.1 p.2.2) := by
  have hstep : PolyTM (encProd (encProd encRawParams (encProd encInt (encProd encInt encInt))) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) select3Step := by
    let Es := encProd (encProd encRawParams (encProd encInt (encProd encInt encInt))) (encProd encRawCB encNat)
    have hP : PolyTM Es encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hv0 : PolyTM Es encInt (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hv1 : PolyTM Es encInt (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
    have hv2 : PolyTM Es encInt (fun t => t.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
    have hc : PolyTM Es encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hs : PolyTM Es encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hval := PolyTM.ite (PolyTM.comp₂ hs (PolyTM.const Es encNat 0) PolyTM.natBeq) hv0
      (PolyTM.ite (PolyTM.comp₂ hs (PolyTM.const Es encNat 1) PolyTM.natBeq) hv1 hv2)
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.comp hP rpWRange_polyTM)) hval) rcbIntConst_polyTM)
  exact rcbBuildVecArray_polyTM hstep Polynomial.X Polynomial.X
    (fun ctx c s Wlen hW hwf => by
      rcases ctx with ⟨P, v0, v1, v2⟩
      let E3 := encProd encInt (encProd encInt encInt)
      have hP_le : (encRawParams P).length ≤ (encProd encRawParams E3 (P, (v0, (v1, v2)))).length :=
        left_le_encProd_length encRawParams E3 (P, (v0, (v1, v2)))
      have hRL := rp_range_lens_le P
      have hG : Polynomial.X.eval (encProd encRawParams E3 (P, (v0, (v1, v2)))).length =
          (encProd encRawParams E3 (P, (v0, (v1, v2)))).length := Polynomial.eval_X
      rw [hG] at hwf ⊢
      unfold select3Step; dsimp only
      obtain ⟨e1, hl1, hm1⟩ := rcbIntConst_extLen c (rpWRange P) _ (fun j hj => hwf j (by omega))
      exact ⟨e1.mono (by omega) le_rfl, by omega, hm1⟩)

set_option maxHeartbeats 400000 in
lemma rawSelect3Int_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encProd encInt (encProd encInt encInt)))) encRawCB)
      (encProd encRawCB (encList encNat))
      (fun t => rawSelect3Int t.1.1 t.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2) := by
  let E := encProd (encProd encRawParams (encProd encNat (encProd encInt (encProd encInt encInt)))) encRawCB
  let T := (RawParams × ℕ × ℤ × ℤ × ℤ) × RawCB
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hpIdx : PolyTM E encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hvs : PolyTM E (encProd encInt (encProd encInt encInt)) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc : PolyTM E encRawCB (fun t => t.2) := PolyTM.snd
  have h012 : PolyTM E (encList encNat) (fun _ => [0, 1, 2]) := PolyTM.const E (encList encNat) [0, 1, 2]
  let f1 : T → RawCB × List (List ℕ) := fun t =>
    rcbBuildVecArray select3Step (t.1.1, t.1.2.2) t.2 [0, 1, 2]
  have hr1 : PolyTM E (encProd encRawCB (encList (encList encNat))) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hvs) (PolyTM.pair hc h012)) select3Arr_polyTM)
  have hres := PolyTM.comp
    (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair (PolyTM.comp hP rpWRange_polyTM) (PolyTM.pair (PolyTM.comp hP rpW2Range_polyTM) h012)))
      (PolyTM.pair (PolyTM.comp (PolyTM.pair hP hpIdx) rawSideWires_polyTM) (PolyTM.snd_of hr1)))
    rcbSelectVec_polyTM
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨P, pIdx, v0, v1, v2⟩, c⟩; unfold rawSelect3Int; dsimp only [f1, Function.comp]) hres

lemma rawSelect3Int_extLen (P : RawParams) (c : RawCB) (pIdx : ℕ) (v0 v1 v2 : ℤ) (Wlen : ℕ)
    (h0 : 2 ≤ Wlen)
    (hSide : ∀ w ∈ rawSideWires P pIdx, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ 24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6,
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    c.ExtLen (rawSelect3Int P c pIdx v0 v1 v2).1 (24 * (rpWRange P).length + 30 * (rpW2Range P).length + 6) (2 * Wlen + 2) ∧
    ∀ w ∈ (rawSelect3Int P c pIdx v0 v1 v2).2, (encNat w).length ≤ Wlen := by
  unfold rawSelect3Int; dsimp only
  set r1 := rcbBuildVecArray select3Step (P, v0, v1, v2) c [0, 1, 2]
  obtain ⟨e1, _, hm1⟩ := rcbBuildVecArray_extLen (step := select3Step)
    (P, v0, v1, v2) c [0, 1, 2] (rpWRange P).length (rpWRange P).length Wlen
    (fun c' s _ hwf' => by
      unfold select3Step; dsimp only
      obtain ⟨ea, hla, hma⟩ := rcbIntConst_extLen c' (rpWRange P) _ hwf'
      exact ⟨ea, hla, hma⟩)
    (fun j hj => hwf j (by simp only [List.length_cons, List.length_nil] at hj; omega))
  have htab_m : ∀ k, ∀ w ∈ r1.2.getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < r1.2.length
    · rw [List.getD_eq_getElem _ _ hk] at hw; exact (hm1 _ (List.getElem_mem hk)).2 w hw
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; simp at hw
  obtain ⟨e2, hm2⟩ := rcbSelectVec_extLen r1.1 (rpWRange P) (rpW2Range P) [0, 1, 2] (rawSideWires P pIdx) r1.2 h0
    (fun i _ => encList_getD_le_of_mem hSide h0 i) htab_m
    (e1.fresh_shift (fun j hj => hwf j (by simp only [List.length_cons, List.length_nil] at hj ⊢; omega)))
  exact ⟨(e1.trans e2).mono (by simp only [List.length_cons, List.length_nil]; omega) le_rfl, hm2⟩

lemma rawSelect3Int_ofCB (inst : NormalizedConnInstance) (c : CircuitBuilder (PolyWit.witnessLen inst))
    (pIdx : Fin (PolyWit.PCount inst)) (vals : Fin 3 → ℤ) :
    let r := PolyWit.sSelect3Int inst c pIdx vals
    rawSelect3Int (buildRawParams (normConnToRaw inst)) (ofCB c) pIdx.1 (vals 0) (vals 1) (vals 2) =
      (ofCB r.cb', vecToList r.wires) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, hW2R⟩ := buildRawParams_ranges_eq inst
  have hR3 : ([0, 1, 2] : List ℕ) = List.range 3 := by decide
  unfold rawSelect3Int PolyWit.sSelect3Int
  dsimp only
  rw [hR3]
  have h1 := rcbBuildVecArray_ofCB select3Step
    (P, vals 0, vals 1, vals 2) c 3 (WOf inst) (WOf inst)
    (fun s _ => CircuitBuilder.intToTwosNat (WOf inst) (vals s))
    (fun s c' _ => c'.sIntConst (WOf inst) (vals s))
    (fun s c' _ => by
      unfold select3Step; dsimp only; rw [hWR]
      have hv : (if (s.1 == 0) = true then vals 0 else if (s.1 == 1) = true then vals 1 else vals 2) = vals s := by
        fin_cases s <;> rfl
      rw [hv]; exact rcbIntConst_ofCB c' (WOf inst) (vals s))
  dsimp only at h1
  rw [h1, hWR, hW2R, rawSideWires_eq inst pIdx]
  exact rcbSSelectVec_ofCB _ (WOf inst) 2 3 _ _

end ConnLean
