import ConnLean.TM2Std
import ConnLean.LowerPolygons

/-!
# Polynomial-Time `TM2` Computability of the Geometric Lower-Bound Compiler (`pairedWordToConn`)

This file proves `pairedWordToConn_polyTM`: the geometric polygon compiler
`pairedWordToConn : { W : PairedReturnWord // PairedDataSetting W } → ConnInstance`
is in `PolyTM` (`Turing.TM2ComputableInPolyTime`), built purely on top of
`ConnLean.TM2Std` and `ConnLean.TM2Core`.
-/

namespace ConnLean

/-! ## Section 0: General Helpers (`GaussianRat`, `ℚ`, `List` Encoding) -/

private lemma encList_map {α β : Type*} (encB : β → List Bool) (f : α → β) (l : List α) :
    encList encB (l.map f) = encList (fun a => encB (f a)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [encList, ih]

private lemma list_ofFn_id (n : ℕ) : List.ofFn (fun i : Fin n => i) = List.finRange n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma list_ofFn_eq_map_finRange {n : ℕ} {α : Type*} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma list_finRange_map_val (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma encList_length_ge_length {α : Type*} (encA : α → List Bool) (l : List α) :
    l.length ≤ (encList encA l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [encList, List.length_cons, List.length_append]
    omega

private lemma polyTM_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : PolyTM ea eb f) (hg : PolyTM eb ec g) :
    PolyTM ea ec (fun a => g (f a)) :=
  PolyTM.comp hf hg

private lemma polyTM_id_fun {α : Type} (ea : α → List Bool) : PolyTM ea ea (fun a => a) :=
  PolyTM.id ea

private lemma polyTM_gRatRe : PolyTM encGaussianRat encRat GaussianRat.re := by
  have h := splitEncRat.fst_concat (eb := encRat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => m.outputsFun (g.re, g.im)⟩⟩

private lemma polyTM_gRatIm : PolyTM encGaussianRat encRat GaussianRat.im := by
  have h := splitEncRat.snd_concat (eb := encRat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => m.outputsFun (g.re, g.im)⟩⟩

private lemma polyTM_gRatMk :
    PolyTM (encProd encRat encRat) encGaussianRat (fun p => GaussianRat.mk p.1 p.2) := by
  have h := PolyTM.concat (PolyTM.fst (eb := encRat) (ec := encRat))
    (PolyTM.snd (eb := encRat) (ec := encRat))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

private lemma polyTM_gRatNeg : PolyTM encGaussianRat encGaussianRat Neg.neg :=
  PolyTM.of_eq (fun g => by rfl)
    (PolyTM.comp₂ (PolyTM.comp polyTM_gRatRe PolyTM.ratNeg)
      (PolyTM.comp polyTM_gRatIm PolyTM.ratNeg) polyTM_gRatMk)

private lemma polyTM_ratOfNat : PolyTM encNat encRat (fun n => (n : ℚ)) :=
  PolyTM.of_eq (fun n => by simp) (PolyTM.comp PolyTM.intOfNat PolyTM.ratOfInt)

private lemma polyTM_natAddC (c : ℕ) : PolyTM encNat encNat (fun n => n + c) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat c) PolyTM.natAdd

private lemma polyTM_natMulC (c : ℕ) : PolyTM encNat encNat (fun n => c * n) :=
  PolyTM.comp₂ (PolyTM.const encNat encNat c) (PolyTM.id encNat) PolyTM.natMul

private lemma polyTM_natSubC (c : ℕ) : PolyTM encNat encNat (fun n => n - c) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat c) PolyTM.natSub

private lemma polyTM_natDivC (c : ℕ) : PolyTM encNat encNat (fun n => n / c) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat c) PolyTM.natDiv

private lemma polyTM_natModC (c : ℕ) : PolyTM encNat encNat (fun n => n % c) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat c) PolyTM.natMod

private lemma polyTM_ratAddC (c : ℚ) : PolyTM encRat encRat (fun q => q + c) :=
  PolyTM.comp₂ (PolyTM.id encRat) (PolyTM.const encRat encRat c) PolyTM.ratAdd

private lemma polyTM_ratSubC (c : ℚ) : PolyTM encRat encRat (fun q => q - c) :=
  PolyTM.comp₂ (PolyTM.id encRat) (PolyTM.const encRat encRat c) PolyTM.ratSub

private lemma polyTM_ratDivC (c : ℚ) : PolyTM encRat encRat (fun q => q / c) :=
  PolyTM.comp₂ (PolyTM.id encRat) (PolyTM.const encRat encRat c) PolyTM.ratDiv

private lemma polyTM_ratMulC (c : ℚ) : PolyTM encRat encRat (fun q => c * q) :=
  PolyTM.comp₂ (PolyTM.const encRat encRat c) (PolyTM.id encRat) PolyTM.ratMul

private lemma polyTM_listCons_of {α β : Type} {ea : α → List Bool} {encB : β → List Bool}
    {f : α → β} {g : α → List β}
    (hf : PolyTM ea encB f) (hg : PolyTM ea (encList encB) g) :
    PolyTM ea (encList encB) (fun a => f a :: g a) :=
  PolyTM.comp₂ hf hg (PolyTM.listCons encB)

private lemma polyTM_listSing_of {α β : Type} {ea : α → List Bool} {encB : β → List Bool}
    {f : α → β} (hf : PolyTM ea encB f) :
    PolyTM ea (encList encB) (fun a => [f a]) :=
  polyTM_listCons_of hf (PolyTM.listNil ea encB)

/-! ## Section 1: Parsing `encodePairedReturnWord` -/

private abbrev RawMotion := GaussianRat × GaussianRat
private abbrev RawFwdPair := RawMotion × RawMotion

private def encRawMotion (m : RawMotion) : List Bool :=
  encGaussianRat m.1 ++ encGaussianRat m.2

private def encRawFwdPair (p : RawFwdPair) : List Bool :=
  encRawMotion p.1 ++ encRawMotion p.2

private lemma splitEncRawMotion : HasPolySplitter encRawMotion :=
  HasPolySplitter.of_map _root_.id (fun _ => rfl)
    (splitEncGaussianRat.append splitEncGaussianRat)

private lemma splitEncRawFwdPair : HasPolySplitter encRawFwdPair :=
  HasPolySplitter.of_map _root_.id (fun _ => rfl)
    (splitEncRawMotion.append splitEncRawMotion)

private lemma polyTM_rawMotionV : PolyTM encRawMotion encGaussianRat Prod.fst :=
  splitEncGaussianRat.fst_concat (eb := encGaussianRat)

private lemma polyTM_rawMotionD : PolyTM encRawMotion encGaussianRat Prod.snd :=
  splitEncGaussianRat.snd_concat (eb := encGaussianRat)

private lemma polyTM_rawFwdFst : PolyTM encRawFwdPair encRawMotion Prod.fst :=
  splitEncRawMotion.fst_concat (eb := encRawMotion)

private lemma polyTM_rawFwdSnd : PolyTM encRawFwdPair encRawMotion Prod.snd :=
  splitEncRawMotion.snd_concat (eb := encRawMotion)

private def wordFwdList (W : PairedReturnWord) : List RawFwdPair :=
  (List.finRange W.n).map (fun i =>
    (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d)))

private def wordTauList (W : PairedReturnWord) : List GaussianRat :=
  (List.finRange W.n).map W.tau

private def wordMarkedList (W : PairedReturnWord) : List Bool :=
  (List.finRange W.n).map (fun i => decide (i ∈ W.marked))

private lemma encodePairedReturnWord_eq (W : PairedReturnWord) :
    encodePairedReturnWord W =
      encNat W.n ++
      (encList encRawFwdPair (wordFwdList W) ++
        (encGaussianRat W.tau0 ++
          (encList encGaussianRat (wordTauList W) ++
            encList encBool (wordMarkedList W)))) := by
  unfold encodePairedReturnWord encFinFun wordFwdList wordTauList wordMarkedList
  rw [list_ofFn_id, list_ofFn_eq_map_finRange]
  rw [encList_map encRawFwdPair, encList_map encGaussianRat, encList_map encBool]
  simp only [encRawFwdPair, encRawMotion, encRatMotion, List.append_assoc]

private lemma wordN_le_encLen (W : PairedReturnWord) :
    W.n ≤ (encodePairedReturnWord W).length := by
  rw [encodePairedReturnWord_eq]
  have h1 : (wordMarkedList W).length ≤ (encList encBool (wordMarkedList W)).length :=
    encList_length_ge_length encBool (wordMarkedList W)
  have h2 : (wordMarkedList W).length = W.n := by simp [wordMarkedList]
  simp only [List.length_append]
  omega

private lemma polyTM_wordN : PolyTM encodePairedReturnWord encNat (fun W => W.n) := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encList encRawFwdPair (wordFwdList W) ++
      (encGaussianRat W.tau0 ++
        (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W)))
  have h := splitEncNat.fst_concat (eb := eb)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  simpa [encodePairedReturnWord_eq, eb] using m.outputsFun (W.n, W)

private lemma polyTM_wordRest1 :
    PolyTM encodePairedReturnWord
      (fun W : PairedReturnWord =>
        encList encRawFwdPair (wordFwdList W) ++
          (encGaussianRat W.tau0 ++
            (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))))
      _root_.id := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encList encRawFwdPair (wordFwdList W) ++
      (encGaussianRat W.tau0 ++
        (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W)))
  have h := splitEncNat.snd_concat (eb := eb)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  simpa [encodePairedReturnWord_eq, eb] using m.outputsFun (W.n, W)

private lemma polyTM_wordFwdList :
    PolyTM encodePairedReturnWord (encList encRawFwdPair) wordFwdList := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encGaussianRat W.tau0 ++
      (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))
  have h := (splitEncList splitEncRawFwdPair).fst_concat (eb := eb)
  have hc : PolyTM
      (fun W : PairedReturnWord => encList encRawFwdPair (wordFwdList W) ++ eb W)
      (encList encRawFwdPair) wordFwdList := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (wordFwdList W, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest1 hc

private lemma polyTM_wordRest2 :
    PolyTM encodePairedReturnWord
      (fun W : PairedReturnWord =>
        encGaussianRat W.tau0 ++
          (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W)))
      _root_.id := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encGaussianRat W.tau0 ++
      (encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))
  have h := (splitEncList splitEncRawFwdPair).snd_concat (eb := eb)
  have hc : PolyTM
      (fun W : PairedReturnWord => encList encRawFwdPair (wordFwdList W) ++ eb W)
      eb _root_.id := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (wordFwdList W, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest1 hc

private lemma polyTM_wordTau0 :
    PolyTM encodePairedReturnWord encGaussianRat (fun W => W.tau0) := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W)
  have h := splitEncGaussianRat.fst_concat (eb := eb)
  have hc : PolyTM
      (fun W : PairedReturnWord => encGaussianRat W.tau0 ++ eb W)
      encGaussianRat (fun W => W.tau0) := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (W.tau0, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest2 hc

private lemma polyTM_wordRest3 :
    PolyTM encodePairedReturnWord
      (fun W : PairedReturnWord =>
        encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))
      _root_.id := by
  let eb : PairedReturnWord → List Bool := fun W =>
    encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W)
  have h := splitEncGaussianRat.snd_concat (eb := eb)
  have hc : PolyTM
      (fun W : PairedReturnWord => encGaussianRat W.tau0 ++ eb W)
      eb _root_.id := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (W.tau0, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest2 hc

private lemma polyTM_wordTauList :
    PolyTM encodePairedReturnWord (encList encGaussianRat) wordTauList := by
  have h := (splitEncList splitEncGaussianRat).fst_concat (eb := fun W => encList encBool (wordMarkedList W))
  have hc : PolyTM
      (fun W : PairedReturnWord => encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))
      (encList encGaussianRat) wordTauList := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (wordTauList W, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest3 hc

private lemma polyTM_wordMarkedList :
    PolyTM encodePairedReturnWord (encList encBool) wordMarkedList := by
  have h := (splitEncList splitEncGaussianRat).snd_concat (eb := fun W => encList encBool (wordMarkedList W))
  have hc : PolyTM
      (fun W : PairedReturnWord => encList encGaussianRat (wordTauList W) ++ encList encBool (wordMarkedList W))
      (encList encBool) wordMarkedList := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun W => m.outputsFun (wordTauList W, W)⟩⟩
  exact PolyTM.comp polyTM_wordRest3 hc

/-! ## Section 2: Rational Parameters, Gear Geometry, and `VPort.tunedVert` -/

private lemma polyTM_twoNPlusTwo : PolyTM encodePairedReturnWord encNat (fun W => 2 * W.n + 2) :=
  PolyTM.comp₂ (PolyTM.comp polyTM_wordN (polyTM_natMulC 2)) (PolyTM.const _ encNat 2) PolyTM.natAdd

private lemma polyTM_epsQ : PolyTM encodePairedReturnWord encRat epsQ := by
  have hden : PolyTM encodePairedReturnWord encNat (fun W => 10 ^ 7 * (2 * W.n + 2)) :=
    PolyTM.comp₂ (PolyTM.const _ encNat (10 ^ 7)) polyTM_twoNPlusTwo PolyTM.natMul
  refine PolyTM.of_eq (fun W => by simp [epsQ])
    (PolyTM.comp₂ (PolyTM.const encodePairedReturnWord encRat 1)
      (PolyTM.comp hden polyTM_ratOfNat) PolyTM.ratDiv)

private lemma polyTM_heightNat : PolyTM encodePairedReturnWord encNat heightNat :=
  PolyTM.of_eq (fun W => by unfold heightNat; rfl)
    (PolyTM.comp₂ (PolyTM.const _ encNat (10 ^ 15)) polyTM_twoNPlusTwo PolyTM.natMul)

private lemma polyTM_gearRadiusNat : PolyTM encodePairedReturnWord encNat gearRadiusNat :=
  PolyTM.of_eq (fun W => by unfold gearRadiusNat; rfl)
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 16) polyTM_twoNPlusTwo PolyTM.natMul)
      polyTM_heightNat PolyTM.natMul)

private lemma polyTM_gearQuarterCount : PolyTM encNat encNat gearQuarterCount :=
  PolyTM.of_eq (fun R => by unfold gearQuarterCount; rfl)
    (PolyTM.comp₂ (PolyTM.const encNat encNat (10 ^ 8)) (PolyTM.id encNat) PolyTM.natMul)

private lemma polyTM_tagRotQ :
    PolyTM (encProd encodePairedReturnWord encNat) encGaussianRat (fun p => tagRotQ p.1 p.2) := by
  have h1 := polyTM_comp (PolyTM.snd (eb := encodePairedReturnWord) (ec := encNat)) polyTM_ratOfNat
  have h2 := polyTM_comp (PolyTM.fst (eb := encodePairedReturnWord) (ec := encNat)) polyTM_epsQ
  have h3 := PolyTM.comp₂ h1 h2 PolyTM.ratMul
  have h4 := polyTM_comp h3 PolyTM.gRatCayley
  exact PolyTM.of_eq (fun p => by simp only [tagRotQ]) h4

private lemma polyTM_quarterTurnQ :
    PolyTM (encProd encNat encGaussianRat) encGaussianRat (fun p => quarterTurnQ p.1 p.2) := by
  have hq : PolyTM (encProd encNat encGaussianRat) encNat (fun p => p.1 % 4) :=
    PolyTM.comp PolyTM.fst (polyTM_natModC 4)
  have hv : PolyTM (encProd encNat encGaussianRat) encGaussianRat Prod.snd := PolyTM.snd
  have hre : PolyTM (encProd encNat encGaussianRat) encRat (fun p => p.2.re) :=
    PolyTM.comp hv polyTM_gRatRe
  have him : PolyTM (encProd encNat encGaussianRat) encRat (fun p => p.2.im) :=
    PolyTM.comp hv polyTM_gRatIm
  have h0 := hv
  have h1 : PolyTM (encProd encNat encGaussianRat) encGaussianRat (fun p => ⟨-p.2.im, p.2.re⟩) :=
    PolyTM.comp₂ (PolyTM.comp him PolyTM.ratNeg) hre polyTM_gRatMk
  have h2 : PolyTM (encProd encNat encGaussianRat) encGaussianRat (fun p => -p.2) :=
    PolyTM.comp hv polyTM_gRatNeg
  have h3 : PolyTM (encProd encNat encGaussianRat) encGaussianRat (fun p => ⟨p.2.im, -p.2.re⟩) :=
    PolyTM.comp₂ him (PolyTM.comp hre PolyTM.ratNeg) polyTM_gRatMk
  have hc0 : PolyTM (encProd encNat encGaussianRat) encBool (fun p => p.1 % 4 == 0) :=
    PolyTM.comp₂ hq (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 : PolyTM (encProd encNat encGaussianRat) encBool (fun p => p.1 % 4 == 1) :=
    PolyTM.comp₂ hq (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hc2 : PolyTM (encProd encNat encGaussianRat) encBool (fun p => p.1 % 4 == 2) :=
    PolyTM.comp₂ hq (PolyTM.const _ encNat 2) PolyTM.natBeq
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 h0 (PolyTM.ite hc1 h1 (PolyTM.ite hc2 h2 h3)))
  rcases p with ⟨q, v⟩
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [quarterTurnQ, h]

private lemma polyTM_gearDirQ :
    PolyTM (encProd encNat encNat) encGaussianRat (fun p => gearDirQ p.1 p.2) := by
  have hq : PolyTM (encProd encNat encNat) encNat (fun p => p.2 / p.1) :=
    PolyTM.comp PolyTM.swap PolyTM.natDiv
  have hrem : PolyTM (encProd encNat encNat) encNat (fun p => p.2 % p.1) :=
    PolyTM.comp PolyTM.swap PolyTM.natMod
  have hs : PolyTM (encProd encNat encNat) encRat (fun p => ((p.2 % p.1 : ℕ) : ℚ) / (p.1 : ℚ)) :=
    PolyTM.comp₂ (PolyTM.comp hrem polyTM_ratOfNat)
      (PolyTM.comp PolyTM.fst polyTM_ratOfNat) PolyTM.ratDiv
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hq (PolyTM.comp hs PolyTM.gRatCayley) polyTM_quarterTurnQ)

private lemma polyTM_gearRadiusQ :
    PolyTM (encProd encNat encNat) encRat (fun p => gearRadiusQ p.1 p.2) := by
  have hev : PolyTM (encProd encNat encNat) encBool (fun p => p.2 % 2 == 0) :=
    PolyTM.comp₂ (PolyTM.comp PolyTM.snd PolyTM.natMod2) (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hR : PolyTM (encProd encNat encNat) encRat (fun p => (p.1 : ℚ)) :=
    PolyTM.comp PolyTM.fst polyTM_ratOfNat
  have hV : PolyTM (encProd encNat encNat) encRat (fun p => (p.1 : ℚ) - 2 / 10 ^ 6) :=
    PolyTM.comp hR (polyTM_ratSubC (2 / 10 ^ 6))
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hev hR hV)
  by_cases h : p.2 % 2 = 0 <;> simp [gearRadiusQ, h]

private lemma polyTM_gearVertQ :
    PolyTM (encProd encNat encNat) encGaussianRat (fun p => gearVertQ p.1 p.2) := by
  have hw : PolyTM (encProd encNat encNat) encGaussianRat
      (fun p => gearDirQ (gearQuarterCount p.1) p.2) :=
    PolyTM.comp₂ (PolyTM.comp PolyTM.fst polyTM_gearQuarterCount) PolyTM.snd polyTM_gearDirQ
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂
      (PolyTM.comp₂ polyTM_gearRadiusQ (PolyTM.comp hw polyTM_gRatRe) PolyTM.ratMul)
      (PolyTM.comp₂ polyTM_gearRadiusQ (PolyTM.comp hw polyTM_gRatIm) PolyTM.ratMul)
      polyTM_gRatMk)

private lemma polyTM_gearVertChQ :
    PolyTM (encProd encNat encNat) encGaussianRat (fun p => gearVertChQ p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ polyTM_gearVertQ (PolyTM.const _ encGaussianRat gearCenterQ) PolyTM.gRatAdd)

private lemma polyTM_slitGearTopQ : PolyTM encNat encGaussianRat slitGearTopQ := by
  have hK : PolyTM encNat encNat gearQuarterCount := polyTM_gearQuarterCount
  have hv : PolyTM encNat encGaussianRat (fun R => gearVertQ R (2 * gearQuarterCount R - 1)) :=
    PolyTM.comp₂ (PolyTM.id encNat)
      (PolyTM.comp (PolyTM.comp hK (polyTM_natMulC 2)) (polyTM_natSubC 1))
      polyTM_gearVertQ
  have ht : PolyTM encNat encRat (fun R => wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) :=
    PolyTM.comp₂ (PolyTM.const encNat encRat wSlitHalfQ) (PolyTM.comp hv polyTM_gRatIm) PolyTM.ratDiv
  have h1mt : PolyTM encNat encRat (fun R => 1 - wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) :=
    PolyTM.comp₂ (PolyTM.const encNat encRat 1) ht PolyTM.ratSub
  have hnegR : PolyTM encNat encRat (fun R => -(R : ℚ)) :=
    PolyTM.comp polyTM_ratOfNat PolyTM.ratNeg
  have hx : PolyTM encNat encRat (fun R =>
      (1 - wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) * (-(R : ℚ)) +
      (wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) *
        (gearVertQ R (2 * gearQuarterCount R - 1)).re) :=
    PolyTM.comp₂
      (PolyTM.comp₂ h1mt hnegR PolyTM.ratMul)
      (PolyTM.comp₂ ht (PolyTM.comp hv polyTM_gRatRe) PolyTM.ratMul)
      PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hx (PolyTM.const encNat encRat wSlitHalfQ) polyTM_gRatMk)

private lemma polyTM_slitGearBotQ : PolyTM encNat encGaussianRat slitGearBotQ := by
  have hK : PolyTM encNat encNat gearQuarterCount := polyTM_gearQuarterCount
  have hv : PolyTM encNat encGaussianRat (fun R => gearVertQ R (2 * gearQuarterCount R + 1)) :=
    PolyTM.comp₂ (PolyTM.id encNat)
      (PolyTM.comp (PolyTM.comp hK (polyTM_natMulC 2)) (polyTM_natAddC 1))
      polyTM_gearVertQ
  have ht : PolyTM encNat encRat (fun R => (-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) :=
    PolyTM.comp₂ (PolyTM.const encNat encRat (-wSlitHalfQ)) (PolyTM.comp hv polyTM_gRatIm) PolyTM.ratDiv
  have h1mt : PolyTM encNat encRat (fun R => 1 - (-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) :=
    PolyTM.comp₂ (PolyTM.const encNat encRat 1) ht PolyTM.ratSub
  have hnegR : PolyTM encNat encRat (fun R => -(R : ℚ)) :=
    PolyTM.comp polyTM_ratOfNat PolyTM.ratNeg
  have hx : PolyTM encNat encRat (fun R =>
      (1 - (-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) * (-(R : ℚ)) +
      ((-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) *
        (gearVertQ R (2 * gearQuarterCount R + 1)).re) :=
    PolyTM.comp₂
      (PolyTM.comp₂ h1mt hnegR PolyTM.ratMul)
      (PolyTM.comp₂ ht (PolyTM.comp hv polyTM_gRatRe) PolyTM.ratMul)
      PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hx (PolyTM.const encNat encRat (-wSlitHalfQ)) polyTM_gRatMk)

private lemma polyTM_slitGearTopChQ : PolyTM encNat encGaussianRat slitGearTopChQ :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ polyTM_slitGearTopQ (PolyTM.const encNat encGaussianRat gearCenterQ) PolyTM.gRatAdd)

private lemma polyTM_slitGearBotChQ : PolyTM encNat encGaussianRat slitGearBotChQ :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ polyTM_slitGearBotQ (PolyTM.const encNat encGaussianRat gearCenterQ) PolyTM.gRatAdd)

private lemma polyTM_tunedNormal (P : VPort.Prototype7) (j : Fin 7) :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat
      (fun p => VPort.tunedNormal P p.1 p.2 j) := by
  let nj := GaussianRat.ofIntPair (P.supports j).n
  by_cases h : j = P.desigIdx
  · refine PolyTM.of_eq (fun p => by simp [VPort.tunedNormal, h, nj])
      (PolyTM.comp₂ PolyTM.fst (PolyTM.const _ encGaussianRat nj) PolyTM.gRatMul)
  · refine PolyTM.of_eq (fun p => by simp [VPort.tunedNormal, h, nj])
      (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encGaussianRat nj) PolyTM.gRatMul)

private lemma polyTM_ratLineIntersect (b₁ b₂ : ℚ) :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat
      (fun p => VPort.ratLineIntersect p.1 p.2 b₁ b₂) := by
  have r1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  have r2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  have hd : PolyTM (encProd encGaussianRat encGaussianRat) encRat
      (fun p => p.1.re * p.2.im - p.1.im * p.2.re) :=
    PolyTM.comp₂ (PolyTM.comp₂ r1 i2 PolyTM.ratMul) (PolyTM.comp₂ i1 r2 PolyTM.ratMul) PolyTM.ratSub
  have hx : PolyTM (encProd encGaussianRat encGaussianRat) encRat
      (fun p => (b₁ * p.2.im - b₂ * p.1.im) / (p.1.re * p.2.im - p.1.im * p.2.re)) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp i2 (polyTM_ratMulC b₁))
        (PolyTM.comp i1 (polyTM_ratMulC b₂)) PolyTM.ratSub)
      hd PolyTM.ratDiv
  have hy : PolyTM (encProd encGaussianRat encGaussianRat) encRat
      (fun p => (p.1.re * b₂ - p.2.re * b₁) / (p.1.re * p.2.im - p.1.im * p.2.re)) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ r1 (PolyTM.const _ encRat b₂) PolyTM.ratMul)
        (PolyTM.comp₂ r2 (PolyTM.const _ encRat b₁) PolyTM.ratMul) PolyTM.ratSub)
      hd PolyTM.ratDiv
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hx hy polyTM_gRatMk)

private lemma polyTM_tunedVert (P : VPort.Prototype7) (k : Fin 7) :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat
      (fun p => VPort.tunedVert P p.1 p.2 k) := by
  have hu : PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat
      (fun p => VPort.tunedVertUnscaled P p.1 p.2 k) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp₂ (polyTM_tunedNormal P (VPort.prev7 k)) (polyTM_tunedNormal P k)
        (polyTM_ratLineIntersect (VPort.tunedRhs P (VPort.prev7 k)) (VPort.tunedRhs P k)))
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.comp (PolyTM.comp hu polyTM_gRatRe) (polyTM_ratDivC 10))
      (PolyTM.comp (PolyTM.comp hu polyTM_gRatIm) (polyTM_ratDivC 10))
      polyTM_gRatMk)

/-! ## Section 3: Frame Polygon (`rawFrame`) -/

private def encRawPoly (p : ℕ × List GaussianRat) : List Bool :=
  encNat p.1 ++ encList encGaussianRat p.2

private lemma polyTM_framePolyM : PolyTM encodePairedReturnWord encNat framePolyM := by
  have hK := polyTM_comp polyTM_gearRadiusNat polyTM_gearQuarterCount
  have h4K := PolyTM.comp₂ (PolyTM.const _ encNat 4) hK PolyTM.natMul
  have h := PolyTM.comp₂ h4K (PolyTM.const _ encNat 20) PolyTM.natAdd
  exact PolyTM.of_eq (fun W => by rw [framePolyM]) h

private lemma polyTM_rootOutUpVertQ (k : Fin 7) :
    PolyTM encodePairedReturnWord encGaussianRat (fun W => rootOutUpVertQ W k) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encodePairedReturnWord encGaussianRat rootApexQ)
      (PolyTM.comp₂
        (PolyTM.comp₂ (PolyTM.id encodePairedReturnWord) (PolyTM.const _ encNat 1) polyTM_tagRotQ)
        (PolyTM.const encodePairedReturnWord encGaussianRat 1)
        (polyTM_tunedVert VPort.protoOutUpper k))
      PolyTM.gRatAdd)

private lemma polyTM_rootOutDnVertQ (k : Fin 7) :
    PolyTM encodePairedReturnWord encGaussianRat (fun W => rootOutDnVertQ W k) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encodePairedReturnWord encGaussianRat rootApexQ)
      (PolyTM.comp₂
        (PolyTM.comp₂ (PolyTM.id encodePairedReturnWord) (PolyTM.const _ encNat 1) polyTM_tagRotQ)
        (PolyTM.const encodePairedReturnWord encGaussianRat 1)
        (polyTM_tunedVert VPort.protoOutLower k))
      PolyTM.gRatAdd)

private lemma polyTM_frameChamberList :
    PolyTM encodePairedReturnWord (encList encGaussianRat) frameChamberList := by
  have hTopYN : PolyTM encodePairedReturnWord encNat (fun W => (2 * W.n + 2) * heightNat W + 21) :=
    PolyTM.comp₂ (PolyTM.comp₂ polyTM_twoNPlusTwo polyTM_heightNat PolyTM.natMul)
      (PolyTM.const _ encNat 21) PolyTM.natAdd
  have hTopY : PolyTM encodePairedReturnWord encRat
      (fun W => (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ)) :=
    PolyTM.comp hTopYN polyTM_ratOfNat
  have hTopL : PolyTM encodePairedReturnWord encGaussianRat
      (fun W => ⟨-3210, (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ)⟩) :=
    PolyTM.comp₂ (PolyTM.const _ encRat (-3210)) hTopY polyTM_gRatMk
  have hTopR : PolyTM encodePairedReturnWord encGaussianRat
      (fun W => ⟨3210, (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ)⟩) :=
    PolyTM.comp₂ (PolyTM.const _ encRat 3210) hTopY polyTM_gRatMk
  let c := fun g : GaussianRat => PolyTM.const encodePairedReturnWord encGaussianRat g
  exact PolyTM.of_eq (fun _ => rfl) <|
    polyTM_listCons_of (c ⟨-3210, -41 / 2 + wSlitHalfQ⟩) <|
    polyTM_listCons_of hTopL <|
    polyTM_listCons_of hTopR <|
    polyTM_listCons_of (c ⟨3210, -21⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, -21⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, -7998 / 1000⟩) <|
    polyTM_listCons_of (polyTM_rootOutDnVertQ ⟨4, by omega⟩) <|
    polyTM_listCons_of (polyTM_rootOutDnVertQ ⟨5, by omega⟩) <|
    polyTM_listCons_of (polyTM_rootOutDnVertQ ⟨6, by omega⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, -2002 / 1000⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, 2002 / 1000⟩) <|
    polyTM_listCons_of (polyTM_rootOutUpVertQ ⟨1, by omega⟩) <|
    polyTM_listCons_of (polyTM_rootOutUpVertQ ⟨2, by omega⟩) <|
    polyTM_listCons_of (polyTM_rootOutUpVertQ ⟨3, by omega⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, 7998 / 1000⟩) <|
    polyTM_listCons_of (c ⟨-201202 / 100, 17978 / 1000⟩) <|
    polyTM_listCons_of (c ⟨-2012022 / 1000, 1798 / 100⟩) <|
    polyTM_listCons_of (c ⟨-2029978 / 1000, 1798 / 100⟩) <|
    polyTM_listCons_of (c ⟨-202998 / 100, 17978 / 1000⟩) <|
    polyTM_listCons_of (c ⟨-202998 / 100, -21⟩) <|
    polyTM_listCons_of (c ⟨-3210, -21⟩) <|
    polyTM_listSing_of (c ⟨-3210, -41 / 2 - wSlitHalfQ⟩)

private def frameVertAt (W : PairedReturnWord) (idx : ℕ) : GaussianRat :=
  let R := gearRadiusNat W
  let K := gearQuarterCount R
  if idx = 0 then slitGearBotChQ R
  else if idx < 4 * K then gearVertChQ R ((2 * K + idx) % (4 * K))
  else if idx = 4 * K then slitGearTopChQ R
  else (frameChamberList W).getD (idx - (4 * K + 1)) 0

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d = l[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private lemma frameVertAt_val_eq (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)) :
    frameVertAt W i.val = frameVertQ W i := by
  by_cases h0 : i.val = 0
  · unfold frameVertAt frameVertQ; dsimp only; rw [if_pos h0, if_pos h0]
  · by_cases h1 : i.val < 4 * gearQuarterCount (gearRadiusNat W)
    · unfold frameVertAt frameVertQ; dsimp only; rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1]
    · by_cases h2 : i.val = 4 * gearQuarterCount (gearRadiusNat W)
      · unfold frameVertAt frameVertQ; dsimp only; rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      · have hge : 4 * gearQuarterCount (gearRadiusNat W) + 1 ≤ i.val := by omega
        rw [frameVert_chamber_eq W i hge]
        unfold frameVertAt; dsimp only; rw [if_neg h0, if_neg h1, if_neg h2]
        unfold frameChamberVertsQ
        exact list_getD_eq_getElem (frameChamberList W) _ 0 _

private lemma frameVertAt_eq (W : PairedReturnWord) (idx : ℕ) (hidx : idx < framePolyM W + 3) :
    frameVertAt W idx = frameVertQ W (idx : ZMod (framePolyM W + 3)) := by
  have hval : ((idx : ZMod (framePolyM W + 3))).val = idx := by
    haveI : NeZero (framePolyM W + 3) := ⟨by omega⟩
    exact ZMod.val_natCast_of_lt hidx
  conv_lhs => rw [← hval]
  exact frameVertAt_val_eq W (idx : ZMod (framePolyM W + 3))

private lemma polyTM_frameVertAt :
    PolyTM (encProd encodePairedReturnWord encNat) encGaussianRat
      (fun p => frameVertAt p.1 p.2) := by
  have hR := polyTM_comp (PolyTM.fst (eb := encodePairedReturnWord) (ec := encNat)) polyTM_gearRadiusNat
  have hK := polyTM_comp hR polyTM_gearQuarterCount
  have h4K := PolyTM.comp₂ (PolyTM.const _ encNat 4) hK PolyTM.natMul
  have h2K := PolyTM.comp₂ (PolyTM.const _ encNat 2) hK PolyTM.natMul
  have hc0 := PolyTM.comp₂ (PolyTM.snd (eb := encodePairedReturnWord) (ec := encNat))
    (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ (PolyTM.snd (eb := encodePairedReturnWord) (ec := encNat))
    h4K PolyTM.natBlt
  have hc2 := PolyTM.comp₂ (PolyTM.snd (eb := encodePairedReturnWord) (ec := encNat))
    h4K PolyTM.natBeq
  have hb0 := polyTM_comp hR polyTM_slitGearBotChQ
  have hb1 := PolyTM.comp₂ hR
    (PolyTM.comp₂ (PolyTM.comp₂ h2K PolyTM.snd PolyTM.natAdd) h4K PolyTM.natMod)
    polyTM_gearVertChQ
  have hb2 := polyTM_comp hR polyTM_slitGearTopChQ
  have hb3 := PolyTM.comp₂
    (polyTM_comp (PolyTM.fst (eb := encodePairedReturnWord) (ec := encNat)) polyTM_frameChamberList)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp₂ h4K (PolyTM.const _ encNat 1) PolyTM.natAdd) PolyTM.natSub)
    (PolyTM.listGetD splitEncGaussianRat 0)
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 (PolyTM.ite hc2 hb2 hb3)))
  rw [frameVertAt]
  dsimp only
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 < 4 * gearQuarterCount (gearRadiusNat p.1)
    · simp [h0, h1]
    · by_cases h2 : p.2 = 4 * gearQuarterCount (gearRadiusNat p.1)
      · simp [h2]
      · simp [h0, h1, h2]

private def rawFrame (W : PairedReturnWord) : ℕ × List GaussianRat :=
  (framePolyM W, (List.range (framePolyM W + 3)).map (frameVertAt W))

private lemma polyTM_rawFrame : PolyTM encodePairedReturnWord encRawPoly rawFrame := by
  have hlen : PolyTM encodePairedReturnWord encNat (fun W => framePolyM W + 3) :=
    PolyTM.comp₂ polyTM_framePolyM (PolyTM.const _ encNat 3) PolyTM.natAdd
  let C : ℕ := 256 * 10 ^ 23 + 23
  let P : Polynomial ℕ := Polynomial.C C * Polynomial.X * Polynomial.X +
    Polynomial.C (2 * C) * Polynomial.X + Polynomial.C (2 * C)
  have hP : ∀ W : PairedReturnWord, framePolyM W + 3 ≤ P.eval (encodePairedReturnWord W).length := by
    intro W
    set L := (encodePairedReturnWord W).length
    have hL : W.n ≤ L := wordN_le_encLen W
    have h2 : 2 * W.n + 2 ≤ 2 * (L + 1) := by omega
    have hsq : (2 * W.n + 2) * (2 * W.n + 2) ≤ 4 * (L + 1) * (L + 1) := by
      calc (2 * W.n + 2) * (2 * W.n + 2)
          ≤ (2 * (L + 1)) * (2 * (L + 1)) := Nat.mul_le_mul h2 h2
        _ = 4 * (L + 1) * (L + 1) := by ring
    have hf : framePolyM W + 3 = 64 * 10 ^ 23 * ((2 * W.n + 2) * (2 * W.n + 2)) + 23 := by
      unfold framePolyM gearQuarterCount gearRadiusNat heightNat; ring
    rw [hf]
    simp only [P, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hrange : PolyTM encodePairedReturnWord (encList encNat) (fun W => List.range (framePolyM W + 3)) :=
    PolyTM.listRange hlen P hP
  have hverts := PolyTM.comp₂ (polyTM_id_fun encodePairedReturnWord) hrange
    (PolyTM.listMap (f := frameVertAt) splitEncNat polyTM_frameVertAt)
  have hc := PolyTM.concat polyTM_framePolyM hverts
  obtain ⟨m⟩ := hc
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  simpa only [encRawPoly, rawFrame] using m.outputsFun W

/-! ## Section 4: `CardSpec` Encoding and `cardVertAt` -/

private def encCardPortSpec (pt : CardPortSpec) : List Bool :=
  encGaussianRat pt.apex ++ encGaussianRat pt.a

private lemma splitEncCardPortSpec : HasPolySplitter encCardPortSpec :=
  HasPolySplitter.of_map (fun pt : CardPortSpec => (pt.apex, pt.a)) (fun _ => rfl)
    (splitEncGaussianRat.append splitEncGaussianRat)

private lemma polyTM_cardPortApex : PolyTM encCardPortSpec encGaussianRat CardPortSpec.apex := by
  have h := splitEncGaussianRat.fst_concat (eb := encGaussianRat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun pt => m.outputsFun (pt.apex, pt.a)⟩⟩

private lemma polyTM_cardPortA : PolyTM encCardPortSpec encGaussianRat CardPortSpec.a := by
  have h := splitEncGaussianRat.snd_concat (eb := encGaussianRat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun pt => m.outputsFun (pt.apex, pt.a)⟩⟩

private lemma polyTM_cardPortMk :
    PolyTM (encProd encGaussianRat encGaussianRat) encCardPortSpec
      (fun p => CardPortSpec.mk p.1 p.2) := by
  have h := PolyTM.concat (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat))
    (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

private def encCardSpec (S : CardSpec) : List Bool :=
  encGaussianRat S.g ++
  (encNat S.M ++
    (encBool S.isTerminal ++
      (encList encCardPortSpec S.inPorts ++
        (encList encCardPortSpec S.outPorts ++
          (encList encRat S.rightProbes ++
            (encRat S.rightProbeX ++
              encList encRat S.leftProbes))))))

private lemma polyTM_cardG : PolyTM encCardSpec encGaussianRat CardSpec.g := by
  let eb : CardSpec → List Bool := fun S =>
    encNat S.M ++ (encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
      (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
        (encRat S.rightProbeX ++ encList encRat S.leftProbes)))))
  obtain ⟨m⟩ := splitEncGaussianRat.fst_concat (eb := eb)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.g, S)⟩⟩

private lemma polyTM_cardR1 :
    PolyTM encCardSpec
      (fun S : CardSpec =>
        encNat S.M ++ (encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
          (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
            (encRat S.rightProbeX ++ encList encRat S.leftProbes))))))
      _root_.id := by
  let eb : CardSpec → List Bool := fun S =>
    encNat S.M ++ (encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
      (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
        (encRat S.rightProbeX ++ encList encRat S.leftProbes)))))
  obtain ⟨m⟩ := splitEncGaussianRat.snd_concat (eb := eb)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.g, S)⟩⟩

private lemma polyTM_cardM : PolyTM encCardSpec encNat CardSpec.M := by
  let eb : CardSpec → List Bool := fun S =>
    encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
      (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
        (encRat S.rightProbeX ++ encList encRat S.leftProbes))))
  obtain ⟨m⟩ := splitEncNat.fst_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR1 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.M, S)⟩⟩

private lemma polyTM_cardR2 :
    PolyTM encCardSpec
      (fun S : CardSpec =>
        encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
          (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
            (encRat S.rightProbeX ++ encList encRat S.leftProbes)))))
      _root_.id := by
  let eb : CardSpec → List Bool := fun S =>
    encBool S.isTerminal ++ (encList encCardPortSpec S.inPorts ++
      (encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
        (encRat S.rightProbeX ++ encList encRat S.leftProbes))))
  obtain ⟨m⟩ := splitEncNat.snd_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR1 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.M, S)⟩⟩

private lemma polyTM_cardIsTerminal : PolyTM encCardSpec encBool CardSpec.isTerminal := by
  let eb : CardSpec → List Bool := fun S =>
    encList encCardPortSpec S.inPorts ++ (encList encCardPortSpec S.outPorts ++
      (encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes)))
  obtain ⟨m⟩ := splitEncBool.fst_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR2 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.isTerminal, S)⟩⟩

private lemma polyTM_cardR3 :
    PolyTM encCardSpec
      (fun S : CardSpec =>
        encList encCardPortSpec S.inPorts ++ (encList encCardPortSpec S.outPorts ++
          (encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes))))
      _root_.id := by
  let eb : CardSpec → List Bool := fun S =>
    encList encCardPortSpec S.inPorts ++ (encList encCardPortSpec S.outPorts ++
      (encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes)))
  obtain ⟨m⟩ := splitEncBool.snd_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR2 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.isTerminal, S)⟩⟩

private lemma polyTM_cardInPorts :
    PolyTM encCardSpec (encList encCardPortSpec) CardSpec.inPorts := by
  let eb : CardSpec → List Bool := fun S =>
    encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
      (encRat S.rightProbeX ++ encList encRat S.leftProbes))
  obtain ⟨m⟩ := (splitEncList splitEncCardPortSpec).fst_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR3 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.inPorts, S)⟩⟩

private lemma polyTM_cardR4 :
    PolyTM encCardSpec
      (fun S : CardSpec =>
        encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
          (encRat S.rightProbeX ++ encList encRat S.leftProbes)))
      _root_.id := by
  let eb : CardSpec → List Bool := fun S =>
    encList encCardPortSpec S.outPorts ++ (encList encRat S.rightProbes ++
      (encRat S.rightProbeX ++ encList encRat S.leftProbes))
  obtain ⟨m⟩ := (splitEncList splitEncCardPortSpec).snd_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR3 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.inPorts, S)⟩⟩

private lemma polyTM_cardOutPorts :
    PolyTM encCardSpec (encList encCardPortSpec) CardSpec.outPorts := by
  let eb : CardSpec → List Bool := fun S =>
    encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes)
  obtain ⟨m⟩ := (splitEncList splitEncCardPortSpec).fst_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR4 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.outPorts, S)⟩⟩

private lemma polyTM_cardR5 :
    PolyTM encCardSpec
      (fun S : CardSpec =>
        encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes))
      _root_.id := by
  let eb : CardSpec → List Bool := fun S =>
    encList encRat S.rightProbes ++ (encRat S.rightProbeX ++ encList encRat S.leftProbes)
  obtain ⟨m⟩ := (splitEncList splitEncCardPortSpec).snd_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR4 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.outPorts, S)⟩⟩

private lemma polyTM_cardRightProbes :
    PolyTM encCardSpec (encList encRat) CardSpec.rightProbes := by
  let eb : CardSpec → List Bool := fun S => encRat S.rightProbeX ++ encList encRat S.leftProbes
  obtain ⟨m⟩ := (splitEncList splitEncRat).fst_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR5 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.rightProbes, S)⟩⟩

private lemma polyTM_cardR6 :
    PolyTM encCardSpec
      (fun S : CardSpec => encRat S.rightProbeX ++ encList encRat S.leftProbes)
      _root_.id := by
  let eb : CardSpec → List Bool := fun S => encRat S.rightProbeX ++ encList encRat S.leftProbes
  obtain ⟨m⟩ := (splitEncList splitEncRat).snd_concat (eb := eb)
  exact PolyTM.comp polyTM_cardR5 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.rightProbes, S)⟩⟩

private lemma polyTM_cardRightProbeX : PolyTM encCardSpec encRat CardSpec.rightProbeX := by
  obtain ⟨m⟩ := splitEncRat.fst_concat (eb := fun S : CardSpec => encList encRat S.leftProbes)
  exact PolyTM.comp polyTM_cardR6 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.rightProbeX, S)⟩⟩

private lemma polyTM_cardLeftProbes :
    PolyTM encCardSpec (encList encRat) CardSpec.leftProbes := by
  obtain ⟨m⟩ := splitEncRat.snd_concat (eb := fun S : CardSpec => encList encRat S.leftProbes)
  exact PolyTM.comp polyTM_cardR6 ⟨⟨m.toTM2ComputableAux, m.time, fun S => m.outputsFun (S.rightProbeX, S)⟩⟩

private lemma polyTM_mkCardSpec {α : Type} {ea : α → List Bool}
    {fg : α → GaussianRat} {fM : α → ℕ} {fTerm : α → Bool}
    {fIn fOut : α → List CardPortSpec} {fRP : α → List ℚ} {fRPX : α → ℚ} {fLP : α → List ℚ}
    (hg : PolyTM ea encGaussianRat fg)
    (hM : PolyTM ea encNat fM)
    (hTerm : PolyTM ea encBool fTerm)
    (hIn : PolyTM ea (encList encCardPortSpec) fIn)
    (hOut : PolyTM ea (encList encCardPortSpec) fOut)
    (hRP : PolyTM ea (encList encRat) fRP)
    (hRPX : PolyTM ea encRat fRPX)
    (hLP : PolyTM ea (encList encRat) fLP) :
    PolyTM ea encCardSpec (fun a =>
      ⟨fg a, fM a, fTerm a, fIn a, fOut a, fRP a, fRPX a, fLP a⟩) := by
  have hc := PolyTM.concat hg (PolyTM.concat hM (PolyTM.concat hTerm
    (PolyTM.concat hIn (PolyTM.concat hOut (PolyTM.concat hRP (PolyTM.concat hRPX hLP))))))
  obtain ⟨m⟩ := hc
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun a => m.outputsFun a⟩⟩

private lemma polyTM_gPt :
    PolyTM (encProd encGaussianRat (encProd encRat encRat)) encGaussianRat
      (fun p => gPt p.1 p.2.1 p.2.2) := by
  have hre := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encProd encRat encRat)) polyTM_gRatRe
  have him := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encProd encRat encRat)) polyTM_gRatIm
  have hu := PolyTM.fst_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encRat))
  have hv := PolyTM.snd_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encRat))
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ hu hre PolyTM.ratMul) (PolyTM.comp₂ hv him PolyTM.ratMul) PolyTM.ratSub)
      (PolyTM.comp₂ (PolyTM.comp₂ hu him PolyTM.ratMul) (PolyTM.comp₂ hv hre PolyTM.ratMul) PolyTM.ratAdd)
      polyTM_gRatMk)

private lemma polyTM_gPt_of {α : Type} {ea : α → List Bool}
    {fg : α → GaussianRat} {fu fv : α → ℚ}
    (hg : PolyTM ea encGaussianRat fg) (hu : PolyTM ea encRat fu) (hv : PolyTM ea encRat fv) :
    PolyTM ea encGaussianRat (fun a => gPt (fg a) (fu a) (fv a)) :=
  PolyTM.comp₂ hg (PolyTM.pair hu hv) polyTM_gPt

private lemma polyTM_gCoordU :
    PolyTM (encProd encGaussianRat encGaussianRat) encRat (fun p => gCoordU p.1 p.2) := by
  have r1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  have r2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.comp₂ r1 r2 PolyTM.ratMul) (PolyTM.comp₂ i1 i2 PolyTM.ratMul) PolyTM.ratAdd)

private lemma polyTM_gCoordV :
    PolyTM (encProd encGaussianRat encGaussianRat) encRat (fun p => gCoordV p.1 p.2) := by
  have r1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  have r2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatRe
  have i2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) polyTM_gRatIm
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp i1 PolyTM.ratNeg) r2 PolyTM.ratMul)
      (PolyTM.comp₂ r1 i2 PolyTM.ratMul) PolyTM.ratAdd)

private lemma polyTM_slabCenterQ : PolyTM encNat encGaussianRat slabCenterQ :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encNat encRat 0)
      (PolyTM.comp (PolyTM.comp (polyTM_natMulC 4000) (polyTM_natAddC 2000)) polyTM_ratOfNat)
      polyTM_gRatMk)

private lemma polyTM_slabU :
    PolyTM (encProd encGaussianRat encNat) encRat (fun p => slabU p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd polyTM_slabCenterQ) polyTM_gCoordU)

private lemma polyTM_slabV :
    PolyTM (encProd encGaussianRat encNat) encRat (fun p => slabV p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd polyTM_slabCenterQ) polyTM_gCoordV)

private lemma polyTM_uR_ev :
    PolyTM (encProd encGaussianRat encNat) encRat (fun p => uR_ev p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp polyTM_slabU (polyTM_ratAddC (300198 / 100)))

private lemma polyTM_uL_ev :
    PolyTM (encProd encGaussianRat encNat) encRat (fun p => uL_ev p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp polyTM_slabU (polyTM_ratSubC (300198 / 100)))

private lemma polyTM_vBot0 : PolyTM encGaussianRat encRat vBot0 :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp
      (PolyTM.comp₂ (PolyTM.id encGaussianRat) (PolyTM.const _ encNat 0) polyTM_slabV)
      (polyTM_ratSubC (193198 / 100)))

private lemma polyTM_vTopEv :
    PolyTM (encProd encGaussianRat encNat) encRat (fun p => vTopEv p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp polyTM_slabV (polyTM_ratAddC 2050))

private lemma polyTM_vTopLast : PolyTM encCardSpec encRat vTopLast :=
  PolyTM.of_eq (fun S => by unfold vTopLast; cases S.isTerminal <;> rfl)
    (PolyTM.comp₂
      (PolyTM.comp₂ polyTM_cardG
        (PolyTM.comp (PolyTM.comp polyTM_cardM (polyTM_natMulC 2)) (polyTM_natSubC 1))
        polyTM_slabV)
      (PolyTM.ite polyTM_cardIsTerminal
        (PolyTM.const encCardSpec encRat (201798 / 100))
        (PolyTM.const encCardSpec encRat (197798 / 100)))
      PolyTM.ratAdd)

private lemma polyTM_vBotTop : PolyTM encCardSpec encRat vBotTop :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp
      (PolyTM.comp₂ polyTM_cardG
        (PolyTM.comp (PolyTM.comp polyTM_cardM (polyTM_natMulC 2)) (polyTM_natSubC 1))
        polyTM_slabV)
      (polyTM_ratSubC 2050))

private lemma polyTM_spineBR : PolyTM encGaussianRat encGaussianRat spineBR := by
  have hnum := PolyTM.comp₂ (PolyTM.const encGaussianRat encRat 2050)
    (PolyTM.comp polyTM_gRatIm (polyTM_ratMulC 3001)) PolyTM.ratAdd
  have hdiv := PolyTM.comp₂ hnum polyTM_gRatRe PolyTM.ratDiv
  have hy := PolyTM.comp₂ (PolyTM.const encGaussianRat encRat 2000) hdiv PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encGaussianRat encRat 3001) hy polyTM_gRatMk)

private lemma polyTM_spineBL : PolyTM encGaussianRat encGaussianRat spineBL := by
  have hnum := PolyTM.comp₂ (PolyTM.const encGaussianRat encRat 2050)
    (PolyTM.comp polyTM_gRatIm (polyTM_ratMulC 3001)) PolyTM.ratSub
  have hdiv := PolyTM.comp₂ hnum polyTM_gRatRe PolyTM.ratDiv
  have hy := PolyTM.comp₂ (PolyTM.const encGaussianRat encRat 2000) hdiv PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encGaussianRat encRat (-3001)) hy polyTM_gRatMk)

private lemma polyTM_spineTR : PolyTM encCardSpec encGaussianRat spineTR := by
  have hMq := PolyTM.comp polyTM_cardM polyTM_ratOfNat
  have h2Mm1 := PolyTM.comp (PolyTM.comp hMq (polyTM_ratMulC 2)) (polyTM_ratSubC 1)
  have hbase := PolyTM.comp (PolyTM.comp h2Mm1 (polyTM_ratMulC 4000)) (polyTM_ratAddC 2000)
  have hre := PolyTM.comp polyTM_cardG polyTM_gRatRe
  have him := PolyTM.comp polyTM_cardG polyTM_gRatIm
  have hnum := PolyTM.comp₂ (PolyTM.const encCardSpec encRat (-2050))
    (PolyTM.comp him (polyTM_ratMulC 3001)) PolyTM.ratAdd
  have hdiv := PolyTM.comp₂ hnum hre PolyTM.ratDiv
  have hy := PolyTM.comp₂ hbase hdiv PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encCardSpec encRat 3001) hy polyTM_gRatMk)

private lemma polyTM_spineTL : PolyTM encCardSpec encGaussianRat spineTL := by
  have hMq := PolyTM.comp polyTM_cardM polyTM_ratOfNat
  have h2Mm1 := PolyTM.comp (PolyTM.comp hMq (polyTM_ratMulC 2)) (polyTM_ratSubC 1)
  have hbase := PolyTM.comp (PolyTM.comp h2Mm1 (polyTM_ratMulC 4000)) (polyTM_ratAddC 2000)
  have hre := PolyTM.comp polyTM_cardG polyTM_gRatRe
  have him := PolyTM.comp polyTM_cardG polyTM_gRatIm
  have hnum := PolyTM.comp₂ (PolyTM.const encCardSpec encRat (-2050))
    (PolyTM.comp him (polyTM_ratMulC 3001)) PolyTM.ratSub
  have hdiv := PolyTM.comp₂ hnum hre PolyTM.ratDiv
  have hy := PolyTM.comp₂ hbase hdiv PolyTM.ratAdd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encCardSpec encRat (-3001)) hy polyTM_gRatMk)

private def rightProbeVertList (g : GaussianRat) (tipX h : ℚ) : List GaussianRat :=
  let uTip := gCoordU g ⟨tipX, h⟩
  let vTip := gCoordV g ⟨tipX, h⟩
  [gPt g (uR_ev g 0) (vTip - 2),
   gPt g (uTip - 1) (vTip - 2),
   ⟨tipX, h⟩,
   gPt g (uTip - 1) (vTip + 2),
   gPt g (uR_ev g 0) (vTip + 2)]

private lemma rightProbeVertList_getD (g : GaussianRat) (tipX h : ℚ) (sub : Fin 5) :
    (rightProbeVertList g tipX h).getD sub.1 0 = rightProbeVertQ g tipX h sub := by
  fin_cases sub <;> rfl

private lemma polyTM_rightProbeVertList :
    PolyTM (encProd encGaussianRat (encProd encRat encRat)) (encList encGaussianRat)
      (fun p => rightProbeVertList p.1 p.2.1 p.2.2) := by
  have hg : PolyTM (encProd encGaussianRat (encProd encRat encRat)) encGaussianRat Prod.fst := PolyTM.fst
  have htip : PolyTM (encProd encGaussianRat (encProd encRat encRat)) encGaussianRat
      (fun p => ⟨p.2.1, p.2.2⟩) :=
    PolyTM.comp PolyTM.snd polyTM_gRatMk
  have huTip := PolyTM.comp₂ hg htip polyTM_gCoordU
  have hvTip := PolyTM.comp₂ hg htip polyTM_gCoordV
  have huR0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_uR_ev
  exact PolyTM.of_eq (fun _ => rfl) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR0 (PolyTM.comp hvTip (polyTM_ratSubC 2))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huTip (polyTM_ratSubC 1)) (PolyTM.comp hvTip (polyTM_ratSubC 2))) <|
    polyTM_listCons_of htip <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huTip (polyTM_ratSubC 1)) (PolyTM.comp hvTip (polyTM_ratAddC 2))) <|
    polyTM_listSing_of (polyTM_gPt_of hg huR0 (PolyTM.comp hvTip (polyTM_ratAddC 2)))

private def leftProbeVertList (g : GaussianRat) (h : ℚ) : List GaussianRat :=
  let uTip := gCoordU g ⟨-3211, h⟩
  let vTip := gCoordV g ⟨-3211, h⟩
  [gPt g (uL_ev g 0) (vTip + 2),
   gPt g (uTip + 1) (vTip + 2),
   ⟨-3211, h⟩,
   gPt g (uTip + 1) (vTip - 2),
   gPt g (uL_ev g 0) (vTip - 2)]

private lemma leftProbeVertList_getD (g : GaussianRat) (h : ℚ) (sub : Fin 5) :
    (leftProbeVertList g h).getD sub.1 0 = leftProbeVertQ g h sub := by
  fin_cases sub <;> rfl

private lemma polyTM_leftProbeVertList :
    PolyTM (encProd encGaussianRat encRat) (encList encGaussianRat)
      (fun p => leftProbeVertList p.1 p.2) := by
  have hg : PolyTM (encProd encGaussianRat encRat) encGaussianRat Prod.fst := PolyTM.fst
  have htip : PolyTM (encProd encGaussianRat encRat) encGaussianRat (fun p => ⟨-3211, p.2⟩) :=
    PolyTM.comp₂ (PolyTM.const _ encRat (-3211)) PolyTM.snd polyTM_gRatMk
  have huTip := PolyTM.comp₂ hg htip polyTM_gCoordU
  have hvTip := PolyTM.comp₂ hg htip polyTM_gCoordV
  have huL0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_uL_ev
  exact PolyTM.of_eq (fun _ => rfl) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL0 (PolyTM.comp hvTip (polyTM_ratAddC 2))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huTip (polyTM_ratAddC 1)) (PolyTM.comp hvTip (polyTM_ratAddC 2))) <|
    polyTM_listCons_of htip <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huTip (polyTM_ratAddC 1)) (PolyTM.comp hvTip (polyTM_ratSubC 2))) <|
    polyTM_listSing_of (polyTM_gPt_of hg huL0 (PolyTM.comp hvTip (polyTM_ratSubC 2)))

private def outPortVertList (g : GaussianRat) (vTop : ℚ) (pt : CardPortSpec) : List GaussianRat :=
  let up := gCoordU g pt.apex
  let vp := gCoordV g pt.apex
  let uR := up - 1202 / 100
  let uL := up - 2998 / 100
  [gPt g uR vTop,
   gPt g uR (vp - 7998 / 1000),
   pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨4, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨5, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨6, by omega⟩,
   gPt g uR (vp - 2002 / 1000),
   gPt g uR (vp + 2002 / 1000),
   pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨1, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨3, by omega⟩,
   gPt g uR (vp + 7998 / 1000),
   gPt g uR (vp + 17978 / 1000),
   gPt g (uR - 2 / 1000) (vp + 1798 / 100),
   gPt g (uL + 2 / 1000) (vp + 1798 / 100),
   gPt g uL (vp + 17978 / 1000),
   gPt g uL vTop]

private lemma outPortVertList_getD (g : GaussianRat) (vTop : ℚ) (pt : CardPortSpec) (sub : Fin 16) :
    (outPortVertList g vTop pt).getD sub.1 0 = outPortVertQ g vTop pt sub := by
  fin_cases sub <;> rfl

private lemma polyTM_outPortVertList :
    PolyTM (encProd encGaussianRat (encProd encRat encCardPortSpec)) (encList encGaussianRat)
      (fun p => outPortVertList p.1 p.2.1 p.2.2) := by
  have hg : PolyTM (encProd encGaussianRat (encProd encRat encCardPortSpec)) encGaussianRat Prod.fst :=
    PolyTM.fst
  have hvTop := PolyTM.fst_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encCardPortSpec))
  have hpt := PolyTM.snd_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encCardPortSpec))
  have hapex := PolyTM.comp hpt polyTM_cardPortApex
  have ha := PolyTM.comp hpt polyTM_cardPortA
  have hup := PolyTM.comp₂ hg hapex polyTM_gCoordU
  have hvp := PolyTM.comp₂ hg hapex polyTM_gCoordV
  have huR := PolyTM.comp hup (polyTM_ratSubC (1202 / 100))
  have huL := PolyTM.comp hup (polyTM_ratSubC (2998 / 100))
  have htDn (k : Fin 7) := PolyTM.comp₂ hapex (PolyTM.comp₂ ha hg (polyTM_tunedVert VPort.protoOutLower k)) PolyTM.gRatAdd
  have htUp (k : Fin 7) := PolyTM.comp₂ hapex (PolyTM.comp₂ ha hg (polyTM_tunedVert VPort.protoOutUpper k)) PolyTM.gRatAdd
  exact PolyTM.of_eq (fun _ => rfl) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR hvTop) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratSubC (7998 / 1000)))) <|
    polyTM_listCons_of (htDn ⟨4, by omega⟩) <|
    polyTM_listCons_of (htDn ⟨5, by omega⟩) <|
    polyTM_listCons_of (htDn ⟨6, by omega⟩) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratSubC (2002 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratAddC (2002 / 1000)))) <|
    polyTM_listCons_of (htUp ⟨1, by omega⟩) <|
    polyTM_listCons_of (htUp ⟨2, by omega⟩) <|
    polyTM_listCons_of (htUp ⟨3, by omega⟩) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratAddC (7998 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratAddC (17978 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huR (polyTM_ratSubC (2 / 1000))) (PolyTM.comp hvp (polyTM_ratAddC (1798 / 100)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huL (polyTM_ratAddC (2 / 1000))) (PolyTM.comp hvp (polyTM_ratAddC (1798 / 100)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratAddC (17978 / 1000)))) <|
    polyTM_listSing_of (polyTM_gPt_of hg huL hvTop)

private def inPortVertList (g : GaussianRat) (vBot : ℚ) (pt : CardPortSpec) : List GaussianRat :=
  let up := gCoordU g pt.apex
  let vp := gCoordV g pt.apex
  let uL := up + 2 / 100
  let uR := up + 2998 / 100
  [gPt g uL vBot,
   gPt g uL (vp + 8998 / 1000),
   pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨5, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨6, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨0, by omega⟩,
   gPt g uL (vp + 3002 / 1000),
   gPt g uL (vp - 3002 / 1000),
   pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨0, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨1, by omega⟩,
   pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨2, by omega⟩,
   gPt g uL (vp - 8998 / 1000),
   gPt g uL (vp - 19978 / 1000),
   gPt g (uL + 2 / 1000) (vp - 1998 / 100),
   gPt g (uR - 2 / 1000) (vp - 1998 / 100),
   gPt g uR (vp - 19978 / 1000),
   gPt g uR vBot]

private lemma inPortVertList_getD (g : GaussianRat) (vBot : ℚ) (pt : CardPortSpec) (sub : Fin 16) :
    (inPortVertList g vBot pt).getD sub.1 0 = inPortVertQ g vBot pt sub := by
  fin_cases sub <;> rfl

private lemma polyTM_inPortVertList :
    PolyTM (encProd encGaussianRat (encProd encRat encCardPortSpec)) (encList encGaussianRat)
      (fun p => inPortVertList p.1 p.2.1 p.2.2) := by
  have hg : PolyTM (encProd encGaussianRat (encProd encRat encCardPortSpec)) encGaussianRat Prod.fst :=
    PolyTM.fst
  have hvBot := PolyTM.fst_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encCardPortSpec))
  have hpt := PolyTM.snd_of (PolyTM.snd (eb := encGaussianRat) (ec := encProd encRat encCardPortSpec))
  have hapex := PolyTM.comp hpt polyTM_cardPortApex
  have ha := PolyTM.comp hpt polyTM_cardPortA
  have hup := PolyTM.comp₂ hg hapex polyTM_gCoordU
  have hvp := PolyTM.comp₂ hg hapex polyTM_gCoordV
  have huL := PolyTM.comp hup (polyTM_ratAddC (2 / 100))
  have huR := PolyTM.comp hup (polyTM_ratAddC (2998 / 100))
  have htUp (k : Fin 7) := PolyTM.comp₂ hapex (PolyTM.comp₂ ha hg (polyTM_tunedVert VPort.protoInUpper k)) PolyTM.gRatAdd
  have htDn (k : Fin 7) := PolyTM.comp₂ hapex (PolyTM.comp₂ ha hg (polyTM_tunedVert VPort.protoInLower k)) PolyTM.gRatAdd
  exact PolyTM.of_eq (fun _ => rfl) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL hvBot) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratAddC (8998 / 1000)))) <|
    polyTM_listCons_of (htUp ⟨5, by omega⟩) <|
    polyTM_listCons_of (htUp ⟨6, by omega⟩) <|
    polyTM_listCons_of (htUp ⟨0, by omega⟩) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratAddC (3002 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratSubC (3002 / 1000)))) <|
    polyTM_listCons_of (htDn ⟨0, by omega⟩) <|
    polyTM_listCons_of (htDn ⟨1, by omega⟩) <|
    polyTM_listCons_of (htDn ⟨2, by omega⟩) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratSubC (8998 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huL (PolyTM.comp hvp (polyTM_ratSubC (19978 / 1000)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huL (polyTM_ratAddC (2 / 1000))) (PolyTM.comp hvp (polyTM_ratSubC (1998 / 100)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg (PolyTM.comp huR (polyTM_ratSubC (2 / 1000))) (PolyTM.comp hvp (polyTM_ratSubC (1998 / 100)))) <|
    polyTM_listCons_of (polyTM_gPt_of hg huR (PolyTM.comp hvp (polyTM_ratSubC (19978 / 1000)))) <|
    polyTM_listSing_of (polyTM_gPt_of hg huR hvBot)

private lemma polyTM_cardB0 : PolyTM encCardSpec encNat cardB0 := by
  have hlen := polyTM_comp polyTM_cardRightProbes (PolyTM.listLen splitEncRat)
  have h5 := PolyTM.comp₂ (PolyTM.const _ encNat 5) hlen PolyTM.natMul
  exact PolyTM.of_eq (fun S => by rw [cardB0])
    (PolyTM.comp₂ (PolyTM.const _ encNat 5) h5 PolyTM.natAdd)

private lemma polyTM_cardB1 : PolyTM encCardSpec encNat cardB1 :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.const encCardSpec encNat 3)

private lemma polyTM_cardB2 : PolyTM encCardSpec encNat cardB2 := by
  have hlen := polyTM_comp polyTM_cardOutPorts (PolyTM.listLen splitEncCardPortSpec)
  have h16 := PolyTM.comp₂ (PolyTM.const _ encNat 16) hlen PolyTM.natMul
  exact PolyTM.of_eq (fun S => by rw [cardB2])
    (PolyTM.comp₂ (PolyTM.const _ encNat 4) h16 PolyTM.natAdd)

private lemma polyTM_cardB3 : PolyTM encCardSpec encNat cardB3 :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.const encCardSpec encNat 3)

private lemma polyTM_cardB4 : PolyTM encCardSpec encNat cardB4 := by
  have hlen := polyTM_comp polyTM_cardLeftProbes (PolyTM.listLen splitEncRat)
  have h5 := PolyTM.comp₂ (PolyTM.const _ encNat 5) hlen PolyTM.natMul
  exact PolyTM.of_eq (fun S => by rw [cardB4])
    (PolyTM.comp₂ (PolyTM.const _ encNat 5) h5 PolyTM.natAdd)

private lemma polyTM_cardB5 : PolyTM encCardSpec encNat cardB5 := by
  have hlen := polyTM_comp polyTM_cardInPorts (PolyTM.listLen splitEncCardPortSpec)
  exact PolyTM.of_eq (fun S => by rw [cardB5])
    (PolyTM.comp₂ (PolyTM.const _ encNat 16) hlen PolyTM.natMul)

private lemma polyTM_cardVertCount : PolyTM encCardSpec encNat cardVertCount := by
  have h01 := PolyTM.comp₂ polyTM_cardB0 polyTM_cardB1 PolyTM.natAdd
  have h02 := PolyTM.comp₂ h01 polyTM_cardB2 PolyTM.natAdd
  have h03 := PolyTM.comp₂ h02 polyTM_cardB3 PolyTM.natAdd
  have h04 := PolyTM.comp₂ h03 polyTM_cardB4 PolyTM.natAdd
  have h05 := PolyTM.comp₂ h04 polyTM_cardB5 PolyTM.natAdd
  exact PolyTM.of_eq (fun S => by rw [cardVertCount]) h05

private lemma polyTM_cardPolyM : PolyTM encCardSpec encNat cardPolyM :=
  PolyTM.of_eq (fun S => by rw [cardPolyM])
    (PolyTM.comp₂ polyTM_cardVertCount (PolyTM.const _ encNat 3) PolyTM.natSub)

private def dummyPort : CardPortSpec := ⟨0, 0⟩

private def cardVertBlock0 (S : CardSpec) (idx : ℕ) : GaussianRat :=
  let g := S.g
  if idx = 0 then gPt g (uR_ev g 0 - 2 / 1000) (vBot0 g)
  else if idx = 1 then gPt g (uR_ev g 0) (vBot0 g + 2 / 1000)
  else if idx < 2 + 5 * S.rightProbes.length then
    let k := idx - 2
    let h := S.rightProbes.getD (k / 5) 0
    (rightProbeVertList g S.rightProbeX h).getD (k % 5) 0
  else if idx = 2 + 5 * S.rightProbes.length then gPt g (uR_ev g 0) (vTopEv g 0 - 2 / 1000)
  else if idx = 3 + 5 * S.rightProbes.length then gPt g (uR_ev g 0 - 2 / 1000) (vTopEv g 0)
  else spineBR g

private def cardVertBlock1 (S : CardSpec) (k : ℕ) : GaussianRat :=
  let g := S.g
  if k = 0 then spineTR S
  else if k = 1 then gPt g (uR_ev g (2 * S.M - 1) - 2 / 1000) (vBotTop S)
  else gPt g (uR_ev g (2 * S.M - 1)) (vBotTop S + 2 / 1000)

private def cardVertBlock2 (S : CardSpec) (k : ℕ) : GaussianRat :=
  let g := S.g
  let vt := vTopLast S
  if k = 0 then gPt g (uR_ev g (2 * S.M - 1)) (vt - 2 / 1000)
  else if k = 1 then gPt g (uR_ev g (2 * S.M - 1) - 2 / 1000) vt
  else if k < 2 + 16 * S.outPorts.length then
    let j := k - 2
    let pt := S.outPorts.getD (j / 16) dummyPort
    (outPortVertList g vt pt).getD (j % 16) 0
  else if k = 2 + 16 * S.outPorts.length then gPt g (uL_ev g (2 * S.M - 1) + 2 / 1000) vt
  else gPt g (uL_ev g (2 * S.M - 1)) (vt - 2 / 1000)

private def cardVertBlock3 (S : CardSpec) (k : ℕ) : GaussianRat :=
  let g := S.g
  if k = 0 then gPt g (uL_ev g (2 * S.M - 1)) (vBotTop S + 2 / 1000)
  else if k = 1 then gPt g (uL_ev g (2 * S.M - 1) + 2 / 1000) (vBotTop S)
  else spineTL S

private def cardVertBlock4 (S : CardSpec) (k : ℕ) : GaussianRat :=
  let g := S.g
  if k = 0 then spineBL g
  else if k = 1 then gPt g (uL_ev g 0 + 2 / 1000) (vTopEv g 0)
  else if k = 2 then gPt g (uL_ev g 0) (vTopEv g 0 - 2 / 1000)
  else if k < 3 + 5 * S.leftProbes.length then
    let j := k - 3
    let h := S.leftProbes.getD (j / 5) 0
    (leftProbeVertList g h).getD (j % 5) 0
  else if k = 3 + 5 * S.leftProbes.length then gPt g (uL_ev g 0) (vBot0 g + 2 / 1000)
  else gPt g (uL_ev g 0 + 2 / 1000) (vBot0 g)

private def cardVertBlock5 (S : CardSpec) (k : ℕ) : GaussianRat :=
  let pt := S.inPorts.getD (k / 16) dummyPort
  (inPortVertList S.g (vBot0 S.g) pt).getD (k % 16) 0

private def cardVertAt (S : CardSpec) (idx : ℕ) : GaussianRat :=
  let b0 := cardB0 S
  let b1 := b0 + cardB1 S
  let b2 := b1 + cardB2 S
  let b3 := b2 + cardB3 S
  let b4 := b3 + cardB4 S
  if idx < b0 then cardVertBlock0 S idx
  else if idx < b1 then cardVertBlock1 S (idx - b0)
  else if idx < b2 then cardVertBlock2 S (idx - b1)
  else if idx < b3 then cardVertBlock3 S (idx - b2)
  else if idx < b4 then cardVertBlock4 S (idx - b3)
  else cardVertBlock5 S (idx - b4)

private lemma polyTM_cardVertBlock0 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock0 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hidx : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have huR0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_uR_ev
  have hvB0 := polyTM_comp hg polyTM_vBot0
  have hvT0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_vTopEv
  have hrp := polyTM_comp hS polyTM_cardRightProbes
  have hrpX := polyTM_comp hS polyTM_cardRightProbeX
  have hrpLen := polyTM_comp hrp (PolyTM.listLen splitEncRat)
  have h5rp := PolyTM.comp₂ (PolyTM.const _ encNat 5) hrpLen PolyTM.natMul
  have h2_5rp := PolyTM.comp₂ (PolyTM.const _ encNat 2) h5rp PolyTM.natAdd
  have h3_5rp := PolyTM.comp₂ (PolyTM.const _ encNat 3) h5rp PolyTM.natAdd
  have hc0 := PolyTM.comp₂ hidx (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ hidx (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hc2 := PolyTM.comp₂ hidx h2_5rp PolyTM.natBlt
  have hc3 := PolyTM.comp₂ hidx h2_5rp PolyTM.natBeq
  have hc4 := PolyTM.comp₂ hidx h3_5rp PolyTM.natBeq
  have hb0 := polyTM_gPt_of hg (polyTM_comp huR0 (polyTM_ratSubC (2 / 1000))) hvB0
  have hb1 := polyTM_gPt_of hg huR0 (polyTM_comp hvB0 (polyTM_ratAddC (2 / 1000)))
  have hk := PolyTM.comp₂ hidx (PolyTM.const _ encNat 2) PolyTM.natSub
  have hh := PolyTM.comp₂ hrp (polyTM_comp hk (polyTM_natDivC 5)) (PolyTM.listGetD splitEncRat 0)
  have hb2 := PolyTM.comp₂
    (PolyTM.comp₂ hg (PolyTM.pair hrpX hh) polyTM_rightProbeVertList)
    (polyTM_comp hk (polyTM_natModC 5))
    (PolyTM.listGetD splitEncGaussianRat 0)
  have hb3 := polyTM_gPt_of hg huR0 (polyTM_comp hvT0 (polyTM_ratSubC (2 / 1000)))
  have hb4 := polyTM_gPt_of hg (polyTM_comp huR0 (polyTM_ratSubC (2 / 1000))) hvT0
  have hb5 := polyTM_comp hg polyTM_spineBR
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 (PolyTM.ite hc2 hb2 (PolyTM.ite hc3 hb3 (PolyTM.ite hc4 hb4 hb5)))))
  rw [cardVertBlock0]
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 = 1
    · simp [h1]
    · by_cases h2 : p.2 < 2 + 5 * p.1.rightProbes.length
      · simp [h0, h1, h2]
      · by_cases h3 : p.2 = 2 + 5 * p.1.rightProbes.length
        · simp [h3]
        · by_cases h4 : p.2 = 3 + 5 * p.1.rightProbes.length
          · simp [h4]
          · simp [h0, h1, h2, h3, h4]

private lemma polyTM_cardVertBlock1 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock1 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have hM := polyTM_comp hS polyTM_cardM
  have h2Mm1 := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hM PolyTM.natMul)
    (PolyTM.const _ encNat 1) PolyTM.natSub
  have huR := PolyTM.comp₂ hg h2Mm1 polyTM_uR_ev
  have hvB := polyTM_comp hS polyTM_vBotTop
  have hc0 := PolyTM.comp₂ hk (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ hk (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hb0 := polyTM_comp hS polyTM_spineTR
  have hb1 := polyTM_gPt_of hg (polyTM_comp huR (polyTM_ratSubC (2 / 1000))) hvB
  have hb2 := polyTM_gPt_of hg huR (polyTM_comp hvB (polyTM_ratAddC (2 / 1000)))
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 hb2))
  rw [cardVertBlock1]
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 = 1
    · simp [h1]
    · simp [h0, h1]

private lemma polyTM_cardVertBlock2 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock2 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have hM := polyTM_comp hS polyTM_cardM
  have h2Mm1 := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hM PolyTM.natMul)
    (PolyTM.const _ encNat 1) PolyTM.natSub
  have hvt := polyTM_comp hS polyTM_vTopLast
  have huR := PolyTM.comp₂ hg h2Mm1 polyTM_uR_ev
  have huL := PolyTM.comp₂ hg h2Mm1 polyTM_uL_ev
  have hop := polyTM_comp hS polyTM_cardOutPorts
  have hopLen := polyTM_comp hop (PolyTM.listLen splitEncCardPortSpec)
  have h2_16op := PolyTM.comp₂ (PolyTM.const _ encNat 2)
    (PolyTM.comp₂ (PolyTM.const _ encNat 16) hopLen PolyTM.natMul) PolyTM.natAdd
  have hc0 := PolyTM.comp₂ hk (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ hk (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hc2 := PolyTM.comp₂ hk h2_16op PolyTM.natBlt
  have hc3 := PolyTM.comp₂ hk h2_16op PolyTM.natBeq
  have hb0 := polyTM_gPt_of hg huR (polyTM_comp hvt (polyTM_ratSubC (2 / 1000)))
  have hb1 := polyTM_gPt_of hg (polyTM_comp huR (polyTM_ratSubC (2 / 1000))) hvt
  have hj := PolyTM.comp₂ hk (PolyTM.const _ encNat 2) PolyTM.natSub
  have hpt := PolyTM.comp₂ hop (polyTM_comp hj (polyTM_natDivC 16))
    (PolyTM.listGetD splitEncCardPortSpec dummyPort)
  have hb2 := PolyTM.comp₂
    (PolyTM.comp₂ hg (PolyTM.pair hvt hpt) polyTM_outPortVertList)
    (polyTM_comp hj (polyTM_natModC 16))
    (PolyTM.listGetD splitEncGaussianRat 0)
  have hb3 := polyTM_gPt_of hg (polyTM_comp huL (polyTM_ratAddC (2 / 1000))) hvt
  have hb4 := polyTM_gPt_of hg huL (polyTM_comp hvt (polyTM_ratSubC (2 / 1000)))
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 (PolyTM.ite hc2 hb2 (PolyTM.ite hc3 hb3 hb4))))
  rw [cardVertBlock2]
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 = 1
    · simp [h1]
    · by_cases h2 : p.2 < 2 + 16 * p.1.outPorts.length
      · simp [h0, h1, h2]
      · by_cases h3 : p.2 = 2 + 16 * p.1.outPorts.length
        · simp [h3]
        · simp [h0, h1, h2, h3]

private lemma polyTM_cardVertBlock3 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock3 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have hM := polyTM_comp hS polyTM_cardM
  have h2Mm1 := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hM PolyTM.natMul)
    (PolyTM.const _ encNat 1) PolyTM.natSub
  have huL := PolyTM.comp₂ hg h2Mm1 polyTM_uL_ev
  have hvB := polyTM_comp hS polyTM_vBotTop
  have hc0 := PolyTM.comp₂ hk (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ hk (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hb0 := polyTM_gPt_of hg huL (polyTM_comp hvB (polyTM_ratAddC (2 / 1000)))
  have hb1 := polyTM_gPt_of hg (polyTM_comp huL (polyTM_ratAddC (2 / 1000))) hvB
  have hb2 := polyTM_comp hS polyTM_spineTL
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 hb2))
  rw [cardVertBlock3]
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 = 1
    · simp [h1]
    · simp [h0, h1]

private lemma polyTM_cardVertBlock4 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock4 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have huL0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_uL_ev
  have hvT0 := PolyTM.comp₂ hg (PolyTM.const _ encNat 0) polyTM_vTopEv
  have hvB0 := polyTM_comp hg polyTM_vBot0
  have hlp := polyTM_comp hS polyTM_cardLeftProbes
  have hlpLen := polyTM_comp hlp (PolyTM.listLen splitEncRat)
  have h3_5lp := PolyTM.comp₂ (PolyTM.const _ encNat 3)
    (PolyTM.comp₂ (PolyTM.const _ encNat 5) hlpLen PolyTM.natMul) PolyTM.natAdd
  have hc0 := PolyTM.comp₂ hk (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hc1 := PolyTM.comp₂ hk (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hc2 := PolyTM.comp₂ hk (PolyTM.const _ encNat 2) PolyTM.natBeq
  have hc3 := PolyTM.comp₂ hk h3_5lp PolyTM.natBlt
  have hc4 := PolyTM.comp₂ hk h3_5lp PolyTM.natBeq
  have hb0 := polyTM_comp hg polyTM_spineBL
  have hb1 := polyTM_gPt_of hg (polyTM_comp huL0 (polyTM_ratAddC (2 / 1000))) hvT0
  have hb2 := polyTM_gPt_of hg huL0 (polyTM_comp hvT0 (polyTM_ratSubC (2 / 1000)))
  have hj := PolyTM.comp₂ hk (PolyTM.const _ encNat 3) PolyTM.natSub
  have hh := PolyTM.comp₂ hlp (polyTM_comp hj (polyTM_natDivC 5)) (PolyTM.listGetD splitEncRat 0)
  have hb3 := PolyTM.comp₂
    (PolyTM.comp₂ hg hh polyTM_leftProbeVertList)
    (polyTM_comp hj (polyTM_natModC 5))
    (PolyTM.listGetD splitEncGaussianRat 0)
  have hb4 := polyTM_gPt_of hg huL0 (polyTM_comp hvB0 (polyTM_ratAddC (2 / 1000)))
  have hb5 := polyTM_gPt_of hg (polyTM_comp huL0 (polyTM_ratAddC (2 / 1000))) hvB0
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 hb0 (PolyTM.ite hc1 hb1 (PolyTM.ite hc2 hb2 (PolyTM.ite hc3 hb3 (PolyTM.ite hc4 hb4 hb5)))))
  rw [cardVertBlock4]
  by_cases h0 : p.2 = 0
  · simp [h0]
  · by_cases h1 : p.2 = 1
    · simp [h1]
    · by_cases h2 : p.2 = 2
      · simp [h2]
      · by_cases h3 : p.2 < 3 + 5 * p.1.leftProbes.length
        · simp [h0, h1, h2, h3]
        · by_cases h4 : p.2 = 3 + 5 * p.1.leftProbes.length
          · simp [h4]
          · simp [h0, h1, h2, h3, h4]

private lemma polyTM_cardVertBlock5 :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertBlock5 p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hg := polyTM_comp hS polyTM_cardG
  have hvB0 := polyTM_comp hg polyTM_vBot0
  have hip := polyTM_comp hS polyTM_cardInPorts
  have hpt := PolyTM.comp₂ hip (polyTM_comp hk (polyTM_natDivC 16))
    (PolyTM.listGetD splitEncCardPortSpec dummyPort)
  exact PolyTM.of_eq (fun p => by rw [cardVertBlock5])
    (PolyTM.comp₂ (PolyTM.comp₂ hg (PolyTM.pair hvB0 hpt) polyTM_inPortVertList)
      (polyTM_comp hk (polyTM_natModC 16))
      (PolyTM.listGetD splitEncGaussianRat 0))

private lemma polyTM_cardVertAt :
    PolyTM (encProd encCardSpec encNat) encGaussianRat (fun p => cardVertAt p.1 p.2) := by
  have hS : PolyTM (encProd encCardSpec encNat) encCardSpec Prod.fst := PolyTM.fst
  have hidx : PolyTM (encProd encCardSpec encNat) encNat Prod.snd := PolyTM.snd
  have hb0 := polyTM_comp hS polyTM_cardB0
  have hb1 := PolyTM.comp₂ hb0 (polyTM_comp hS polyTM_cardB1) PolyTM.natAdd
  have hb2 := PolyTM.comp₂ hb1 (polyTM_comp hS polyTM_cardB2) PolyTM.natAdd
  have hb3 := PolyTM.comp₂ hb2 (polyTM_comp hS polyTM_cardB3) PolyTM.natAdd
  have hb4 := PolyTM.comp₂ hb3 (polyTM_comp hS polyTM_cardB4) PolyTM.natAdd
  have hc0 := PolyTM.comp₂ hidx hb0 PolyTM.natBlt
  have hc1 := PolyTM.comp₂ hidx hb1 PolyTM.natBlt
  have hc2 := PolyTM.comp₂ hidx hb2 PolyTM.natBlt
  have hc3 := PolyTM.comp₂ hidx hb3 PolyTM.natBlt
  have hc4 := PolyTM.comp₂ hidx hb4 PolyTM.natBlt
  have h0 := polyTM_cardVertBlock0
  have h1 := PolyTM.comp₂ hS (PolyTM.comp₂ hidx hb0 PolyTM.natSub) polyTM_cardVertBlock1
  have h2 := PolyTM.comp₂ hS (PolyTM.comp₂ hidx hb1 PolyTM.natSub) polyTM_cardVertBlock2
  have h3 := PolyTM.comp₂ hS (PolyTM.comp₂ hidx hb2 PolyTM.natSub) polyTM_cardVertBlock3
  have h4 := PolyTM.comp₂ hS (PolyTM.comp₂ hidx hb3 PolyTM.natSub) polyTM_cardVertBlock4
  have h5 := PolyTM.comp₂ hS (PolyTM.comp₂ hidx hb4 PolyTM.natSub) polyTM_cardVertBlock5
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 h0 (PolyTM.ite hc1 h1 (PolyTM.ite hc2 h2 (PolyTM.ite hc3 h3 (PolyTM.ite hc4 h4 h5)))))
  rw [cardVertAt]
  by_cases a0 : p.2 < cardB0 p.1
  · simp [a0]
  · by_cases a1 : p.2 < cardB0 p.1 + cardB1 p.1
    · simp [a0, a1]
    · by_cases a2 : p.2 < cardB0 p.1 + cardB1 p.1 + cardB2 p.1
      · simp [a0, a1, a2]
      · by_cases a3 : p.2 < cardB0 p.1 + cardB1 p.1 + cardB2 p.1 + cardB3 p.1
        · simp [a0, a1, a2, a3]
        · by_cases a4 : p.2 < cardB0 p.1 + cardB1 p.1 + cardB2 p.1 + cardB3 p.1 + cardB4 p.1
          · simp [a0, a1, a2, a3, a4]
          · simp [a0, a1, a2, a3, a4]

private lemma cardVertAt_eq (S : CardSpec) (idx : ℕ) (hidx : idx < cardVertCount S) :
    cardVertAt S idx = cardVertQ S (idx : ZMod (cardPolyM S + 3)) := by
  have hidx' : idx < cardPolyM S + 3 := by rw [cardPolyM_add_three]; exact hidx
  have hval : ((idx : ZMod (cardPolyM S + 3))).val = idx := by
    haveI : NeZero (cardPolyM S + 3) := ⟨by omega⟩
    exact ZMod.val_natCast_of_lt hidx'
  rw [cardVertAt, cardVertQ]
  by_cases a0 : idx < cardB0 S
  · rw [if_pos a0, dif_pos (by rw [hval]; exact a0), cardVertBlock0]
    by_cases h0 : idx = 0
    · rw [if_pos h0, dif_pos (by rw [hval]; exact h0)]
    · rw [if_neg h0, dif_neg (by rw [hval]; exact h0)]
      by_cases h1 : idx = 1
      · rw [if_pos h1, dif_pos (by rw [hval]; exact h1)]
      · rw [if_neg h1, dif_neg (by rw [hval]; exact h1)]
        by_cases h2 : idx < 2 + 5 * S.rightProbes.length
        · rw [if_pos h2, dif_pos (by rw [hval]; exact h2)]
          dsimp only
          have hlt : (idx - 2) / 5 < S.rightProbes.length := by omega
          have hget : S.rightProbes.getD ((idx - 2) / 5) 0 = S.rightProbes[(idx - 2) / 5]'hlt := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          rw [hget]
          have hsub := rightProbeVertList_getD S.g S.rightProbeX (S.rightProbes[(idx - 2) / 5]'hlt)
            ⟨(idx - 2) % 5, Nat.mod_lt _ (by omega)⟩
          rw [hsub]
          have hmod : idx % (cardPolyM S + 3) = idx := Nat.mod_eq_of_lt hidx'
          congr 1 <;> simp [hmod]
        · rw [if_neg h2, dif_neg (by rw [hval]; exact h2)]
          by_cases h3 : idx = 2 + 5 * S.rightProbes.length
          · rw [if_pos h3, if_pos (show ((idx : ZMod (cardPolyM S + 3))).val = 2 + 5 * S.rightProbes.length by rw [hval]; exact h3)]
          · rw [if_neg h3, if_neg (show ¬ ((idx : ZMod (cardPolyM S + 3))).val = 2 + 5 * S.rightProbes.length by rw [hval]; exact h3)]
            by_cases h4 : idx = 3 + 5 * S.rightProbes.length
            · rw [if_pos h4, if_pos (show ((idx : ZMod (cardPolyM S + 3))).val = 3 + 5 * S.rightProbes.length by rw [hval]; exact h4)]
            · rw [if_neg h4, if_neg (show ¬ ((idx : ZMod (cardPolyM S + 3))).val = 3 + 5 * S.rightProbes.length by rw [hval]; exact h4)]
  · rw [if_neg a0, dif_neg (by rw [hval]; exact a0)]
    by_cases a1 : idx < cardB0 S + cardB1 S
    · rw [if_pos a1, dif_pos (by rw [hval]; exact a1), cardVertBlock1, hval]
      set k := idx - cardB0 S
      rcases k with _ | _ | k <;> rfl
    · rw [if_neg a1, dif_neg (by rw [hval]; exact a1)]
      by_cases a2 : idx < cardB0 S + cardB1 S + cardB2 S
      · rw [if_pos a2, dif_pos (by rw [hval]; exact a2), cardVertBlock2]
        set k := idx - (cardB0 S + cardB1 S)
        have hkval : ((idx : ZMod (cardPolyM S + 3))).val - (cardB0 S + cardB1 S) = k := by rw [hval]
        by_cases h0 : k = 0
        · rw [if_pos h0, dif_pos (by rw [hkval]; exact h0)]
        · rw [if_neg h0, dif_neg (by rw [hkval]; exact h0)]
          by_cases h1 : k = 1
          · rw [if_pos h1, dif_pos (by rw [hkval]; exact h1)]
          · rw [if_neg h1, dif_neg (by rw [hkval]; exact h1)]
            by_cases h2 : k < 2 + 16 * S.outPorts.length
            · rw [if_pos h2, dif_pos (by rw [hkval]; exact h2)]
              dsimp only
              have hlt : (k - 2) / 16 < S.outPorts.length := by omega
              have hget : S.outPorts.getD ((k - 2) / 16) dummyPort = S.outPorts[(k - 2) / 16]'hlt := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              rw [hget]
              have hsub := outPortVertList_getD S.g (vTopLast S) (S.outPorts[(k - 2) / 16]'hlt)
                ⟨(k - 2) % 16, Nat.mod_lt _ (by omega)⟩
              rw [hsub]
              have hmod : idx % (cardPolyM S + 3) = idx := Nat.mod_eq_of_lt hidx'
              congr 1 <;> simp [hmod, k]
            · rw [if_neg h2, dif_neg (by rw [hkval]; exact h2)]
              by_cases h3 : k = 2 + 16 * S.outPorts.length
              · rw [if_pos h3, if_pos (show ((idx : ZMod (cardPolyM S + 3))).val - (cardB0 S + cardB1 S) = 2 + 16 * S.outPorts.length by rw [hkval]; exact h3)]
              · rw [if_neg h3, if_neg (show ¬ ((idx : ZMod (cardPolyM S + 3))).val - (cardB0 S + cardB1 S) = 2 + 16 * S.outPorts.length by rw [hkval]; exact h3)]
      · rw [if_neg a2, dif_neg (by rw [hval]; exact a2)]
        by_cases a3 : idx < cardB0 S + cardB1 S + cardB2 S + cardB3 S
        · rw [if_pos a3, dif_pos (by rw [hval]; exact a3), cardVertBlock3, hval]
          set k := idx - (cardB0 S + cardB1 S + cardB2 S)
          rcases k with _ | _ | k <;> rfl
        · rw [if_neg a3, dif_neg (by rw [hval]; exact a3)]
          by_cases a4 : idx < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
          · rw [if_pos a4, dif_pos (by rw [hval]; exact a4), cardVertBlock4]
            set k := idx - (cardB0 S + cardB1 S + cardB2 S + cardB3 S)
            have hkval : ((idx : ZMod (cardPolyM S + 3))).val -
                (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = k := by rw [hval]
            by_cases h0 : k = 0
            · rw [if_pos h0, dif_pos (by rw [hkval]; exact h0)]
            · rw [if_neg h0, dif_neg (by rw [hkval]; exact h0)]
              by_cases h1 : k = 1
              · rw [if_pos h1, dif_pos (by rw [hkval]; exact h1)]
              · rw [if_neg h1, dif_neg (by rw [hkval]; exact h1)]
                by_cases h2 : k = 2
                · rw [if_pos h2, dif_pos (by rw [hkval]; exact h2)]
                · rw [if_neg h2, dif_neg (by rw [hkval]; exact h2)]
                  by_cases h3 : k < 3 + 5 * S.leftProbes.length
                  · rw [if_pos h3, dif_pos (by rw [hkval]; exact h3)]
                    dsimp only
                    have hlt : (k - 3) / 5 < S.leftProbes.length := by omega
                    have hget : S.leftProbes.getD ((k - 3) / 5) 0 = S.leftProbes[(k - 3) / 5]'hlt := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                    rw [hget]
                    have hsub := leftProbeVertList_getD S.g (S.leftProbes[(k - 3) / 5]'hlt)
                      ⟨(k - 3) % 5, Nat.mod_lt _ (by omega)⟩
                    rw [hsub]
                    have hmod : idx % (cardPolyM S + 3) = idx := Nat.mod_eq_of_lt hidx'
                    congr 1 <;> simp [hmod, k]
                  · rw [if_neg h3, dif_neg (by rw [hkval]; exact h3)]
                    by_cases h4 : k = 3 + 5 * S.leftProbes.length
                    · rw [if_pos h4, if_pos (show ((idx : ZMod (cardPolyM S + 3))).val - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = 3 + 5 * S.leftProbes.length by rw [hkval]; exact h4)]
                    · rw [if_neg h4, if_neg (show ¬ ((idx : ZMod (cardPolyM S + 3))).val - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = 3 + 5 * S.leftProbes.length by rw [hkval]; exact h4)]
          · rw [if_neg a4, dif_neg (by rw [hval]; exact a4), cardVertBlock5]
            dsimp only
            set k := idx - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)
            have hlt : k / 16 < S.inPorts.length := by
              unfold cardVertCount cardB5 at hidx; omega
            have hget : S.inPorts.getD (k / 16) dummyPort = S.inPorts[k / 16]'hlt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            rw [hget]
            have hsub := inPortVertList_getD S.g (vBot0 S.g) (S.inPorts[k / 16]'hlt)
              ⟨k % 16, Nat.mod_lt _ (by omega)⟩
            rw [hsub]
            have hmod : idx % (cardPolyM S + 3) = idx := Nat.mod_eq_of_lt hidx'
            congr 1 <;> simp [hmod, k]

/-! ## Section 5: `cardSpecOfPieceIdx` and `rawCardOfPieceIdx` -/

private def dummyFwdPair : RawFwdPair := ((0, 0), (0, 0))

private def cardSpecLevel (W : PairedReturnWord) (k : ℕ) : CardSpec :=
  let i := k / 2
  let a := decide (k % 2 = 1)
  let g := tagRotQ W (2 * W.n + 3 + k)
  let M := halfSlabCount W
  let H : ℚ := (heightNat W : ℚ)
  let s := sShiftQ (i + 1)
  let pair := (wordFwdList W).getD i dummyFwdPair
  let fwdM := if a then pair.2 else pair.1
  let oppM := if a then pair.1 else pair.2
  let tauI := (wordTauList W).getD i 0
  let retV := if !a then oppM.1.conj * tauI else oppM.1.conj
  let isMk := (wordMarkedList W).getD i false
  let fwdIn : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (i + 1)⟩
  let retIn : CardPortSpec := ⟨⟨-2000 + s, 0⟩, tagRotQ W (W.n + 2 + i + 1)⟩
  let fwdOut : CardPortSpec := ⟨⟨-2000, H⟩ + fwdM.2, fwdM.1 * tagRotQ W (i + 2)⟩
  let retOut : CardPortSpec := ⟨⟨-2000 + s, H⟩, retV * tagRotQ W (W.n + 2 + i)⟩
  let inPs := if (i + 1) % 2 = 0 then [fwdIn, retIn] else [retIn, fwdIn]
  let outPs := if (i + 1) % 2 = 0 then [retOut, fwdOut] else [fwdOut, retOut]
  let rProbes := if !a && isMk then [3500] else []
  ⟨g, M, false, inPs, outPs, rProbes, 3210, []⟩

private def cardSpecTurn (W : PairedReturnWord) : CardSpec :=
  let g := tagRotQ W ((2 * W.n + 2) + 2 * W.n + 1)
  let M := halfSlabCount W
  let H : ℚ := (heightNat W : ℚ)
  let inP : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 1)⟩
  let outP : CardPortSpec := ⟨⟨-2000, H⟩, W.tau0 * tagRotQ W (2 * W.n + 2)⟩
  ⟨g, M, false, [inP], [outP], [3500], 3210, []⟩

private def cardSpecTerminal (W : PairedReturnWord) : CardSpec :=
  let g := tagRotQ W ((2 * W.n + 2) + 2 * W.n + 2)
  let M := halfSlabCount W
  let inP : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 2)⟩
  ⟨g, M, true, [inP], [], [3000, 4000], 3209, [4000, 3000]⟩

private def cardSpecOfPieceIdx (W : PairedReturnWord) (k : ℕ) : CardSpec :=
  if k < 2 * W.n then cardSpecLevel W k
  else if k = 2 * W.n then cardSpecTurn W
  else cardSpecTerminal W

private lemma polyTM_halfSlabCount : PolyTM encodePairedReturnWord encNat halfSlabCount :=
  PolyTM.of_eq (fun W => by rw [halfSlabCount])
    (PolyTM.comp₂ (PolyTM.const _ encNat (25 * 10 ^ 10))
      (PolyTM.comp₂ polyTM_wordN (PolyTM.const _ encNat 1) PolyTM.natAdd)
      PolyTM.natMul)

private lemma polyTM_sShiftQ : PolyTM encNat encRat sShiftQ := by
  have hev := PolyTM.comp₂ PolyTM.natMod2 (PolyTM.const encNat encNat 0) PolyTM.natBeq
  refine PolyTM.of_eq (fun k => ?_)
    (PolyTM.ite hev (PolyTM.const encNat encRat 200) (PolyTM.const encNat encRat (-200)))
  by_cases h : k % 2 = 0 <;> simp [sShiftQ, h]

private lemma polyTM_cardSpecLevel :
    PolyTM (encProd encodePairedReturnWord encNat) encCardSpec (fun p => cardSpecLevel p.1 p.2) := by
  have hW : PolyTM (encProd encodePairedReturnWord encNat) encodePairedReturnWord Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encodePairedReturnWord encNat) encNat Prod.snd := PolyTM.snd
  have hWn := polyTM_comp hW polyTM_wordN
  have hi := polyTM_comp hk (polyTM_natDivC 2)
  have ha := PolyTM.comp₂ (polyTM_comp hk PolyTM.natMod2) (PolyTM.const _ encNat 1) PolyTM.natBeq
  have hna := polyTM_comp ha PolyTM.bnot
  have h2n3k := PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hWn PolyTM.natMul) (PolyTM.const _ encNat 3) PolyTM.natAdd)
    hk PolyTM.natAdd
  have hg := PolyTM.comp₂ hW h2n3k polyTM_tagRotQ
  have hM := polyTM_comp hW polyTM_halfSlabCount
  have hH := polyTM_comp (polyTM_comp hW polyTM_heightNat) polyTM_ratOfNat
  have hi1 := PolyTM.comp₂ hi (PolyTM.const _ encNat 1) PolyTM.natAdd
  have hi2 := PolyTM.comp₂ hi (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hs := polyTM_comp hi1 polyTM_sShiftQ
  have hpair := PolyTM.comp₂ (polyTM_comp hW polyTM_wordFwdList) hi
    (PolyTM.listGetD splitEncRawFwdPair dummyFwdPair)
  have hpair1 := polyTM_comp hpair polyTM_rawFwdFst
  have hpair2 := polyTM_comp hpair polyTM_rawFwdSnd
  have hfwdM := PolyTM.ite ha hpair2 hpair1
  have hoppM := PolyTM.ite ha hpair1 hpair2
  have htauI := PolyTM.comp₂ (polyTM_comp hW polyTM_wordTauList) hi
    (PolyTM.listGetD splitEncGaussianRat 0)
  have hconj := polyTM_comp (polyTM_comp hoppM polyTM_rawMotionV) PolyTM.gRatConj
  have hretV := PolyTM.ite hna (PolyTM.comp₂ hconj htauI PolyTM.gRatMul) hconj
  have hisMk := PolyTM.comp₂ (polyTM_comp hW polyTM_wordMarkedList) hi
    (PolyTM.listGetD splitEncBool false)
  have h2000s := PolyTM.comp₂ (PolyTM.const _ encRat (-2000)) hs PolyTM.ratAdd
  have hWn2i := PolyTM.comp₂ (PolyTM.comp₂ hWn (PolyTM.const _ encNat 2) PolyTM.natAdd) hi PolyTM.natAdd
  have hWn2i1 := PolyTM.comp₂ hWn2i (PolyTM.const _ encNat 1) PolyTM.natAdd
  have hfwdIn := PolyTM.comp₂ (PolyTM.const _ encGaussianRat ⟨-2000, 0⟩)
    (PolyTM.comp₂ hW hi1 polyTM_tagRotQ) polyTM_cardPortMk
  have hretIn := PolyTM.comp₂ (PolyTM.comp₂ h2000s (PolyTM.const _ encRat 0) polyTM_gRatMk)
    (PolyTM.comp₂ hW hWn2i1 polyTM_tagRotQ) polyTM_cardPortMk
  have hfwdOut := PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encRat (-2000)) hH polyTM_gRatMk)
      (polyTM_comp hfwdM polyTM_rawMotionD) PolyTM.gRatAdd)
    (PolyTM.comp₂ (polyTM_comp hfwdM polyTM_rawMotionV) (PolyTM.comp₂ hW hi2 polyTM_tagRotQ) PolyTM.gRatMul)
    polyTM_cardPortMk
  have hretOut := PolyTM.comp₂
    (PolyTM.comp₂ h2000s hH polyTM_gRatMk)
    (PolyTM.comp₂ hretV (PolyTM.comp₂ hW hWn2i polyTM_tagRotQ) PolyTM.gRatMul)
    polyTM_cardPortMk
  have hi1ev := PolyTM.comp₂ (polyTM_comp hi1 PolyTM.natMod2) (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hinPs := PolyTM.ite hi1ev
    (polyTM_listCons_of hfwdIn (polyTM_listSing_of hretIn))
    (polyTM_listCons_of hretIn (polyTM_listSing_of hfwdIn))
  have houtPs := PolyTM.ite hi1ev
    (polyTM_listCons_of hretOut (polyTM_listSing_of hfwdOut))
    (polyTM_listCons_of hfwdOut (polyTM_listSing_of hretOut))
  have hrProbes := PolyTM.ite (PolyTM.comp₂ hna hisMk PolyTM.band)
    (PolyTM.const _ (encList encRat) [3500]) (PolyTM.listNil _ encRat)
  refine PolyTM.of_eq (fun p => ?_)
    (polyTM_mkCardSpec hg hM (PolyTM.const _ encBool false) hinPs houtPs hrProbes
      (PolyTM.const _ encRat 3210) (PolyTM.listNil _ encRat))
  rw [cardSpecLevel]
  have hmod1 : (p.2 % 2 == 1) = decide (p.2 % 2 = 1) := by
    by_cases h : p.2 % 2 = 1 <;> simp [h]
  have hmod2 : ((p.2 / 2 + 1) % 2 == 0) = decide ((p.2 / 2 + 1) % 2 = 0) := by
    by_cases h : (p.2 / 2 + 1) % 2 = 0 <;> simp [h]
  simp only [hmod1, hmod2]
  by_cases ha' : p.2 % 2 = 1 <;> by_cases hev : (p.2 / 2 + 1) % 2 = 0 <;>
    simp [ha', hev]

private lemma polyTM_cardSpecTurn : PolyTM encodePairedReturnWord encCardSpec cardSpecTurn := by
  have hW := polyTM_id_fun encodePairedReturnWord
  have h2n := PolyTM.comp₂ (PolyTM.const _ encNat 2) polyTM_wordN PolyTM.natMul
  have h2n2 := polyTM_twoNPlusTwo
  have htagIdx := PolyTM.comp₂ (PolyTM.comp₂ h2n2 h2n PolyTM.natAdd) (PolyTM.const _ encNat 1) PolyTM.natAdd
  have hg := PolyTM.comp₂ hW htagIdx polyTM_tagRotQ
  have hM := polyTM_halfSlabCount
  have hH := polyTM_comp polyTM_heightNat polyTM_ratOfNat
  have hinP := PolyTM.comp₂ (PolyTM.const _ encGaussianRat ⟨-2000, 0⟩)
    (PolyTM.comp₂ hW (PolyTM.comp₂ polyTM_wordN (PolyTM.const _ encNat 1) PolyTM.natAdd) polyTM_tagRotQ)
    polyTM_cardPortMk
  have houtP := PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.const _ encRat (-2000)) hH polyTM_gRatMk)
    (PolyTM.comp₂ polyTM_wordTau0 (PolyTM.comp₂ hW h2n2 polyTM_tagRotQ) PolyTM.gRatMul)
    polyTM_cardPortMk
  exact PolyTM.of_eq (fun W => by rw [cardSpecTurn])
    (polyTM_mkCardSpec hg hM (PolyTM.const _ encBool false)
      (polyTM_listSing_of hinP) (polyTM_listSing_of houtP)
      (PolyTM.const _ (encList encRat) [3500]) (PolyTM.const _ encRat 3210) (PolyTM.listNil _ encRat))

private lemma polyTM_cardSpecTerminal : PolyTM encodePairedReturnWord encCardSpec cardSpecTerminal := by
  have hW := polyTM_id_fun encodePairedReturnWord
  have h2n := PolyTM.comp₂ (PolyTM.const _ encNat 2) polyTM_wordN PolyTM.natMul
  have h2n2 := polyTM_twoNPlusTwo
  have htagIdx := PolyTM.comp₂ (PolyTM.comp₂ h2n2 h2n PolyTM.natAdd) (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hg := PolyTM.comp₂ hW htagIdx polyTM_tagRotQ
  have hM := polyTM_halfSlabCount
  have hinP := PolyTM.comp₂ (PolyTM.const _ encGaussianRat ⟨-2000, 0⟩)
    (PolyTM.comp₂ hW (PolyTM.comp₂ polyTM_wordN (PolyTM.const _ encNat 2) PolyTM.natAdd) polyTM_tagRotQ)
    polyTM_cardPortMk
  exact PolyTM.of_eq (fun W => by rw [cardSpecTerminal])
    (polyTM_mkCardSpec hg hM (PolyTM.const _ encBool true)
      (polyTM_listSing_of hinP) (PolyTM.listNil _ encCardPortSpec)
      (PolyTM.const _ (encList encRat) [3000, 4000]) (PolyTM.const _ encRat 3209)
      (PolyTM.const _ (encList encRat) [4000, 3000]))

private lemma polyTM_cardSpecOfPieceIdx :
    PolyTM (encProd encodePairedReturnWord encNat) encCardSpec
      (fun p => cardSpecOfPieceIdx p.1 p.2) := by
  have hW : PolyTM (encProd encodePairedReturnWord encNat) encodePairedReturnWord Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encodePairedReturnWord encNat) encNat Prod.snd := PolyTM.snd
  have h2n := PolyTM.comp₂ (PolyTM.const _ encNat 2) (polyTM_comp hW polyTM_wordN) PolyTM.natMul
  have hc0 := PolyTM.comp₂ hk h2n PolyTM.natBlt
  have hc1 := PolyTM.comp₂ hk h2n PolyTM.natBeq
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 polyTM_cardSpecLevel
      (PolyTM.ite hc1 (polyTM_comp hW polyTM_cardSpecTurn) (polyTM_comp hW polyTM_cardSpecTerminal)))
  rw [cardSpecOfPieceIdx]
  by_cases h0 : p.2 < 2 * p.1.n
  · simp [h0]
  · by_cases h1 : p.2 = 2 * p.1.n
    · simp [h1]
    · simp [h0, h1]

private lemma cardSpecOfPieceIdx_eq (W : PairedReturnWord) (k : ℕ) (hk : k < 2 * W.n + 2) :
    cardSpecOfPieceIdx W k = cardSpecOfPiece W (pieceOfFin W ⟨k + 1, by omega⟩) := by
  rw [cardSpecOfPieceIdx, pieceOfFin]
  dsimp only
  rw [dif_neg (by omega)]
  by_cases h0 : k < 2 * W.n
  · rw [if_pos h0, dif_pos (by omega)]
    have hsub : k + 1 - 1 = k := by omega
    set i : Fin W.n := ⟨k / 2, by omega⟩
    have hi_eq : (⟨(k + 1 - 1) / 2, by omega⟩ : Fin W.n) = i := Fin.ext (by simp [i, hsub])
    rw [hi_eq, hsub]
    rw [cardSpecLevel, cardSpecOfPiece]
    have hfwd : (wordFwdList W).getD (k / 2) dummyFwdPair =
        (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d)) := by
      have hlt : k / 2 < (wordFwdList W).length := by simp [wordFwdList]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [wordFwdList, i]
    have htau : (wordTauList W).getD (k / 2) 0 = W.tau i := by
      have hlt : k / 2 < (wordTauList W).length := by simp [wordTauList]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [wordTauList, i]
    have hmk : (wordMarkedList W).getD (k / 2) false = decide (i ∈ W.marked) := by
      have hlt : k / 2 < (wordMarkedList W).length := by simp [wordMarkedList]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [wordMarkedList, i]
    have htag : 2 * W.n + 3 + k = pieceTagIdx W (.card i (decide (k % 2 = 1))) := by
      by_cases hm : k % 2 = 1
      · simp [hm, pieceTagIdx, i]; omega
      · simp [hm, pieceTagIdx, i]; omega
    rw [hfwd, htau, hmk, htag]
    by_cases hm : k % 2 = 1
    · simp [hm, PairedReturnWord.retMotion, i]
    · simp [hm, PairedReturnWord.retMotion, i]
  · rw [if_neg h0, dif_neg (by omega)]
    by_cases h1 : k = 2 * W.n
    · rw [if_pos h1, if_pos (by omega), cardSpecTurn, cardSpecOfPiece]
      rfl
    · rw [if_neg h1, if_neg (by omega), cardSpecTerminal, cardSpecOfPiece]
      rfl

private lemma cardVertCount_ofPieceIdx_le (W : PairedReturnWord) (k : ℕ) :
    cardVertCount (cardSpecOfPieceIdx W k) ≤ 104 := by
  have hrp : (cardSpecOfPieceIdx W k).rightProbes.length ≤ 2 := by
    unfold cardSpecOfPieceIdx; split_ifs
    · unfold cardSpecLevel; dsimp only; split_ifs <;> simp
    · simp [cardSpecTurn]
    · simp [cardSpecTerminal]
  have hop : (cardSpecOfPieceIdx W k).outPorts.length ≤ 2 := by
    unfold cardSpecOfPieceIdx; split_ifs
    · unfold cardSpecLevel; dsimp only; split_ifs <;> simp
    · simp [cardSpecTurn]
    · simp [cardSpecTerminal]
  have hlp : (cardSpecOfPieceIdx W k).leftProbes.length ≤ 2 := by
    unfold cardSpecOfPieceIdx; split_ifs
    · simp [cardSpecLevel]
    · simp [cardSpecTurn]
    · simp [cardSpecTerminal]
  have hip : (cardSpecOfPieceIdx W k).inPorts.length ≤ 2 := by
    unfold cardSpecOfPieceIdx; split_ifs
    · unfold cardSpecLevel; dsimp only; split_ifs <;> simp
    · simp [cardSpecTurn]
    · simp [cardSpecTerminal]
  unfold cardVertCount cardB0 cardB1 cardB2 cardB3 cardB4 cardB5
  omega

private def rawCardOfPieceIdx (W : PairedReturnWord) (k : ℕ) : ℕ × List GaussianRat :=
  let S := cardSpecOfPieceIdx W k
  (cardPolyM S, (List.range (cardVertCount S)).map (cardVertAt S))

private lemma polyTM_rawCardOfPieceIdx :
    PolyTM (encProd encodePairedReturnWord encNat) encRawPoly
      (fun p => rawCardOfPieceIdx p.1 p.2) := by
  have hS := polyTM_cardSpecOfPieceIdx
  have hcnt := polyTM_comp hS polyTM_cardVertCount
  let P : Polynomial ℕ := Polynomial.C 104
  have hP : ∀ p : PairedReturnWord × ℕ,
      cardVertCount (cardSpecOfPieceIdx p.1 p.2) ≤
        P.eval (encProd encodePairedReturnWord encNat p).length := by
    intro p
    simpa [P] using cardVertCount_ofPieceIdx_le p.1 p.2
  have hrange := PolyTM.listRange hcnt P hP
  have hverts := PolyTM.comp₂ hS hrange
    (PolyTM.listMap (f := cardVertAt) splitEncNat polyTM_cardVertAt)
  have hM := polyTM_comp hS polyTM_cardPolyM
  have hc := PolyTM.concat hM hverts
  obtain ⟨m⟩ := hc
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

/-! ## Section 6: Final Assembly (`rawConn` and `pairedWordToConn_polyTM`) -/

private def encRawConn (c : ℕ × List (ℕ × List GaussianRat)) : List Bool :=
  encNat c.1 ++ encList encRawPoly c.2

private def rawConn (W : PairedReturnWord) : ℕ × List (ℕ × List GaussianRat) :=
  (2 * W.n + 3, rawFrame W :: (List.range (2 * W.n + 2)).map (rawCardOfPieceIdx W))

private lemma polyTM_rawConn : PolyTM encodePairedReturnWord encRawConn rawConn := by
  have h2n3 := PolyTM.comp₂ polyTM_twoNPlusTwo (PolyTM.const _ encNat 1) PolyTM.natAdd
  have hrange := PolyTM.listRange polyTM_twoNPlusTwo
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) (fun W => by
      have := wordN_le_encLen W
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hcards := PolyTM.comp₂ (polyTM_id_fun encodePairedReturnWord) hrange
    (PolyTM.listMap (f := rawCardOfPieceIdx) splitEncNat polyTM_rawCardOfPieceIdx)
  have hpieces := polyTM_listCons_of polyTM_rawFrame hcards
  have hc := PolyTM.concat h2n3 hpieces
  obtain ⟨m⟩ := hc
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  have heq : 2 * W.n + 2 + 1 = 2 * W.n + 3 := by omega
  simpa [encRawConn, rawConn, heq] using m.outputsFun W

private lemma encList_congr {α : Type*} {f g : α → List Bool} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : encList f l = encList g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [encList]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma encRatSimplePolygon_eq_raw (P : RatSimplePolygon) (m : ℕ) (hm : P.m = m)
    (f : ℕ → GaussianRat)
    (hf : ∀ i : Fin (P.m + 3), P.verts (i.1 : ZMod (P.m + 3)) = ((f i.1).re, (f i.1).im)) :
    encRawPoly (m, (List.range (m + 3)).map f) = encRatSimplePolygon P := by
  subst hm
  unfold encRawPoly encRatSimplePolygon
  apply congrArg (encNat P.m ++ ·)
  rw [← list_finRange_map_val (P.m + 3), List.map_map, encList_map]
  refine encList_congr (List.finRange (P.m + 3)) (fun i _ => ?_)
  simp only [Function.comp_apply, hf i, encGaussianRat]

private lemma encRawPoly_frame_eq (W : PairedReturnWord) (hW : PairedDataSetting W) :
    encRawPoly (rawFrame W) = encRatSimplePolygon (framePoly W hW) := by
  rw [rawFrame]
  refine encRatSimplePolygon_eq_raw (framePoly W hW) (framePolyM W) rfl (frameVertAt W) (fun i => ?_)
  change ((frameVertQ W (i.1 : ZMod (framePolyM W + 3))).re,
          (frameVertQ W (i.1 : ZMod (framePolyM W + 3))).im) =
    ((frameVertAt W i.1).re, (frameVertAt W i.1).im)
  rw [frameVertAt_eq W i.1 i.2]

private lemma encRawPoly_card_eq (W : PairedReturnWord) (hW : PairedDataSetting W)
    (k : ℕ) (hk : k < 2 * W.n + 2) :
    encRawPoly (rawCardOfPieceIdx W k) =
      encRatSimplePolygon (cardPoly W hW (pieceOfFin W ⟨k + 1, by omega⟩)
        (pieceOfFin_ne_frame (by simp))) := by
  set p := pieceOfFin W ⟨k + 1, by omega⟩
  have hp : p ≠ .frame := pieceOfFin_ne_frame (by simp)
  have hS : cardSpecOfPieceIdx W k = cardSpecOfPiece W p := cardSpecOfPieceIdx_eq W k hk
  rw [rawCardOfPieceIdx, hS, ← cardPolyM_add_three (cardSpecOfPiece W p)]
  refine encRatSimplePolygon_eq_raw (cardPoly W hW p hp) (cardPolyM (cardSpecOfPiece W p)) rfl
    (cardVertAt (cardSpecOfPiece W p)) (fun i => ?_)
  change ((cardVertQ (cardSpecOfPiece W p) (i.1 : ZMod (cardPolyM (cardSpecOfPiece W p) + 3))).re,
          (cardVertQ (cardSpecOfPiece W p) (i.1 : ZMod (cardPolyM (cardSpecOfPiece W p) + 3))).im) =
    ((cardVertAt (cardSpecOfPiece W p) i.1).re, (cardVertAt (cardSpecOfPiece W p) i.1).im)
  have hi : i.1 < cardVertCount (cardSpecOfPiece W p) := by
    rw [← cardPolyM_add_three]; exact i.2
  rw [cardVertAt_eq (cardSpecOfPiece W p) i.1 hi]

private lemma encRawConn_eq_encodeConn (W : PairedReturnWord) (hW : PairedDataSetting W) :
    encRawConn (rawConn W) = encodeConn (pairedWordToConn W hW) := by
  simp only [encRawConn, rawConn, encodeConn, encFinFun, pairedWordToConn]
  apply congrArg (encNat (2 * W.n + 3) ++ ·)
  rw [list_ofFn_eq_map_finRange, encList_map]
  have hfin : List.finRange (2 * W.n + 3) =
      ⟨0, by omega⟩ :: (List.finRange (2 * W.n + 2)).map (fun j => ⟨j.1 + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      cases idx with
      | zero => simp
      | succ m => simp
  rw [hfin, encList, encList, encRawPoly_frame_eq W hW]
  simp only [↓reduceDIte]
  apply congrArg (fun rest => true :: (encRatSimplePolygon (framePoly W hW) ++ rest))
  rw [← list_finRange_map_val (2 * W.n + 2), List.map_map, encList_map, encList_map]
  refine encList_congr (List.finRange (2 * W.n + 2)) (fun j _ => ?_)
  simp only [Function.comp_apply]
  rw [dif_neg (by simp)]
  exact encRawPoly_card_eq W hW j.1 j.2

/-- The geometric polygon compiler `pairedWordToConn` is computable in polynomial time on a
Mathlib `TM2` Turing machine. -/
theorem pairedWordToConn_polyTM :
    PolyTM
      (fun W : { W : PairedReturnWord // PairedDataSetting W } => encodePairedReturnWord W.1)
      encodeConn
      (fun W => pairedWordToConn W.1 W.2) := by
  obtain ⟨m⟩ := polyTM_rawConn
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  rw [← encRawConn_eq_encodeConn W.1 W.2]
  exact m.outputsFun W.1

/-! ## Section 7: Parameterized Terminal `rightProbeX` Hook for Variant Lower Bounds -/

abbrev TM2RawMotion := RawMotion
abbrev TM2RawFwdPair := RawFwdPair
def tm2EncRawMotion : TM2RawMotion → List Bool := encRawMotion
def tm2EncRawFwdPair : TM2RawFwdPair → List Bool := encRawFwdPair
lemma tm2SplitEncRawMotion : HasPolySplitter tm2EncRawMotion := splitEncRawMotion
lemma tm2SplitEncRawFwdPair : HasPolySplitter tm2EncRawFwdPair := splitEncRawFwdPair
lemma tm2PolyTM_rawMotionV : PolyTM tm2EncRawMotion encGaussianRat Prod.fst := polyTM_rawMotionV
lemma tm2PolyTM_rawFwdFst : PolyTM tm2EncRawFwdPair tm2EncRawMotion Prod.fst := polyTM_rawFwdFst
lemma tm2PolyTM_rawFwdSnd : PolyTM tm2EncRawFwdPair tm2EncRawMotion Prod.snd := polyTM_rawFwdSnd
def tm2WordFwdList (W : PairedReturnWord) : List TM2RawFwdPair :=
  (List.finRange W.n).map (fun i =>
    (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d)))
lemma tm2PolyTM_wordFwdList : PolyTM encodePairedReturnWord (encList tm2EncRawFwdPair) tm2WordFwdList :=
  polyTM_wordFwdList
def tm2WordTauList (W : PairedReturnWord) : List GaussianRat :=
  (List.finRange W.n).map W.tau
lemma tm2PolyTM_wordTauList : PolyTM encodePairedReturnWord (encList encGaussianRat) tm2WordTauList :=
  polyTM_wordTauList
lemma tm2PolyTM_wordN : PolyTM encodePairedReturnWord encNat (fun W => W.n) := polyTM_wordN
lemma tm2WordN_le_encLen (W : PairedReturnWord) : W.n ≤ (encodePairedReturnWord W).length :=
  wordN_le_encLen W
lemma tm2PolyTM_wordTau0 : PolyTM encodePairedReturnWord encGaussianRat (fun W => W.tau0) :=
  polyTM_wordTau0
lemma tm2PolyTM_gRatRe : PolyTM encGaussianRat encRat GaussianRat.re := polyTM_gRatRe
lemma tm2PolyTM_gRatIm : PolyTM encGaussianRat encRat GaussianRat.im := polyTM_gRatIm

/-- Terminal `CardSpec` with custom `rightProbeX := termRX W`. -/
def cardSpecTerminalWithRX (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord) : CardSpec :=
  let g := tagRotQ W ((2 * W.n + 2) + 2 * W.n + 2)
  let M := halfSlabCount W
  let inP : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 2)⟩
  ⟨g, M, true, [inP], [], [3000, 4000], termRX W, [4000, 3000]⟩

def cardSpecOfPieceIdxWithRX (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord) (k : ℕ) : CardSpec :=
  if k < 2 * W.n then cardSpecLevel W k
  else if k = 2 * W.n then cardSpecTurn W
  else cardSpecTerminalWithRX termRX W

lemma cardSpecOfPieceIdxWithRX_eq (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord)
    (k : ℕ) (hk : k < 2 * W.n + 2) :
    cardSpecOfPieceIdxWithRX termRX W k =
      let p := pieceOfFin W ⟨k + 1, by omega⟩
      if p = .terminal then { cardSpecOfPiece W .terminal with rightProbeX := termRX W }
      else cardSpecOfPiece W p := by
  have hbase := cardSpecOfPieceIdx_eq W k hk
  dsimp only
  unfold cardSpecOfPieceIdxWithRX
  unfold cardSpecOfPieceIdx at hbase
  by_cases h0 : k < 2 * W.n
  · rw [if_pos h0] at hbase ⊢
    have hne : pieceOfFin W ⟨k + 1, by omega⟩ ≠ .terminal := by
      unfold pieceOfFin; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; simp
    rw [if_neg hne]; exact hbase
  · rw [if_neg h0] at hbase ⊢
    by_cases h1 : k = 2 * W.n
    · rw [if_pos h1] at hbase ⊢
      have hne : pieceOfFin W ⟨k + 1, by omega⟩ ≠ .terminal := by
        unfold pieceOfFin; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]; simp
      rw [if_neg hne]; exact hbase
    · rw [if_neg h1]
      have heq : pieceOfFin W ⟨k + 1, by omega⟩ = .terminal := by
        unfold pieceOfFin; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
      rw [if_pos heq]
      rfl

private lemma polyTM_cardSpecTerminalWithRX {termRX : PairedReturnWord → ℚ}
    (hterm : PolyTM encodePairedReturnWord encRat termRX) :
    PolyTM encodePairedReturnWord encCardSpec (cardSpecTerminalWithRX termRX) := by
  have hW := polyTM_id_fun encodePairedReturnWord
  have h2n := PolyTM.comp₂ (PolyTM.const _ encNat 2) polyTM_wordN PolyTM.natMul
  have h2n2 := polyTM_twoNPlusTwo
  have htagIdx := PolyTM.comp₂ (PolyTM.comp₂ h2n2 h2n PolyTM.natAdd) (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hg := PolyTM.comp₂ hW htagIdx polyTM_tagRotQ
  have hM := polyTM_halfSlabCount
  have hinP := PolyTM.comp₂ (PolyTM.const _ encGaussianRat ⟨-2000, 0⟩)
    (PolyTM.comp₂ hW (PolyTM.comp₂ polyTM_wordN (PolyTM.const _ encNat 2) PolyTM.natAdd) polyTM_tagRotQ)
    polyTM_cardPortMk
  exact PolyTM.of_eq (fun W => by rw [cardSpecTerminalWithRX])
    (polyTM_mkCardSpec hg hM (PolyTM.const _ encBool true)
      (polyTM_listSing_of hinP) (PolyTM.listNil _ encCardPortSpec)
      (PolyTM.const _ (encList encRat) [3000, 4000]) hterm
      (PolyTM.const _ (encList encRat) [4000, 3000]))

private lemma polyTM_cardSpecOfPieceIdxWithRX {termRX : PairedReturnWord → ℚ}
    (hterm : PolyTM encodePairedReturnWord encRat termRX) :
    PolyTM (encProd encodePairedReturnWord encNat) encCardSpec
      (fun p => cardSpecOfPieceIdxWithRX termRX p.1 p.2) := by
  have hW : PolyTM (encProd encodePairedReturnWord encNat) encodePairedReturnWord Prod.fst := PolyTM.fst
  have hk : PolyTM (encProd encodePairedReturnWord encNat) encNat Prod.snd := PolyTM.snd
  have h2n := PolyTM.comp₂ (PolyTM.const _ encNat 2) (polyTM_comp hW polyTM_wordN) PolyTM.natMul
  have hc0 := PolyTM.comp₂ hk h2n PolyTM.natBlt
  have hc1 := PolyTM.comp₂ hk h2n PolyTM.natBeq
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.ite hc0 polyTM_cardSpecLevel
      (PolyTM.ite hc1 (polyTM_comp hW polyTM_cardSpecTurn)
        (polyTM_comp hW (polyTM_cardSpecTerminalWithRX hterm))))
  rw [cardSpecOfPieceIdxWithRX]
  by_cases h0 : p.2 < 2 * p.1.n
  · simp [h0]
  · by_cases h1 : p.2 = 2 * p.1.n
    · simp [h1]
    · simp [h0, h1]

private lemma cardVertCount_ofPieceIdxWithRX_le (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord) (k : ℕ) :
    cardVertCount (cardSpecOfPieceIdxWithRX termRX W k) ≤ 104 := by
  have heq : cardVertCount (cardSpecOfPieceIdxWithRX termRX W k) = cardVertCount (cardSpecOfPieceIdx W k) := by
    unfold cardSpecOfPieceIdxWithRX cardSpecOfPieceIdx
    split_ifs <;> rfl
  rw [heq]
  exact cardVertCount_ofPieceIdx_le W k

private def rawCardOfPieceIdxWithRX (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord) (k : ℕ) :
    ℕ × List GaussianRat :=
  let S := cardSpecOfPieceIdxWithRX termRX W k
  (cardPolyM S, (List.range (cardVertCount S)).map (cardVertAt S))

private lemma polyTM_rawCardOfPieceIdxWithRX {termRX : PairedReturnWord → ℚ}
    (hterm : PolyTM encodePairedReturnWord encRat termRX) :
    PolyTM (encProd encodePairedReturnWord encNat) encRawPoly
      (fun p => rawCardOfPieceIdxWithRX termRX p.1 p.2) := by
  have hS := polyTM_cardSpecOfPieceIdxWithRX hterm
  have hcnt := polyTM_comp hS polyTM_cardVertCount
  let P : Polynomial ℕ := Polynomial.C 104
  have hP : ∀ p : PairedReturnWord × ℕ,
      cardVertCount (cardSpecOfPieceIdxWithRX termRX p.1 p.2) ≤
        P.eval (encProd encodePairedReturnWord encNat p).length := by
    intro p
    simpa [P] using cardVertCount_ofPieceIdxWithRX_le termRX p.1 p.2
  have hrange := PolyTM.listRange hcnt P hP
  have hverts := PolyTM.comp₂ hS hrange
    (PolyTM.listMap (f := cardVertAt) splitEncNat polyTM_cardVertAt)
  have hM := polyTM_comp hS polyTM_cardPolyM
  have hc := PolyTM.concat hM hverts
  obtain ⟨m⟩ := hc
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

private def rawConnWithTermRX (termRX : PairedReturnWord → ℚ) (W : PairedReturnWord) :
    ℕ × List (ℕ × List GaussianRat) :=
  (2 * W.n + 3, rawFrame W :: (List.range (2 * W.n + 2)).map (rawCardOfPieceIdxWithRX termRX W))

private lemma polyTM_rawConnWithTermRX {termRX : PairedReturnWord → ℚ}
    (hterm : PolyTM encodePairedReturnWord encRat termRX) :
    PolyTM encodePairedReturnWord encRawConn (rawConnWithTermRX termRX) := by
  have h2n3 := PolyTM.comp₂ polyTM_twoNPlusTwo (PolyTM.const _ encNat 1) PolyTM.natAdd
  have hrange := PolyTM.listRange polyTM_twoNPlusTwo
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) (fun W => by
      have := wordN_le_encLen W
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hcards := PolyTM.comp₂ (polyTM_id_fun encodePairedReturnWord) hrange
    (PolyTM.listMap (f := rawCardOfPieceIdxWithRX termRX) splitEncNat (polyTM_rawCardOfPieceIdxWithRX hterm))
  have hpieces := polyTM_listCons_of polyTM_rawFrame hcards
  have hc := PolyTM.concat h2n3 hpieces
  obtain ⟨m⟩ := hc
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun W => ?_⟩⟩
  have heq : 2 * W.n + 2 + 1 = 2 * W.n + 3 := by omega
  simpa [encRawConn, rawConnWithTermRX, heq] using m.outputsFun W

/-- Generic `PolyTM` compiler for any variant of `pairedWordToConn` that replaces only the
terminal piece's `rightProbeX` by a `PolyTM`-computable rational `termRX W`. -/
theorem pairedWordToConnWithTermRX_polyTM
    (termRX : PairedReturnWord → ℚ)
    (hterm : PolyTM encodePairedReturnWord encRat termRX)
    (pieces_f : (W : PairedReturnWord) → PairedDataSetting W → Fin (2 * W.n + 3) → RatSimplePolygon)
    (hframe : ∀ W hW, pieces_f W hW ⟨0, by omega⟩ = framePoly W hW)
    (hcard : ∀ W hW (k : ℕ) (hk : k < 2 * W.n + 2),
      let S := cardSpecOfPieceIdxWithRX termRX W k
      (pieces_f W hW ⟨k + 1, by omega⟩).m = cardPolyM S ∧
      ∀ i : Fin ((pieces_f W hW ⟨k + 1, by omega⟩).m + 3),
        (pieces_f W hW ⟨k + 1, by omega⟩).verts (i.1 : ZMod _) =
          ((cardVertQ S (i.1 : ZMod (cardPolyM S + 3))).re,
           (cardVertQ S (i.1 : ZMod (cardPolyM S + 3))).im)) :
    PolyTM
      (fun W : { W : PairedReturnWord // PairedDataSetting W } => encodePairedReturnWord W.1)
      encodeConn
      (fun W => ({ n := 2 * W.1.n + 3, hn := by omega, pieces := pieces_f W.1 W.2 } : ConnInstance)) := by
  obtain ⟨m⟩ := polyTM_rawConnWithTermRX hterm
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun ⟨W, hW⟩ => ?_⟩⟩
  suffices heq : encRawConn (rawConnWithTermRX termRX W) =
      encodeConn ({ n := 2 * W.n + 3, hn := by omega, pieces := pieces_f W hW } : ConnInstance) by
    rw [← heq]; exact m.outputsFun W
  simp only [encRawConn, rawConnWithTermRX, encodeConn, encFinFun]
  apply congrArg (encNat (2 * W.n + 3) ++ ·)
  rw [list_ofFn_eq_map_finRange, encList_map]
  have hfin : List.finRange (2 * W.n + 3) =
      ⟨0, by omega⟩ :: (List.finRange (2 * W.n + 2)).map (fun j => ⟨j.1 + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      cases idx with
      | zero => simp
      | succ r => simp
  rw [hfin, encList, encList, hframe W hW, encRawPoly_frame_eq W hW]
  apply congrArg (fun rest => true :: (encRatSimplePolygon (framePoly W hW) ++ rest))
  rw [← list_finRange_map_val (2 * W.n + 2), List.map_map, encList_map, encList_map]
  refine encList_congr (List.finRange (2 * W.n + 2)) (fun j _ => ?_)
  simp only [Function.comp_apply]
  obtain ⟨hm_eq, hverts_eq⟩ := hcard W hW j.1 j.2
  set S := cardSpecOfPieceIdxWithRX termRX W j.1
  rw [rawCardOfPieceIdxWithRX, ← cardPolyM_add_three S]
  refine encRatSimplePolygon_eq_raw (pieces_f W hW ⟨j.1 + 1, by omega⟩)
    (cardPolyM S) hm_eq (cardVertAt S) (fun i => ?_)
  rw [hverts_eq i]
  have hi : i.1 < cardVertCount S := by
    rw [← cardPolyM_add_three, ← hm_eq]; exact i.2
  rw [cardVertAt_eq S i.1 hi]

end ConnLean
