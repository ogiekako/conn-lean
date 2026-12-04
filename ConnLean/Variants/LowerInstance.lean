import ConnLean.LowerAssembly
import ConnLean.LowerSizeBounds
import ConnLean.TM2LowerGeom
import ConnLean.Variants.Spec
import ConnLean.Variants.TerminalEta

/-!
# $\eta$-Inset Terminal Lower-Bound Instance (`ConnLean.Variants.LowerInstance`)

Defines the variant geometric compiler `pairedWordToConnEta` (identical to `pairedWordToConn`
except that the terminal piece's `rightProbeX` is `termRightProbeX W = 3209 - 2 * etaQ W`),
along with its `ValidCardSpec` proof, piece/vertex count bounds matching Theorem 1.5, and
polynomial-time `TM2` computability `pairedWordToConnEta_polyTM`.
-/

namespace ConnLean

/-- `CardSpec` for piece `p` in the $\eta$-inset lower-bound construction. -/
def cardSpecOfPieceEta (W : PairedReturnWord) (p : Forcing.PieceId W) : CardSpec :=
  if p = .terminal then { cardSpecOfPiece W .terminal with rightProbeX := termRightProbeX W }
  else cardSpecOfPiece W p

lemma cardSpecOfPieceEta_ne_terminal (W : PairedReturnWord) {p : Forcing.PieceId W}
    (hp : p ≠ .terminal) :
    cardSpecOfPieceEta W p = cardSpecOfPiece W p := by
  simp [cardSpecOfPieceEta, hp]

lemma cardSpecOfPieceEta_terminal (W : PairedReturnWord) :
    cardSpecOfPieceEta W .terminal =
      { cardSpecOfPiece W .terminal with rightProbeX := termRightProbeX W } := by
  simp [cardSpecOfPieceEta]

@[simp] lemma cardSpecOfPieceEta_g (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).g = (cardSpecOfPiece W p).g := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_M (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).M = (cardSpecOfPiece W p).M := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_isTerminal (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).isTerminal = (cardSpecOfPiece W p).isTerminal := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_inPorts (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).inPorts = (cardSpecOfPiece W p).inPorts := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_outPorts (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).outPorts = (cardSpecOfPiece W p).outPorts := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_rightProbes (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).rightProbes = (cardSpecOfPiece W p).rightProbes := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardSpecOfPieceEta_leftProbes (W : PairedReturnWord) (p : Forcing.PieceId W) :
    (cardSpecOfPieceEta W p).leftProbes = (cardSpecOfPiece W p).leftProbes := by
  unfold cardSpecOfPieceEta; split_ifs with h <;> subst_vars <;> rfl

@[simp] lemma cardPolyM_ofPieceEta (W : PairedReturnWord) (p : Forcing.PieceId W) :
    cardPolyM (cardSpecOfPieceEta W p) = cardPolyM (cardSpecOfPiece W p) := by
  unfold cardPolyM cardVertCount cardB0 cardB1 cardB2 cardB3 cardB4 cardB5
  simp

/-- Every movable piece `p ≠ .frame` satisfies `ValidCardSpec (cardSpecOfPieceEta W p)`. -/
lemma validCardSpec_ofPieceEta (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    ValidCardSpec (cardSpecOfPieceEta W p) := by
  have hbase := validCardSpec_ofPiece W hW p hp
  by_cases ht : p = .terminal
  · subst ht
    rw [cardSpecOfPieceEta_terminal]
    have hb := termRightProbeX_bounds W
    exact
      { g_unit := hbase.g_unit
        g_arg := hbase.g_arg
        M_ge := hbase.M_ge
        M_ge2 := hbase.M_ge2
        rightProbeX_bounds := ⟨hb.1, hb.2.2⟩
        rightProbes_len := hbase.rightProbes_len
        rightProbes_mem := hbase.rightProbes_mem
        rightProbes_sorted := hbase.rightProbes_sorted
        leftProbes_mem := hbase.leftProbes_mem
        leftProbes_sorted := hbase.leftProbes_sorted
        inPorts_len := hbase.inPorts_len
        inPorts_props := hbase.inPorts_props
        inPorts_sorted := hbase.inPorts_sorted
        outPorts_len := hbase.outPorts_len
        outPorts_term := hbase.outPorts_term
        outPorts_props := hbase.outPorts_props
        outPorts_sorted := hbase.outPorts_sorted }
  · rwa [cardSpecOfPieceEta_ne_terminal W ht]

/-- The rational simple polygon for movable piece `p ≠ .frame` with $\eta$-inset terminal probes. -/
def cardPolyEta (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) : RatSimplePolygon where
  m := cardPolyM (cardSpecOfPieceEta W p)
  verts i := ((cardVertQ (cardSpecOfPieceEta W p) i).re, (cardVertQ (cardSpecOfPieceEta W p) i).im)
  isSimple := ⟨cardPoly_closed (cardSpecOfPieceEta W p) (validCardSpec_ofPieceEta W hW p hp),
    fun i => c2p_eq_ratPointToPlane (cardVertQ (cardSpecOfPieceEta W p) i)⟩

lemma cardPolyEta_poly (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    (cardPolyEta W hW p hp).poly =
      cardPoly_closed (cardSpecOfPieceEta W p) (validCardSpec_ofPieceEta W hW p hp) := by
  apply RatSimplePolygon.poly_eq
  intro i
  exact c2p_eq_ratPointToPlane (cardVertQ (cardSpecOfPieceEta W p) i)

lemma cardPolyEta_toSimplePolygon_eq (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    (cardPolyEta W hW p hp).toSimplePolygon =
      cardPolySimple (cardSpecOfPieceEta W p) (validCardSpec_ofPieceEta W hW p hp) := by
  unfold RatSimplePolygon.toSimplePolygon cardPolySimple
  rw [cardPolyEta_poly]
  rfl

theorem cardPolyEta_vertex_count_le_560 (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    (cardPolyEta W hW p hp).m + 3 ≤ 560 := by
  change cardPolyM (cardSpecOfPieceEta W p) + 3 ≤ 560
  rw [cardPolyM_add_three]
  exact le_trans (cardVertCount_le_104 _ (validCardSpec_ofPieceEta W hW p hp)) (by omega)

/-- `SimplePolygon` of piece `p : Forcing.PieceId W` in the $\eta$-inset construction. -/
noncomputable def pieceSimplePolyEta (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) : SimplePolygon :=
  if h : p = .frame then (framePoly W hW).toSimplePolygon
  else cardPolySimple (cardSpecOfPieceEta W p) (validCardSpec_ofPieceEta W hW p h)

/-- The compiled $\eta$-inset `CONN` instance for `W` (computable). -/
def pairedWordToConnEta (W : PairedReturnWord) (hW : PairedDataSetting W) : ConnInstance where
  n := 2 * W.n + 3
  hn := by omega
  pieces idx :=
    if h : idx.1 = 0 then framePoly W hW
    else cardPolyEta W hW (pieceOfFin W idx) (pieceOfFin_ne_frame h)

lemma pairedWordToConnEta_piece_toSimplePolygon (W : PairedReturnWord) (hW : PairedDataSetting W)
    (idx : Fin (2 * W.n + 3)) :
    ((pairedWordToConnEta W hW).pieces idx).toSimplePolygon =
      pieceSimplePolyEta W hW (pieceOfFin W idx) := by
  dsimp only [pairedWordToConnEta]
  by_cases h0 : idx.1 = 0
  · have hpf : pieceOfFin W idx = .frame := by unfold pieceOfFin; rw [dif_pos h0]
    rw [dif_pos h0, hpf]; unfold pieceSimplePolyEta; rw [dif_pos rfl]
  · rw [dif_neg h0, cardPolyEta_toSimplePolygon_eq]
    unfold pieceSimplePolyEta; rw [dif_neg (pieceOfFin_ne_frame h0)]

/-- Vertex count of every piece in `pairedWordToConnEta W hW` equals that in `pairedWordToConn W hW`. -/
lemma pairedWordToConnEta_piece_m_eq (W : PairedReturnWord) (hW : PairedDataSetting W)
    (idx : Fin (2 * W.n + 3)) :
    ((pairedWordToConnEta W hW).pieces idx).m = ((pairedWordToConn W hW).pieces idx).m := by
  dsimp only [pairedWordToConnEta, pairedWordToConn]
  split_ifs with h0
  · rfl
  · simp [cardPolyEta, cardPoly]

/-! ## `PolyTM` Computability of `termRightProbeX` and `pairedWordToConnEta` -/

private lemma polyTM_ratNum_pub : PolyTM encRat encInt Rat.num := by
  have h := splitEncInt.fst_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun (q.num, q.den)⟩⟩

private lemma polyTM_ratDen_pub : PolyTM encRat encNat Rat.den := by
  have h := splitEncInt.snd_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun (q.num, q.den)⟩⟩

private def clearGRatL1 (q : GaussianRat) : ℕ :=
  gaussianIntL1 (clearGaussianRat q)

private lemma polyTM_clearGRatL1 : PolyTM encGaussianRat encNat clearGRatL1 := by
  have hre := tm2PolyTM_gRatRe
  have him := tm2PolyTM_gRatIm
  have hreN := PolyTM.comp (PolyTM.comp hre polyTM_ratNum_pub) PolyTM.intNatAbs
  have hreD := PolyTM.comp hre polyTM_ratDen_pub
  have himN := PolyTM.comp (PolyTM.comp him polyTM_ratNum_pub) PolyTM.intNatAbs
  have himD := PolyTM.comp him polyTM_ratDen_pub
  have hp1 := PolyTM.comp₂ hreN himD PolyTM.natMul
  have hp2 := PolyTM.comp₂ himN hreD PolyTM.natMul
  have hs := PolyTM.comp₂ (PolyTM.comp₂ hp1 hp2 PolyTM.natAdd) (PolyTM.const _ encNat 1) PolyTM.natAdd
  refine PolyTM.of_eq (fun q => ?_) hs
  simp [clearGRatL1, gaussianIntL1, clearGaussianRat, Int.natAbs_mul]

private def natMaxPair (p : ℕ × ℕ) : ℕ := if p.1 ≤ p.2 then p.2 else p.1

private lemma polyTM_natMax : PolyTM (encProd encNat encNat) encNat natMaxPair := by
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite PolyTM.natBle PolyTM.snd PolyTM.fst)
  by_cases h : p.1 ≤ p.2 <;> simp [natMaxPair, h]

private lemma natMaxPair_eq (a b : ℕ) : natMaxPair (a, b) = max a b := by
  unfold natMaxPair
  rcases le_total a b with h | h
  · rw [if_pos h, max_eq_right h]
  · by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (by omega), max_eq_left h]

private lemma natBitLen_foldl_mul_le (l : List ℕ) (s₀ : ℕ) :
    natBitLen (l.foldl (· * ·) s₀) ≤ natBitLen s₀ + (l.map natBitLen).sum := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (s₀ * a)
    have h2 := natBitLen_mul_le s₀ a
    omega

private lemma sum_natBitLen_le_encList (l : List ℕ) :
    (l.map natBitLen).sum ≤ (encList encNat l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have ha := natBitLen_le_encNat_length a
    omega

private lemma sum_natBitLen_take_le (l : List ℕ) (k : ℕ) :
    ((l.take k).map natBitLen).sum ≤ (l.map natBitLen).sum := by
  rw [List.map_take]
  have hsplit : l.map natBitLen = (l.map natBitLen).take k ++ (l.map natBitLen).drop k :=
    (List.take_append_drop k _).symm
  conv_rhs => rw [hsplit, List.sum_append]
  omega

private def listProdNat (l : List ℕ) : ℕ := l.foldl (· * ·) 1

private lemma listProdNat_eq_prod (l : List ℕ) : listProdNat l = l.prod := by
  unfold listProdNat
  have hgen : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· * ·) acc = acc * xs.prod := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, List.prod_cons, ih]
      ring
  simpa using hgen l 1

private lemma polyTM_listProdNat : PolyTM (encList encNat) encNat listProdNat := by
  let step : List ℕ × ℕ × ℕ → ℕ := fun p => p.2.1 * p.2.2
  have hstep : PolyTM (encProd (encList encNat) (encProd encNat encNat)) encNat step :=
    PolyTM.comp PolyTM.snd PolyTM.natMul
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  have hfold := PolyTM.listFoldl (ea := encList encNat) (es := encNat) splitEncNat hstep B
    (fun a s₀ l k _ => by
      have h2 : (l.take k).foldl (fun s b => step (a, s, b)) s₀ = (l.take k).foldl (· * ·) s₀ := rfl
      rw [h2]
      have h1 := encNat_length_le ((l.take k).foldl (· * ·) s₀)
      have h3 := natBitLen_foldl_mul_le (l.take k) s₀
      have h4 := sum_natBitLen_take_le l k
      have h5 := sum_natBitLen_le_encList l
      have hs0 := natBitLen_le_encNat_length s₀
      have hpr1 := right_le_encProd_length (encList encNat) (encProd encNat (encList encNat)) (a, (s₀, l))
      have hpr2 := left_le_encProd_length encNat (encList encNat) (s₀, l)
      have hpr3 := right_le_encProd_length encNat (encList encNat) (s₀, l)
      dsimp only at hpr1 hpr2 hpr3
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList encNat)
      (encProd (encList encNat) (encProd encNat (encList encNat)))
      (fun l => (l, (1, l))) :=
    PolyTM.pair (PolyTM.id _) (PolyTM.pair (PolyTM.const _ encNat 1) (PolyTM.id _))
  obtain ⟨m⟩ := PolyTM.comp hin hfold
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun l => m.outputsFun l⟩⟩

private def rawLevelFactor (W : PairedReturnWord) (k : ℕ) : ℕ :=
  let dummyPair : TM2RawFwdPair := ((1, 1), (1, 1))
  let fp := (tm2WordFwdList W).getD k dummyPair
  let tau_k := (tm2WordTauList W).getD k 1
  let v0 := fp.1.1
  let v1 := fp.2.1
  let ret0 := v1.conj * tau_k
  let ret1 := v0.conj
  natMaxPair (clearGRatL1 v0, clearGRatL1 v1) *
    natMaxPair (clearGRatL1 ret0, clearGRatL1 ret1)

private lemma rawLevelFactor_eq (W : PairedReturnWord) (i : Fin W.n) :
    rawLevelFactor W i.1 =
      max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
      max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)) := by
  unfold rawLevelFactor; dsimp only
  have h1 : i.1 < (tm2WordFwdList W).length := by simp [tm2WordFwdList]
  have h2 : i.1 < (tm2WordTauList W).length := by simp [tm2WordTauList]
  have hfp : (tm2WordFwdList W).getD i.1 (((1 : GaussianRat), (1 : GaussianRat)), ((1 : GaussianRat), (1 : GaussianRat))) =
      (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    simp [tm2WordFwdList]
  have htau : (tm2WordTauList W).getD i.1 1 = W.tau i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp [tm2WordTauList]
  rw [hfp, htau, natMaxPair_eq, natMaxPair_eq]
  simp [motionBound, clearGRatL1, PairedReturnWord.retMotion]

private lemma polyTM_rawLevelFactor :
    PolyTM (encProd encodePairedReturnWord encNat) encNat
      (fun p => rawLevelFactor p.1 p.2) := by
  let ea := encProd encodePairedReturnWord encNat
  have hW : PolyTM ea encodePairedReturnWord Prod.fst := PolyTM.fst
  have hk : PolyTM ea encNat Prod.snd := PolyTM.snd
  let dummyPair : TM2RawFwdPair := ((1, 1), (1, 1))
  have hfp := PolyTM.comp₂ (PolyTM.comp hW tm2PolyTM_wordFwdList) hk
    (PolyTM.listGetD tm2SplitEncRawFwdPair dummyPair)
  have htau := PolyTM.comp₂ (PolyTM.comp hW tm2PolyTM_wordTauList) hk
    (PolyTM.listGetD splitEncGaussianRat 1)
  have hv0 := PolyTM.comp (PolyTM.comp hfp tm2PolyTM_rawFwdFst) tm2PolyTM_rawMotionV
  have hv1 := PolyTM.comp (PolyTM.comp hfp tm2PolyTM_rawFwdSnd) tm2PolyTM_rawMotionV
  have hret0 := PolyTM.comp₂ (PolyTM.comp hv1 PolyTM.gRatConj) htau PolyTM.gRatMul
  have hret1 := PolyTM.comp hv0 PolyTM.gRatConj
  have hm1 := PolyTM.comp₂ (PolyTM.comp hv0 polyTM_clearGRatL1)
    (PolyTM.comp hv1 polyTM_clearGRatL1) polyTM_natMax
  have hm2 := PolyTM.comp₂ (PolyTM.comp hret0 polyTM_clearGRatL1)
    (PolyTM.comp hret1 polyTM_clearGRatL1) polyTM_natMax
  exact PolyTM.of_eq (fun p => by rfl) (PolyTM.comp₂ hm1 hm2 PolyTM.natMul)

private def rawWordGaussianBound (W : PairedReturnWord) : ℕ :=
  clearGRatL1 W.tau0 * listProdNat ((List.range W.n).map (rawLevelFactor W))

private lemma rawWordGaussianBound_eq (W : PairedReturnWord) :
    rawWordGaussianBound W = wordGaussianBound W := by
  unfold rawWordGaussianBound wordGaussianBound
  rw [listProdNat_eq_prod]
  have hturn : clearGRatL1 W.tau0 = motionBound W.turnMotion := rfl
  rw [hturn]
  congr 1
  have hrange : List.range W.n = (List.finRange W.n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hrange, List.map_map]
  have hmap : (List.finRange W.n).map (rawLevelFactor W ∘ Fin.val) =
      (List.finRange W.n).map (fun i : Fin W.n =>
        max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
        max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true))) := by
    apply List.map_congr_left
    intro i _
    exact rawLevelFactor_eq W i
  rw [hmap, ← List.ofFn_eq_map, List.prod_ofFn]

lemma polyTM_wordGaussianBound :
    PolyTM encodePairedReturnWord encNat wordGaussianBound := by
  have hrange := PolyTM.listRange tm2PolyTM_wordN Polynomial.X
    (fun W => by simpa using tm2WordN_le_encLen W)
  have hlist := PolyTM.comp₂ (PolyTM.id encodePairedReturnWord) hrange
    (PolyTM.listMap (f := rawLevelFactor) splitEncNat polyTM_rawLevelFactor)
  have hprod := PolyTM.comp hlist polyTM_listProdNat
  have hturn := PolyTM.comp tm2PolyTM_wordTau0 polyTM_clearGRatL1
  exact PolyTM.of_eq (fun W => rawWordGaussianBound_eq W)
    (PolyTM.comp₂ hturn hprod PolyTM.natMul)

lemma polyTM_termRightProbeX :
    PolyTM encodePairedReturnWord encRat termRightProbeX := by
  have hU_rat : PolyTM encodePairedReturnWord encRat (fun W => (wordGaussianBound W : ℚ)) :=
    PolyTM.of_eq (fun W => by simp)
      (PolyTM.comp (PolyTM.comp polyTM_wordGaussianBound PolyTM.intOfNat) PolyTM.ratOfInt)
  have hden := PolyTM.comp₂ (PolyTM.const _ encRat (10 ^ 7 : ℚ)) hU_rat PolyTM.ratMul
  have heta := PolyTM.comp₂ (PolyTM.const _ encRat 1) hden PolyTM.ratDiv
  have h2eta := PolyTM.comp₂ (PolyTM.const _ encRat 2) heta PolyTM.ratMul
  exact PolyTM.of_eq (fun W => by rfl)
    (PolyTM.comp₂ (PolyTM.const _ encRat 3209) h2eta PolyTM.ratSub)

/-- The $\eta$-inset geometric compiler `pairedWordToConnEta` is computable in polynomial time on a
Mathlib `TM2` Turing machine. -/
theorem pairedWordToConnEta_polyTM :
    PolyTM
      (fun W : { W : PairedReturnWord // PairedDataSetting W } => encodePairedReturnWord W.1)
      encodeConn
      (fun W => pairedWordToConnEta W.1 W.2) := by
  refine pairedWordToConnWithTermRX_polyTM termRightProbeX polyTM_termRightProbeX
    (fun W hW idx =>
      if h : idx.1 = 0 then framePoly W hW
      else cardPolyEta W hW (pieceOfFin W idx) (pieceOfFin_ne_frame h))
    (fun W hW => rfl)
    (fun W hW k hk => ?_)
  dsimp only
  rw [dif_neg (by simp)]
  have hS_eq : cardSpecOfPieceIdxWithRX termRightProbeX W k =
      cardSpecOfPieceEta W (pieceOfFin W ⟨k + 1, by omega⟩) := by
    rw [cardSpecOfPieceIdxWithRX_eq termRightProbeX W k hk]
    rfl
  dsimp only [cardPolyEta]
  rw [hS_eq]
  exact ⟨rfl, fun _ => rfl⟩

end ConnLean
