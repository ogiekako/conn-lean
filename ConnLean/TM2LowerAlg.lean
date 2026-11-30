import ConnLean.TM2NormalForm

namespace ConnLean

open CircuitBuilder

section ToWeakRowSystemPolyTM

universe u v

lemma nat_brecOn_succ_eq {motive : ℕ → Sort u}
    (fn : ∀ n, motive n) (F : ∀ n, Nat.below (motive := motive) n → motive n)
    (hfn : ∀ n, fn n = Nat.brecOn (motive := motive) n F) (n : ℕ) :
    ∃ b : Nat.below (motive := motive) n, fn (n + 1) = F (n + 1) ⟨fn n, b⟩ := by
  refine ⟨(@Nat.rec (fun m => PProd (motive m) (Nat.below (motive := motive) m))
    ⟨F 0 PUnit.unit, PUnit.unit⟩ (fun m ih => ⟨F (m + 1) ih, ih⟩) n).2, ?_⟩
  rw [hfn (n + 1), hfn n]

lemma nat_brecOn_zero_eq {motive : ℕ → Sort u}
    (fn : ∀ n, motive n) (F : ∀ n, Nat.below (motive := motive) n → motive n)
    (hfn : ∀ n, fn n = Nat.brecOn (motive := motive) n F) :
    fn 0 = F 0 PUnit.unit := hfn 0

lemma uCircOfCB_buildMonomial (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n) :
    uBuildMonomial X.m X.n W ((List.ofFn X.pairs).map IntVec2.normSq) (uCircOfCB cb) (uMonOf mon) =
      let r := buildMonomial X hm W cb mon
      (uCircOfCB r.cb', List.ofFn r.coeffWires, List.ofFn r.alphaWires, List.ofFn r.radWires) := by
  set ds := (List.ofFn X.pairs).map IntVec2.normSq
  have hdsGet : ∀ (r : ℕ) (hr : r < X.m), ds.getD r 0 = (X.pairs ⟨r, hr⟩).normSq := by
    intro r hr; simp [ds, List.getD_eq_getElem?_getD, hr]
  have hExpsGet : ∀ (k : ℕ) (hk : k < X.n), (uMonOf mon).2.getD k 0 = mon.exps ⟨k, hk⟩ := by
    intro k hk; simp [uMonOf, List.getD_eq_getElem?_getD, hk]
  have hOfFnSet : ∀ (f : Fin X.m → ℕ) (r : ℕ) (hr : r < X.m) (v : ℕ),
      (List.ofFn f).set r v = List.ofFn (fun e : Fin X.m => if e = ⟨r, hr⟩ then v else f e) := by
    intro f r hr v
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_set, List.getElem_ofFn]
      by_cases heq : i = r
      · subst heq; simp
      · have hne : (⟨i, by simpa using h2⟩ : Fin X.m) ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h)
        have hne' : r ≠ i := Ne.symm heq
        simp [hne, hne']
  have hAV : ∀ (k : ℕ) (hk : k + 1 ≤ X.n) (c0 : CircuitBuilder (witnessLen X))
      (cw0 : Fin W → ℕ) (aw0 : Fin X.m → ℕ) (hcw0 : ∀ b, cw0 b < c0.numWires) (haw0 : ∀ e, aw0 e < c0.numWires)
      (hcorC0) (hcorA0) (r : ℕ) (hr : r ≤ X.m),
      (List.range r).foldl (uApplyVarStep X.m W k (mon.exps ⟨k, hk⟩) ds) (uCircOfCB c0, List.ofFn cw0, List.ofFn aw0) =
        let res := buildMonomial.applyVar X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0 r hr
        (uCircOfCB res.1.1, List.ofFn res.1.2.1, List.ofFn res.1.2.2) := by
    intro k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0 r
    induction r with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      have hz := nat_brecOn_zero_eq (buildMonomial.applyVar X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0)
        (buildMonomial.applyVar._f X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0) (fun _ => by delta buildMonomial.applyVar; rfl)
      conv_rhs => rw [hz]; delta buildMonomial.applyVar._f
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have ⟨b_av, hb_av⟩ := nat_brecOn_succ_eq (buildMonomial.applyVar X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0)
        (buildMonomial.applyVar._f X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0) (fun _ => by delta buildMonomial.applyVar; rfl) r
      have hstep := congrFun hb_av hr
      conv at hstep =>
        rhs
        delta buildMonomial.applyVar._f
        whnf
      dsimp (config := { iota := false, beta := false, zeta := false, proj := true }) only [] at hstep
      split at hstep
      rename_i cb1 cw1 aw1 ext1 hcw1 haw1 hcorC1 hcorA1 hrec
      rw [hrec]
      dsimp (config := { zeta := true, zetaDelta := false, beta := true, iota := false, proj := true }) only [] at hstep
      split at hstep; rename_i cb2 wSel ext2 ltSel corSel heq2
      split at hstep; rename_i cb3 wPow ext3 ltPow corPow heq3
      split at hstep; rename_i cb4 wMul1 ext4 ltMul1 corMul1 heq4
      split at hstep; rename_i cb5 wD ext5 ltD corD heq5
      split at hstep; rename_i cb6 wMul2 ext6 ltMul2 corMul2 heq6
      split at hstep; rename_i cb7 wOdd ext7 ltOdd corOdd heq7
      split at hstep; rename_i cb8 wCarry ext8 ltCarry corCarry heq8
      split at hstep; rename_i cb9 wIfSel ext9 ltIfSel corIfSel heq9
      split at hstep; rename_i cb10 cwNext ext10 ltcwNext corcwNext heq10
      split at hstep; rename_i cb11 wTog ext11 ltTog corTog heq11
      split at hstep; rename_i cb12 wAlphaNew ext12 ltAlphaNew corAlphaNew heq12
      have h2cb : uCircOfCB cb2 = uCircOfCB cb1 :=
        (congrArg (uCircOfCB ∘ WireResult.cb') heq2).symm.trans (congrArg uCircOfCB (uCircOfCB_mkInput_cb _ _))
      have h2w : wSel = k * X.m + r :=
        (congrArg WireResult.wire heq2).symm.trans (uCircOfCB_mkInput_wire _ _)
      have h3cb : uCircOfCB cb3 = (uConstNat (uCircOfCB cb1) W ((X.pairs ⟨r, hr⟩).normSq ^ (mon.exps ⟨k, hk⟩ / 2))).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_cb, h2cb]
      have h3w : List.ofFn wPow = (uConstNat (uCircOfCB cb1) W ((X.pairs ⟨r, hr⟩).normSq ^ (mon.exps ⟨k, hk⟩ / 2))).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_wires, h2cb]
      have h4cb : uCircOfCB cb4 = (cbUMulVec (uCircOfCB cb3) (List.ofFn cw1) (List.ofFn wPow)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_cb]
      have h4w : List.ofFn wMul1 = (cbUMulVec (uCircOfCB cb3) (List.ofFn cw1) (List.ofFn wPow)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_wires]
      have h5cb : uCircOfCB cb5 = (uConstNat (uCircOfCB cb4) W (X.pairs ⟨r, hr⟩).normSq).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq5; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_cb]
      have h5w : List.ofFn wD = (uConstNat (uCircOfCB cb4) W (X.pairs ⟨r, hr⟩).normSq).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq5; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_wires]
      have h6cb : uCircOfCB cb6 = (cbUMulVec (uCircOfCB cb5) (List.ofFn wMul1) (List.ofFn wD)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq6; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_cb]
      have h6w : List.ofFn wMul2 = (cbUMulVec (uCircOfCB cb5) (List.ofFn wMul1) (List.ofFn wD)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq6; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_wires]
      have h7cb : uCircOfCB cb7 = (uConst (uCircOfCB cb6) (mon.exps ⟨k, hk⟩ % 2 == 1)).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq7; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConst_cb]
      have h7w : wOdd = (uConst (uCircOfCB cb6) (mon.exps ⟨k, hk⟩ % 2 == 1)).2 := by
        have h := congrArg WireResult.wire heq7; dsimp only at h; rw [← h, uCircOfCB_mkConst_wire]
      have h8cb : uCircOfCB cb8 = (uAnd (uCircOfCB cb7) wOdd (aw1 ⟨r, hr⟩)).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq8; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAnd_cb]
      have h8w : wCarry = (uAnd (uCircOfCB cb7) wOdd (aw1 ⟨r, hr⟩)).2 := by
        have h := congrArg WireResult.wire heq8; dsimp only at h; rw [← h, uCircOfCB_mkAnd_wire]
      have h9cb : uCircOfCB cb9 = (uMuxVec (uCircOfCB cb8) wCarry (List.ofFn wMul2) (List.ofFn wMul1)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq9; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_cb]
      have h9w : List.ofFn wIfSel = (uMuxVec (uCircOfCB cb8) wCarry (List.ofFn wMul2) (List.ofFn wMul1)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq9; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_wires]
      have h10cb : uCircOfCB cb10 = (uMuxVec (uCircOfCB cb9) wSel (List.ofFn wIfSel) (List.ofFn cw1)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq10; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_cb]
      have h10w : List.ofFn cwNext = (uMuxVec (uCircOfCB cb9) wSel (List.ofFn wIfSel) (List.ofFn cw1)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq10; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_wires]
      have h11cb : uCircOfCB cb11 = (uAnd (uCircOfCB cb10) wSel wOdd).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq11; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAnd_cb]
      have h11w : wTog = (uAnd (uCircOfCB cb10) wSel wOdd).2 := by
        have h := congrArg WireResult.wire heq11; dsimp only at h; rw [← h, uCircOfCB_mkAnd_wire]
      have h12cb : uCircOfCB cb12 = (cbUXor (uCircOfCB cb11) (aw1 ⟨r, hr⟩) wTog).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq12; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkXor_cb]
      have h12w : wAlphaNew = (cbUXor (uCircOfCB cb11) (aw1 ⟨r, hr⟩) wTog).2 := by
        have h := congrArg WireResult.wire heq12; dsimp only at h; rw [← h, uCircOfCB_mkXor_wire]
      dsimp only []
      rw [hstep]
      dsimp only [uApplyVarStep]
      have hrlt : r < X.m := hr
      rw [hdsGet r hrlt, show (List.ofFn aw1).getD r 0 = aw1 ⟨r, hrlt⟩ by simp [List.getD_eq_getElem?_getD, hrlt]]
      rw [hOfFnSet aw1 r hrlt]
      simp only [h12cb, h12w, h11cb, h11w, h10cb, h10w, h9cb, h9w, h8cb, h8w, h7cb, h7w, h6cb, h6w, h5cb, h5w, h4cb, h4w, h3cb, h3w, h2w]
  have hLV : ∀ (k : ℕ) (hk : k ≤ X.n),
      (List.range k).foldl (uLoopVarsStep X.m X.n W ds (uMonOf mon).2)
        ((uConst (uConstNat (uCircOfCB cb) W (intToTwosNat W mon.coeff)).1 false).1,
         (uConstNat (uCircOfCB cb) W (intToTwosNat W mon.coeff)).2,
         List.replicate X.m (uConst (uConstNat (uCircOfCB cb) W (intToTwosNat W mon.coeff)).1 false).2) =
        let res := buildMonomial.loopVars X hm W cb mon (buildMonomial.applyVar X hm W mon) k hk
        (uCircOfCB res.1.1, List.ofFn res.1.2.1, List.ofFn res.1.2.2) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [List.range_zero, List.foldl_nil]
      have hz := nat_brecOn_zero_eq (buildMonomial.loopVars X hm W cb mon (buildMonomial.applyVar X hm W mon))
        (buildMonomial.loopVars._f X hm W cb mon (buildMonomial.applyVar X hm W mon)) (fun _ => by delta buildMonomial.loopVars; rfl)
      conv_rhs => rw [hz]; delta buildMonomial.loopVars._f
      dsimp only []
      simp only [uCircOfCB_mkConstVec_cb, uCircOfCB_mkConstVec_wires, uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire, List.ofFn_const]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have ⟨b_lv, hb_lv⟩ := nat_brecOn_succ_eq (buildMonomial.loopVars X hm W cb mon (buildMonomial.applyVar X hm W mon))
        (buildMonomial.loopVars._f X hm W cb mon (buildMonomial.applyVar X hm W mon)) (fun _ => by delta buildMonomial.loopVars; rfl) k
      have hstep := congrFun hb_lv hk
      conv at hstep =>
        rhs
        delta buildMonomial.loopVars._f
        whnf
      dsimp (config := { iota := false, beta := false, zeta := false, proj := true }) only [] at hstep
      split at hstep
      rename_i cb1 cw1 aw1 ext1 hcw1 haw1 hcorC1 hcorA1 hrec
      rw [hrec]
      dsimp (config := { zeta := true, zetaDelta := false, beta := true, iota := false, proj := true }) only [] at hstep
      split at hstep; rename_i cb2 wSgn ext2 ltSgn corSgn heq2
      split at hstep; rename_i cb3 cwNeg ext3 ltNeg corNeg heq3
      split at hstep; rename_i cb4 wOdd ext4 ltOdd corOdd heq4
      split at hstep; rename_i cb5 wNotSgn ext5 ltNotSgn corNotSgn heq5
      split at hstep; rename_i cb6 wFlip ext6 ltFlip corFlip heq6
      split at hstep; rename_i cb7 cwSigned ext7 ltSigned corSigned heq7
      split at hstep; rename_i cb8 cwF awF ext8 ltC8 ltA8 corC8 corA8 heq8
      have h2cb : uCircOfCB cb2 = uCircOfCB cb1 :=
        (congrArg (uCircOfCB ∘ WireResult.cb') heq2).symm.trans (congrArg uCircOfCB (uCircOfCB_mkInput_cb _ _))
      have h2w : wSgn = X.n * X.m + k :=
        (congrArg WireResult.wire heq2).symm.trans (uCircOfCB_mkInput_wire _ _)
      have h3cb : uCircOfCB cb3 = (cbUNegTwosVec (uCircOfCB cb1) (List.ofFn cw1)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkNegTwosVec_cb, h2cb]
      have h3w : List.ofFn cwNeg = (cbUNegTwosVec (uCircOfCB cb1) (List.ofFn cw1)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkNegTwosVec_wires, h2cb]
      have h4cb : uCircOfCB cb4 = (uConst (uCircOfCB cb3) (mon.exps ⟨k, hk⟩ % 2 == 1)).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConst_cb]
      have h4w : wOdd = (uConst (uCircOfCB cb3) (mon.exps ⟨k, hk⟩ % 2 == 1)).2 := by
        have h := congrArg WireResult.wire heq4; dsimp only at h; rw [← h, uCircOfCB_mkConst_wire]
      have h5cb : uCircOfCB cb5 = (uNot (uCircOfCB cb4) wSgn).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq5; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkNot_cb]
      have h5w : wNotSgn = (uNot (uCircOfCB cb4) wSgn).2 := by
        have h := congrArg WireResult.wire heq5; dsimp only at h; rw [← h, uCircOfCB_mkNot_wire]
      have h6cb : uCircOfCB cb6 = (uAnd (uCircOfCB cb5) wOdd wNotSgn).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq6; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAnd_cb]
      have h6w : wFlip = (uAnd (uCircOfCB cb5) wOdd wNotSgn).2 := by
        have h := congrArg WireResult.wire heq6; dsimp only at h; rw [← h, uCircOfCB_mkAnd_wire]
      have h7cb : uCircOfCB cb7 = (uMuxVec (uCircOfCB cb6) wFlip (List.ofFn cwNeg) (List.ofFn cw1)).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq7; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_cb]
      have h7w : List.ofFn cwSigned = (uMuxVec (uCircOfCB cb6) wFlip (List.ofFn cwNeg) (List.ofFn cw1)).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq7; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_wires]
      dsimp only []
      rw [hstep]
      dsimp only [uLoopVarsStep, uApplyVar]
      have hklt : k < X.n := hk
      rw [hExpsGet k hklt]
      have h8 := congrArg (fun res => (uCircOfCB res.1.1, List.ofFn res.1.2.1, List.ofFn res.1.2.2)) heq8
      rw [← hAV k hk] at h8
      dsimp only at h8
      rw [← h8]
      simp only [h7cb, h7w, h6cb, h6w, h5cb, h5w, h4cb, h4w, h3cb, h3w, h2w]
  unfold uBuildMonomial uLoopVars buildMonomial; dsimp only []
  have hCoeff : (uMonOf mon).1 = mon.coeff := rfl
  rw [hCoeff, hLV X.n le_rfl]
  rcases buildMonomial.loopVars X hm W cb mon (buildMonomial.applyVar X hm W mon) X.n le_rfl with
    ⟨⟨cb1, cw1, aw1⟩, ext1, hcw1, haw1, hcorC1, hcorA1⟩
  dsimp only []
  rw [uCircOfCB_buildRadicand X hm W cb1 mon aw1 haw1 (fun w hv e => by have h := hcorA1 w hv e (haw1 e); dsimp only at h; rw [h]; rfl)]
  rcases buildRadicand X hm W cb1 mon aw1 haw1 (fun w hv e => by have h := hcorA1 w hv e (haw1 e); dsimp only at h; rw [h]; rfl) with ⟨⟨cb2, rw2⟩, _, _, _⟩
  rfl

/-! ### 2C.4. Polynomial Terms Compilation (`uBuildPolyTerms`) -/

def uBuildPolyTermsStep (m n W : ℕ) (ds : List ℕ)
    (st : UCirc × List (List ℕ) × List (List ℕ) × List (List ℕ)) (mon : UMon) :
    UCirc × List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  let r := uBuildMonomial m n W ds st.1 mon
  (r.1, r.2.1 :: st.2.1, r.2.2.1 :: st.2.2.1, r.2.2.2 :: st.2.2.2)

def uBuildPolyTerms (m n W : ℕ) (ds : List ℕ) (c : UCirc) (f : UPoly) :
    UCirc × List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  let r := f.foldl (uBuildPolyTermsStep m n W ds) (c, [], [], [])
  (r.1, r.2.1.reverse, r.2.2.1.reverse, r.2.2.2.reverse)

lemma uBuildPolyTerms_foldl_enc_le (m n W : ℕ) (ds : List ℕ) (f : UPoly)
    (st : UCirc × List (List ℕ) × List (List ℕ) × List (List ℕ))
    (hcwL : ∀ l ∈ st.2.1, l.length = W) (hawL : ∀ l ∈ st.2.2.1, l.length = m) (hrwL : ∀ l ∈ st.2.2.2, l.length = W)
    (hcwM : ∀ l ∈ st.2.1, ∀ w ∈ l, w < uNumWires st.1)
    (hawM : ∀ l ∈ st.2.2.1, ∀ w ∈ l, w < uNumWires st.1)
    (hrwM : ∀ l ∈ st.2.2.2, ∀ w ∈ l, w < uNumWires st.1) :
    let res := f.foldl (uBuildPolyTermsStep m n W ds) st
    let Gmon := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    let G := f.length * Gmon
    res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + G ∧
    res.2.1.length = st.2.1.length + f.length ∧
    res.2.2.1.length = st.2.2.1.length + f.length ∧
    res.2.2.2.length = st.2.2.2.length + f.length ∧
    (∀ l ∈ res.2.1, l.length = W) ∧ (∀ l ∈ res.2.2.1, l.length = m) ∧ (∀ l ∈ res.2.2.2, l.length = W) ∧
    (∀ l ∈ res.2.1, ∀ w ∈ l, w < uNumWires st.1 + G) ∧
    (∀ l ∈ res.2.2.1, ∀ w ∈ l, w < uNumWires st.1 + G) ∧
    (∀ l ∈ res.2.2.2, ∀ w ∈ l, w < uNumWires st.1 + G) ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  induction f generalizing st with
  | nil =>
    exact ⟨rfl, by simp, by simp, by simp, by simp, hcwL, hawL, hrwL,
      by simpa using hcwM, by simpa using hawM, by simpa using hrwM, by simp⟩
  | cons mon tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    set Gmon := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    set r1 := uBuildMonomial m n W ds st.1 mon
    obtain ⟨h1a, h1b, h1l1, h1l2, h1l3, h1m1, h1m2, h1m3, h1e⟩ := uBuildMonomial_enc_le m n W ds st.1 mon
    change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b
    change r1.2.1.length = _ at h1l1; change r1.2.2.1.length = _ at h1l2; change r1.2.2.2.length = _ at h1l3
    change ∀ w ∈ r1.2.1, w < uNumWires st.1 + Gmon at h1m1
    change ∀ w ∈ r1.2.2.1, w < uNumWires st.1 + Gmon at h1m2
    change ∀ w ∈ r1.2.2.2, w < uNumWires st.1 + Gmon at h1m3
    change (encUCirc r1.1).length ≤ (encUCirc st.1).length + Gmon * (4 * natBitLen (uNumWires st.1 + Gmon) + 14) at h1e
    have hnw1 : uNumWires r1.1 = uNumWires st.1 + Gmon := by unfold uNumWires; omega
    set st1 : UCirc × List (List ℕ) × List (List ℕ) × List (List ℕ) := (r1.1, r1.2.1 :: st.2.1, r1.2.2.1 :: st.2.2.1, r1.2.2.2 :: st.2.2.2)
    have hstep := ih st1
      (fun l hl => by rcases List.mem_cons.mp hl with rfl | h; exact h1l1; exact hcwL l h)
      (fun l hl => by rcases List.mem_cons.mp hl with rfl | h; exact h1l2; exact hawL l h)
      (fun l hl => by rcases List.mem_cons.mp hl with rfl | h; exact h1l3; exact hrwL l h)
      (fun l hl w hw => by rw [hnw1]; rcases List.mem_cons.mp hl with rfl | h; exact h1m1 w hw; have := hcwM l h w hw; omega)
      (fun l hl w hw => by rw [hnw1]; rcases List.mem_cons.mp hl with rfl | h; exact h1m2 w hw; have := hawM l h w hw; omega)
      (fun l hl w hw => by rw [hnw1]; rcases List.mem_cons.mp hl with rfl | h; exact h1m3 w hw; have := hrwM l h w hw; omega)
    rcases hstep with ⟨h2a, h2b, h2l1, h2l2, h2l3, h2cwL, h2awL, h2rwL, h2m1, h2m2, h2m3, h2e⟩
    dsimp only [st1] at h2a h2b h2l1 h2l2 h2l3 h2cwL h2awL h2rwL h2m1 h2m2 h2m3 h2e
    simp only [List.length_cons] at h2l1 h2l2 h2l3
    have hGeq : Gmon + tl.length * Gmon = (tl.length + 1) * Gmon := by ring
    dsimp only [uBuildPolyTermsStep]
    set res := tl.foldl (uBuildPolyTermsStep m n W ds) (r1.1, r1.2.1 :: st.2.1, r1.2.2.1 :: st.2.2.1, r1.2.2.2 :: st.2.2.2)
    change res.1.1 = _ at h2a; change res.1.2.1 = _ at h2b
    change res.2.1.length = _ at h2l1; change res.2.2.1.length = _ at h2l2; change res.2.2.2.length = _ at h2l3
    change res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + (tl.length + 1) * Gmon ∧
      res.2.1.length = st.2.1.length + (tl.length + 1) ∧
      res.2.2.1.length = st.2.2.1.length + (tl.length + 1) ∧
      res.2.2.2.length = st.2.2.2.length + (tl.length + 1) ∧ _
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      h2cwL, h2awL, h2rwL,
      fun l hl w hw => by have := h2m1 l hl w hw; omega,
      fun l hl w hw => by have := h2m2 l hl w hw; omega,
      fun l hl w hw => by have := h2m3 l hl w hw; omega, ?_⟩
    have htot := uCirc_enc_step_add h1e h2e (B := natBitLen (uNumWires st.1 + (tl.length + 1) * Gmon)) (C := 14)
      (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at htot; exact htot

lemma uBuildPolyTerms_enc_le (m n W : ℕ) (ds : List ℕ) (c : UCirc) (f : UPoly) :
    let res := uBuildPolyTerms m n W ds c f
    let Gmon := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    let G := f.length * Gmon
    res.1.1 = c.1 ∧ res.1.2.1 = c.2.1 + G ∧
    res.2.1.length = f.length ∧ res.2.2.1.length = f.length ∧ res.2.2.2.length = f.length ∧
    (∀ l ∈ res.2.1, l.length = W) ∧ (∀ l ∈ res.2.2.1, l.length = m) ∧ (∀ l ∈ res.2.2.2, l.length = W) ∧
    (∀ l ∈ res.2.1, ∀ w ∈ l, w < uNumWires c + G) ∧
    (∀ l ∈ res.2.2.1, ∀ w ∈ l, w < uNumWires c + G) ∧
    (∀ l ∈ res.2.2.2, ∀ w ∈ l, w < uNumWires c + G) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold uBuildPolyTerms; dsimp only
  obtain ⟨ha, hb, hl1, hl2, hl3, hcwL, hawL, hrwL, hm1, hm2, hm3, he⟩ :=
    uBuildPolyTerms_foldl_enc_le m n W ds f (c, [], [], [])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨ha, hb, by simpa using hl1, by simpa using hl2, by simpa using hl3,
    fun l hl => hcwL l (List.mem_reverse.mp hl),
    fun l hl => hawL l (List.mem_reverse.mp hl),
    fun l hl => hrwL l (List.mem_reverse.mp hl),
    fun l hl => hm1 l (List.mem_reverse.mp hl),
    fun l hl => hm2 l (List.mem_reverse.mp hl),
    fun l hl => hm3 l (List.mem_reverse.mp hl), he⟩

lemma uBuildPolyTerms_polyTM :
    PolyTM
      (encProd (encProd encUnary (encProd encUnary (encProd encUnary (encList encNat))))
        (encProd encUCirc encUPoly))
      (encProd encUCirc (encProd (encList (encList encNat)) (encProd (encList (encList encNat)) (encList (encList encNat)))))
      (fun p => uBuildPolyTerms p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  let eEnv := encProd encUnary (encProd encUnary (encProd encUnary (encList encNat)))
  let eIn := encProd eEnv (encProd encUCirc encUPoly)
  let eL := encList encNat
  let eLL := encList eL
  let eS := encProd encUCirc (encProd eLL (encProd eLL eLL))
  have hStep : PolyTM (encProd eEnv (encProd eS encUMon)) eS
      (fun t => uBuildPolyTermsStep t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 t.2.2) := by
    have hM : PolyTM (encProd eEnv (encProd eS encUMon)) (encProd encUCirc (encProd eL (encProd eL eL)))
        (fun t => uBuildMonomial t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1.1 t.2.2) :=
      PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.snd_of PolyTM.snd)))
        uBuildMonomial_polyTM
    exact PolyTM.pair (PolyTM.fst_of hM)
      (PolyTM.pair
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hM)) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)))) (PolyTM.listCons eL))
        (PolyTM.pair
          (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hM))) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))))) (PolyTM.listCons eL))
          (PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hM))) (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))))) (PolyTM.listCons eL))))
  have hInit : PolyTM eIn eS (fun p => (p.2.1, ([], ([], [])))) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.const eIn eLL []) (PolyTM.pair (PolyTM.const eIn eLL []) (PolyTM.const eIn eLL [])))
  let B : Polynomial ℕ := Polynomial.C 300000 * Polynomial.X ^ 6 + Polynomial.C 300000 * Polynomial.X ^ 5 +
    Polynomial.C 300000 * Polynomial.X ^ 4 + Polynomial.C 300000 * Polynomial.X ^ 3 +
    Polynomial.C 300000 * Polynomial.X ^ 2 + Polynomial.C 300000 * Polynomial.X + Polynomial.C 50000
  have hFold : PolyTM eIn eS (fun p => p.2.2.foldl (uBuildPolyTermsStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (p.2.1, ([], ([], [])))) :=
    PolyTM.listFoldl_on splitEncUMon PolyTM.fst hInit (PolyTM.snd_of PolyTM.snd) hStep B (fun p k _ => by
      set N := (eIn p).length
      have hm : p.1.1 ≤ N := le_trans (by simp [encUnary]) (le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))
      have hn : p.1.2.1 ≤ N := le_trans (by simp [encUnary])
        (le_trans (left_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p)))
      have hW : p.1.2.2.1 ≤ N := le_trans (by simp [encUnary])
        (le_trans (left_le_encProd_length encUnary _ p.1.2.2)
          (le_trans (right_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))))
      have hds : p.1.2.2.2.length ≤ N := le_trans (by have := encList_length_ge encNat p.1.2.2.2; omega)
        (le_trans (right_le_encProd_length encUnary _ p.1.2.2)
          (le_trans (right_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))))
      have hc : (encUCirc p.2.1).length ≤ N :=
        le_trans (left_le_encProd_length encUCirc encUPoly p.2) (right_le_encProd_length eEnv _ p)
      have hf : (p.2.2.take k).length ≤ N := by
        have h1 : (p.2.2.take k).length ≤ p.2.2.length := by simp [List.length_take]
        have h2 : p.2.2.length + 1 ≤ (encList encUMon p.2.2).length := encList_length_ge encUMon p.2.2
        have h3 : (encUPoly p.2.2).length ≤ N :=
          le_trans (right_le_encProd_length encUCirc encUPoly p.2) (right_le_encProd_length eEnv _ p)
        dsimp only [encUPoly] at h3; omega
      have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
      set r := (p.2.2.take k).foldl (uBuildPolyTermsStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (p.2.1, ([], ([], [])))
      obtain ⟨_, _, hl1, hl2, hl3, hcwL, hawL, hrwL, hm1, hm2, hm3, he_r⟩ :=
        uBuildPolyTerms_foldl_enc_le p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 (p.2.2.take k) (p.2.1, [], [], [])
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      change r.2.1.length = 0 + (p.2.2.take k).length at hl1
      change r.2.2.1.length = 0 + (p.2.2.take k).length at hl2
      change r.2.2.2.length = 0 + (p.2.2.take k).length at hl3
      set Gmon := (p.1.2.2.1 + 1) + p.1.2.1 * ((28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1 + 3) + p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10)) +
        (p.1.2.2.1 + p.1.2.2.2.length * (28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1))
      set G := (p.2.2.take k).length * Gmon
      have hW2 : p.1.2.2.1 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hW 2
      have hGmon_le : Gmon ≤ 56 * N ^ 4 + 78 * N ^ 3 + 32 * N ^ 2 + 5 * N + 1 := by
        have h1 : 56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10 ≤ 56 * N ^ 2 + 22 * N + 10 := by omega
        have h2 : p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10) ≤ N * (56 * N ^ 2 + 22 * N + 10) := Nat.mul_le_mul hm h1
        have h2r : N * (56 * N ^ 2 + 22 * N + 10) = 56 * N ^ 3 + 22 * N ^ 2 + 10 * N := by ring
        have h3 : (28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1 + 3) + p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10) ≤
            56 * N ^ 3 + 50 * N ^ 2 + 21 * N + 3 := by omega
        have h4 : p.1.2.1 * ((28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1 + 3) + p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10)) ≤
            N * (56 * N ^ 3 + 50 * N ^ 2 + 21 * N + 3) := Nat.mul_le_mul hn h3
        have h4r : N * (56 * N ^ 3 + 50 * N ^ 2 + 21 * N + 3) = 56 * N ^ 4 + 50 * N ^ 3 + 21 * N ^ 2 + 3 * N := by ring
        have h5 : 28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1 ≤ 28 * N ^ 2 + 11 * N := by omega
        have h6 : p.1.2.2.2.length * (28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1) ≤ N * (28 * N ^ 2 + 11 * N) := Nat.mul_le_mul hds h5
        have h6r : N * (28 * N ^ 2 + 11 * N) = 28 * N ^ 3 + 11 * N ^ 2 := by ring
        dsimp only [Gmon]; omega
      have hG_le : G ≤ 56 * N ^ 5 + 78 * N ^ 4 + 32 * N ^ 3 + 5 * N ^ 2 + N := by
        have h1 := Nat.mul_le_mul hf hGmon_le
        have h2 : N * (56 * N ^ 4 + 78 * N ^ 3 + 32 * N ^ 2 + 5 * N + 1) = 56 * N ^ 5 + 78 * N ^ 4 + 32 * N ^ 3 + 5 * N ^ 2 + N := by ring
        dsimp only [G]; omega
      have hblG : natBitLen (uNumWires p.2.1 + G) ≤ 12 * N + 40 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.1) G
        have h2 : G ≤ (N + 1) * (N + 1) * ((N + 1) * ((N + 1) * (56 * (N + 1)))) := by
          have hring : (N + 1) * (N + 1) * ((N + 1) * ((N + 1) * (56 * (N + 1)))) =
              56 * N ^ 5 + 280 * N ^ 4 + 560 * N ^ 3 + 560 * N ^ 2 + 280 * N + 56 := by ring
          omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) ((N + 1) * ((N + 1) * (56 * (N + 1))))
        have h5 := natBitLen_mul_le' (N + 1) (N + 1)
        have h6 := natBitLen_mul_le' (N + 1) ((N + 1) * (56 * (N + 1)))
        have h7 := natBitLen_mul_le' (N + 1) (56 * (N + 1))
        have h8 := natBitLen_mul_le' 56 (N + 1)
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h56 : natBitLen 56 = 6 := by unfold natBitLen; norm_num
        omega
      have he_r' : (encUCirc r.1).length ≤ N + (56 * N ^ 5 + 78 * N ^ 4 + 32 * N ^ 3 + 5 * N ^ 2 + N) * (4 * (12 * N + 40) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2.1 + G) + 14 ≤ 4 * (12 * N + 40) + 14 by omega)
        have he_r1 : (encUCirc r.1).length ≤ (encUCirc p.2.1).length + G * (4 * natBitLen (uNumWires p.2.1 + G) + 14) := he_r
        linarith only [he_r1, hmul, hc]
      have hLL_bd : ∀ (Ls : List (List ℕ)), Ls.length ≤ N → (∀ l ∈ Ls, l.length ≤ N) →
          (∀ l ∈ Ls, ∀ w ∈ l, w < uNumWires p.2.1 + G) →
          (encList (encList encNat) Ls).length ≤ N * (N * (2 * (12 * N + 40) + 2) + 2) + 1 := by
        intro Ls hLs hll hlm
        have h1 := encList_length_le_of_forall (encList encNat) Ls (N * (2 * (12 * N + 40) + 2) + 1) (fun l hl => by
          have h2 := encList_length_le_of_forall encNat l (2 * (12 * N + 40) + 1) (fun w hw => by
            have := encNat_length_le w; have := natBitLen_mono' (le_of_lt (hlm l hl w hw)); omega)
          have hm := Nat.mul_le_mul (hll l hl) (le_refl (2 * (12 * N + 40) + 2))
          linarith only [h2, hm])
        have hm := Nat.mul_le_mul hLs (le_refl (N * (2 * (12 * N + 40) + 2) + 2))
        linarith only [h1, hm]
      have hcw_bd := hLL_bd r.2.1 (by omega) (fun l hl => by have := hcwL l hl; omega) hm1
      have haw_bd := hLL_bd r.2.2.1 (by omega) (fun l hl => by have := hawL l hl; omega) hm2
      have hrw_bd := hLL_bd r.2.2.2 (by omega) (fun l hl => by have := hrwL l hl; omega) hm3
      have hp1 := encProd_length encUCirc (encProd eLL (encProd eLL eLL)) r
      have hp2 := encProd_length eLL (encProd eLL eLL) r.2
      have hp3 := encProd_length eLL eLL r.2.2
      have hB : B.eval N = 300000 * N ^ 6 + 300000 * N ^ 5 + 300000 * N ^ 4 + 300000 * N ^ 3 +
          300000 * N ^ 2 + 300000 * N + 50000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS, eLL, eL] at hp1 hp2 hp3 ⊢; rw [hp1, hp2, hp3, hB]
      have hr1 : (56 * N ^ 5 + 78 * N ^ 4 + 32 * N ^ 3 + 5 * N ^ 2 + N) * (4 * (12 * N + 40) + 14) =
          2688 * N ^ 6 + 13488 * N ^ 5 + 15108 * N ^ 4 + 5808 * N ^ 3 + 918 * N ^ 2 + 174 * N := by ring
      have hr2 : N * (N * (2 * (12 * N + 40) + 2) + 2) = 24 * N ^ 3 + 82 * N ^ 2 + 2 * N := by ring
      rw [hr1] at he_r'; rw [hr2] at hcw_bd haw_bd hrw_bd
      omega)
  have hRev : PolyTM eS eS (fun r => (r.1, (r.2.1.reverse, (r.2.2.1.reverse, r.2.2.2.reverse)))) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.pair (PolyTM.comp' (PolyTM.fst_of PolyTM.snd) (PolyTM.listReverse (splitEncList splitEncNat)))
        (PolyTM.pair (PolyTM.comp' (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.listReverse (splitEncList splitEncNat)))
          (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.listReverse (splitEncList splitEncNat)))))
  exact PolyTM.of_eq (fun _ => rfl) (hFold.comp' hRev)

lemma uCircOfCB_buildPolyTerms (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n) :
    uBuildPolyTerms X.m X.n W ((List.ofFn X.pairs).map IntVec2.normSq) (uCircOfCB cb) (uPolyOf f) =
      let pt := buildPolyTerms X hm W cb f
      (uCircOfCB pt.cb',
       List.ofFn (fun t => List.ofFn (pt.coeffW t)),
       List.ofFn (fun t => List.ofFn (pt.alphaW t)),
       List.ofFn (fun t => List.ofFn (pt.radW t))) := by
  set ds := (List.ofFn X.pairs).map IntVec2.normSq
  have hOfFnSnoc : ∀ {α : Type} (k : ℕ) (g1 : Fin k → α) (v : α),
      v :: (List.ofFn g1).reverse = (List.ofFn (fun t : Fin (k + 1) => if h : t.1 < k then g1 ⟨t.1, h⟩ else v)).reverse := by
    intro α k g1 v
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    · simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    · congr 1; apply congrArg List.ofFn; funext i; simp [i.2]
  have hGo : ∀ (k : ℕ) (hk : k ≤ f.length),
      ((uPolyOf f).take k).foldl (uBuildPolyTermsStep X.m X.n W ds) (uCircOfCB cb, [], [], []) =
        let res := buildPolyTerms.go X hm W cb f k hk
        (uCircOfCB res.1.1,
         (List.ofFn (fun t => List.ofFn (res.1.2.1 t))).reverse,
         (List.ofFn (fun t => List.ofFn (res.1.2.2.1 t))).reverse,
         (List.ofFn (fun t => List.ofFn (res.1.2.2.2 t))).reverse) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      have hz := nat_brecOn_zero_eq (buildPolyTerms.go X hm W cb f) (buildPolyTerms.go._f X hm W cb f) (fun _ => by delta buildPolyTerms.go; rfl)
      conv_rhs => rw [hz]; delta buildPolyTerms.go._f
      rfl
    | succ k ih =>
      intro hk
      have htk : (uPolyOf f).take (k + 1) = (uPolyOf f).take k ++ [uMonOf (f[k]'hk)] := by
        have hlen : k < (uPolyOf f).length := by simp [uPolyOf]; omega
        rw [List.take_succ_eq_append_getElem hlen]; simp [uPolyOf]
        rfl
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have ⟨b_go, hb_go⟩ := nat_brecOn_succ_eq (buildPolyTerms.go X hm W cb f) (buildPolyTerms.go._f X hm W cb f) (fun _ => by delta buildPolyTerms.go; rfl) k
      conv_rhs =>
        rw [hb_go]
        delta buildPolyTerms.go._f
      dsimp only []
      rcases buildPolyTerms.go X hm W cb f k (by omega) with ⟨⟨cb1, cw1, aw1, rw1⟩, _, _, _, _, _, _, _⟩
      dsimp only [uBuildPolyTermsStep]
      rw [uCircOfCB_buildMonomial X hm W cb1 (f[k]'hk)]
      rcases buildMonomial X hm W cb1 (f[k]'hk) with ⟨cb2, cwM, awM, rwM, _, _, _, _, _, _, _⟩
      dsimp only []
      have h1 := hOfFnSnoc k (fun t => List.ofFn (cw1 t)) (List.ofFn cwM)
      have h2 := hOfFnSnoc k (fun t => List.ofFn (aw1 t)) (List.ofFn awM)
      have h3 := hOfFnSnoc k (fun t => List.ofFn (rw1 t)) (List.ofFn rwM)
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only []; rw [h1]; exact congrArg List.reverse (congrArg List.ofFn (funext fun t => by by_cases h : t.1 < k <;> simp [h]))
      · dsimp only []; rw [h2]; exact congrArg List.reverse (congrArg List.ofFn (funext fun t => by by_cases h : t.1 < k <;> simp [h]))
      · dsimp only []; rw [h3]; exact congrArg List.reverse (congrArg List.ofFn (funext fun t => by by_cases h : t.1 < k <;> simp [h]))
  unfold uBuildPolyTerms buildPolyTerms; dsimp only []
  have htake : (uPolyOf f).take f.length = uPolyOf f := by
    rw [List.take_of_length_le]; simp [uPolyOf]
  rw [← htake, hGo f.length le_rfl]
  rcases buildPolyTerms.go X hm W cb f f.length le_rfl with ⟨⟨cbF, cwF, awF, rwF⟩, _, _, _, _, _, _, _⟩
  simp only [List.reverse_reverse]

/-! ### 2C.5. Exact-Zero Circuit Compilation (`uBuildExactZero`) -/

lemma cbUSqrtVec_enc_le' (c : UCirc) (a : List ℕ) :
    let W := a.length
    let r := cbUSqrtVec c a
    let G := W + W * (120 * W ^ 2 + 400 * W + 300)
    r.1.1 = c.1 ∧ r.1.2.1 ≤ c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold cbUSqrtVec; exact cbUSqrtVec_enc_le c a a.length

lemma uCirc_enc_mono_G {e0 e1 nw G G' B C : ℕ}
    (h : e1 ≤ e0 + G * (4 * natBitLen (nw + G) + C)) (hGG : G ≤ G') (hB : natBitLen (nw + G') ≤ B) (hC : C ≤ 14) :
    e1 ≤ e0 + G' * (4 * B + 14) := by
  have h1 : natBitLen (nw + G) ≤ B := le_trans (natBitLen_mono' (by omega)) hB
  have h2 : G * (4 * natBitLen (nw + G) + C) ≤ G' * (4 * B + 14) := Nat.mul_le_mul hGG (by omega)
  omega

lemma list_getD_length_le {α : Type*} (L : List (List α)) (i M : ℕ) (hL : ∀ l ∈ L, l.length ≤ M) :
    (L.getD i []).length ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => simp
  | some l => exact hL l (List.mem_of_getElem? h)

lemma encList_getD_length_le {α : Type} (e : α → List Bool) (L : List (List α)) (i : ℕ) :
    (L.getD i []).length ≤ (encList (encList e) L).length := by
  apply list_getD_length_le L i (encList (encList e) L).length
  intro l hl
  have h1 : l.length + 1 ≤ (encList e l).length := encList_length_ge e l
  have h2 : (encList e l).length ≤ (encList (encList e) L).length := encList_mem_length_le (encList e) hl
  omega

def uAccGroupStep (coeffWs radWs : List (List ℕ)) (radS : List ℕ) (st : UCirc × List ℕ) (t : ℕ) : UCirc × List ℕ :=
  let radT := radWs.getD t []
  let coeffT := coeffWs.getD t []
  let r1 := cbUMulVec st.1 radT radS
  let r2 := cbUSqrtVec r1.1 r1.2
  let r3 := cbUMulVec r2.1 r2.2 r2.2
  let r4 := cbUEqVec r3.1 r3.2 r1.2
  let r5 := cbUMulVec r4.1 coeffT r2.2
  let r6 := cbUAddVec r5.1 st.2 r5.2
  let r7 := uMuxVec r6.1 r4.2 r6.2 st.2
  (r7.1, r7.2)

def uAccGroup (W : ℕ) (coeffWs radWs : List (List ℕ)) (radS : List ℕ) (c : UCirc) : UCirc × List ℕ :=
  (List.range radWs.length).foldl (uAccGroupStep coeffWs radWs radS) (uConstNat c W 0)

def uAllGroupsStep (W : ℕ) (coeffWs radWs : List (List ℕ)) (st : UCirc × ℕ) (s : ℕ) : UCirc × ℕ :=
  let r1 := uAccGroup W coeffWs radWs (radWs.getD s []) st.1
  let r2 := uConstNat r1.1 W 0
  let r3 := cbUEqVec r2.1 r1.2 r2.2
  let r4 := uAnd r3.1 st.2 r3.2
  (r4.1, r4.2)

def uBuildExactZero (W : ℕ) (c : UCirc) (coeffWs radWs : List (List ℕ)) : UCirc × ℕ :=
  (List.range radWs.length).foldl (uAllGroupsStep W coeffWs radWs) (uConst c true)

set_option maxHeartbeats 800000 in
lemma uAccGroupStep_enc_le (coeffWs radWs : List (List ℕ)) (radS : List ℕ) (st : UCirc × List ℕ) (t M : ℕ)
    (hS : st.2.length ≤ M) (hC : ∀ l ∈ coeffWs, l.length ≤ M) (hR : ∀ l ∈ radWs, l.length ≤ M) :
    let res := uAccGroupStep coeffWs radWs radS st t
    let G := 120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2
    res.1.1 = st.1.1 ∧ res.1.2.1 ≤ st.1.2.1 + G ∧ res.2.length ≤ M ∧
    (∀ w ∈ res.2, w < uNumWires st.1 + G) ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  unfold uAccGroupStep; dsimp only
  set radT := radWs.getD t []
  set coeffT := coeffWs.getD t []
  have hradT : radT.length ≤ M := list_getD_length_le radWs t M hR
  have hcoeffT : coeffT.length ≤ M := list_getD_length_le coeffWs t M hC
  set r1 := cbUMulVec st.1 radT radS
  set r2 := cbUSqrtVec r1.1 r1.2
  set r3 := cbUMulVec r2.1 r2.2 r2.2
  set r4 := cbUEqVec r3.1 r3.2 r1.2
  set r5 := cbUMulVec r4.1 coeffT r2.2
  set r6 := cbUAddVec r5.1 st.2 r5.2
  set r7 := uMuxVec r6.1 r4.2 r6.2 st.2
  obtain ⟨h1a, h1b, h1l, _, h1e⟩ := cbUMulVec_enc_le' st.1 radT radS
  obtain ⟨h2a, h2b, h2l, _, h2e⟩ := cbUSqrtVec_enc_le' r1.1 r1.2
  obtain ⟨h3a, h3b, h3l, _, h3e⟩ := cbUMulVec_enc_le' r2.1 r2.2 r2.2
  obtain ⟨h4a, h4b, _, h4e⟩ := cbUEqVec_enc_le r3.1 r3.2 r1.2
  obtain ⟨h5a, h5b, h5l, _, h5e⟩ := cbUMulVec_enc_le' r4.1 coeffT r2.2
  obtain ⟨h6a, h6b, h6l, _, h6e⟩ := cbUAddVec_enc_le r5.1 st.2 r5.2
  obtain ⟨h7a, h7b, h7l, h7m, h7e⟩ := uMuxVec_enc_le r6.1 r4.2 r6.2 st.2
  change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change r1.2.length = _ at h1l; change (encUCirc r1.1).length ≤ _ at h1e
  change r2.1.1 = _ at h2a; change r2.1.2.1 ≤ _ at h2b; change r2.2.length = _ at h2l; change (encUCirc r2.1).length ≤ _ at h2e
  change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change r3.2.length = _ at h3l; change (encUCirc r3.1).length ≤ _ at h3e
  change r4.1.1 = _ at h4a; change r4.1.2.1 = _ at h4b; change (encUCirc r4.1).length ≤ _ at h4e
  change r5.1.1 = _ at h5a; change r5.1.2.1 = _ at h5b; change r5.2.length = _ at h5l; change (encUCirc r5.1).length ≤ _ at h5e
  change r6.1.1 = _ at h6a; change r6.1.2.1 = _ at h6b; change r6.2.length = _ at h6l; change (encUCirc r6.1).length ≤ _ at h6e
  change r7.1.1 = _ at h7a; change r7.1.2.1 = _ at h7b; change r7.2.length = _ at h7l; change ∀ w ∈ r7.2, _ at h7m; change (encUCirc r7.1).length ≤ _ at h7e
  clear_value r1 r2 r3 r4 r5 r6 r7
  set Gm := 28 * M ^ 2 + 3 * M
  set Gsq := 120 * M ^ 3 + 400 * M ^ 2 + 301 * M
  set G := 120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2
  have hGsum : Gm + Gsq + Gm + (9 * M + 1) + Gm + (20 * M + 1) + 7 * M = G := by dsimp only [Gm, Gsq, G]; ring
  have hG1 : radT.length + radT.length * (28 * radT.length + 2) ≤ Gm := by
    have h1 := Nat.mul_le_mul hradT (show 28 * radT.length + 2 ≤ 28 * M + 2 by omega)
    have h2 : M * (28 * M + 2) = 28 * M ^ 2 + 2 * M := by ring
    dsimp only [Gm]; omega
  have hG2 : r1.2.length + r1.2.length * (120 * r1.2.length ^ 2 + 400 * r1.2.length + 300) ≤ Gsq := by
    have h1 : r1.2.length ≤ M := by omega
    have h1sq : r1.2.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
    have h2 : 120 * r1.2.length ^ 2 + 400 * r1.2.length + 300 ≤ 120 * M ^ 2 + 400 * M + 300 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : M * (120 * M ^ 2 + 400 * M + 300) = 120 * M ^ 3 + 400 * M ^ 2 + 300 * M := by ring
    dsimp only [Gsq]; omega
  have hG3 : r2.2.length + r2.2.length * (28 * r2.2.length + 2) ≤ Gm := by
    have h1 : r2.2.length ≤ M := by omega
    have h2 := Nat.mul_le_mul h1 (show 28 * r2.2.length + 2 ≤ 28 * M + 2 by omega)
    have h3 : M * (28 * M + 2) = 28 * M ^ 2 + 2 * M := by ring
    dsimp only [Gm]; omega
  have hG4 : 9 * min r3.2.length r1.2.length + 1 ≤ 9 * M + 1 := by omega
  have hG5 : coeffT.length + coeffT.length * (28 * coeffT.length + 2) ≤ Gm := by
    have h1 := Nat.mul_le_mul hcoeffT (show 28 * coeffT.length + 2 ≤ 28 * M + 2 by omega)
    have h2 : M * (28 * M + 2) = 28 * M ^ 2 + 2 * M := by ring
    dsimp only [Gm]; omega
  have hG6 : 20 * min st.2.length r5.2.length + 1 ≤ 20 * M + 1 := by omega
  have hG7 : 7 * r6.2.length ≤ 7 * M := by omega
  have hnw1 : uNumWires r1.1 ≤ uNumWires st.1 + Gm := by unfold uNumWires; omega
  have hnw2 : uNumWires r2.1 ≤ uNumWires st.1 + Gm + Gsq := by unfold uNumWires; omega
  have hnw3 : uNumWires r3.1 ≤ uNumWires st.1 + Gm + Gsq + Gm := by unfold uNumWires; omega
  have hnw4 : uNumWires r4.1 ≤ uNumWires st.1 + Gm + Gsq + Gm + (9 * M + 1) := by unfold uNumWires; omega
  have hnw5 : uNumWires r5.1 ≤ uNumWires st.1 + Gm + Gsq + Gm + (9 * M + 1) + Gm := by unfold uNumWires; omega
  have hnw6 : uNumWires r6.1 ≤ uNumWires st.1 + Gm + Gsq + Gm + (9 * M + 1) + Gm + (20 * M + 1) := by unfold uNumWires; omega
  refine ⟨by omega, by omega, by omega, fun w hw => by have := h7m w hw; omega, ?_⟩
  set B := natBitLen (uNumWires st.1 + G)
  have hs1 : (encUCirc r1.1).length ≤ (encUCirc st.1).length + Gm * (4 * B + 14) :=
    uCirc_enc_mono_G h1e hG1 (natBitLen_mono' (by omega)) le_rfl
  have h2e' : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + Gsq * (4 * B + 14) :=
    uCirc_enc_mono_G h2e hG2 (natBitLen_mono' (by omega)) le_rfl
  have hs2 := uCirc_enc_step_add hs1 h2e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + Gm * (4 * B + 14) :=
    uCirc_enc_mono_G h3e hG3 (natBitLen_mono' (by omega)) le_rfl
  have hs3 := uCirc_enc_step_add hs2 h3e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  have h4e' : (encUCirc r4.1).length ≤ (encUCirc r3.1).length + (9 * M + 1) * (4 * B + 14) :=
    uCirc_enc_mono_G h4e hG4 (natBitLen_mono' (by omega)) le_rfl
  have hs4 := uCirc_enc_step_add hs3 h4e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  have h5e' : (encUCirc r5.1).length ≤ (encUCirc r4.1).length + Gm * (4 * B + 14) :=
    uCirc_enc_mono_G h5e hG5 (natBitLen_mono' (by omega)) le_rfl
  have hs5 := uCirc_enc_step_add hs4 h5e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  have h6e' : (encUCirc r6.1).length ≤ (encUCirc r5.1).length + (20 * M + 1) * (4 * B + 14) :=
    uCirc_enc_mono_G h6e hG6 (natBitLen_mono' (by omega)) le_rfl
  have hs6 := uCirc_enc_step_add hs5 h6e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  have h7e' : (encUCirc r7.1).length ≤ (encUCirc r6.1).length + (7 * M) * (4 * B + 14) := by
    have hring : r6.2.length * (28 * natBitLen (uNumWires r6.1 + 7 * r6.2.length) + 98) =
        (7 * r6.2.length) * (4 * natBitLen (uNumWires r6.1 + 7 * r6.2.length) + 14) := by ring
    have h7e1 : (encUCirc r7.1).length ≤ (encUCirc r6.1).length + (7 * r6.2.length) * (4 * natBitLen (uNumWires r6.1 + 7 * r6.2.length) + 14) := by
      linarith only [h7e, hring]
    exact uCirc_enc_mono_G h7e1 hG7 (natBitLen_mono' (by omega)) le_rfl
  have hs7 := uCirc_enc_step_add hs6 h7e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  rw [hGsum] at hs7; exact hs7

lemma uAccGroup_foldl_enc_le (W : ℕ) (coeffWs radWs : List (List ℕ)) (radS : List ℕ) (c : UCirc) (t M : ℕ)
    (hWM : W ≤ M) (hC : ∀ l ∈ coeffWs, l.length ≤ M) (hR : ∀ l ∈ radWs, l.length ≤ M) :
    let res := (List.range t).foldl (uAccGroupStep coeffWs radWs radS) (uConstNat c W 0)
    let Gstep := 120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2
    let G := W + t * Gstep
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2.length ≤ M ∧
    (∀ w ∈ res.2, w < uNumWires c + G) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction t with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uConstNat_enc_le c W 0
    refine ⟨h1a, by omega, by omega, h1m, ?_⟩
    have := Nat.mul_le_mul_left W (show 12 ≤ 4 * natBitLen (uNumWires c + W) + 14 by omega); omega
  | succ t ih =>
    rcases ih with ⟨ha, hb, hl, hm, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range t).foldl (uAccGroupStep coeffWs radWs radS) (uConstNat c W 0)
    set Gstep := 120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2
    change prev.1.1 = _ at ha; change prev.1.2.1 ≤ c.2.1 + (W + t * Gstep) at hb; change prev.2.length ≤ M at hl
    change (encUCirc prev.1).length ≤ (encUCirc c).length + (W + t * Gstep) * (4 * natBitLen (uNumWires c + (W + t * Gstep)) + 14) at he
    have hnw_p : uNumWires prev.1 ≤ uNumWires c + (W + t * Gstep) := by unfold uNumWires; omega
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uAccGroupStep_enc_le coeffWs radWs radS prev t M hl hC hR
    have hGeq : (W + t * Gstep) + Gstep = W + (t + 1) * Gstep := by ring
    refine ⟨by omega, by omega, h1l, fun w hw => by have := h1m w hw; omega, ?_⟩
    have htot := uCirc_enc_step_add he h1e (B := natBitLen (uNumWires c + (W + (t + 1) * Gstep))) (C := 14)
      (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at htot; exact htot

lemma uAllGroups_foldl_enc_le (W : ℕ) (coeffWs radWs : List (List ℕ)) (c : UCirc) (s M : ℕ)
    (hWM : W ≤ M) (hC : ∀ l ∈ coeffWs, l.length ≤ M) (hR : ∀ l ∈ radWs, l.length ≤ M) :
    let res := (List.range s).foldl (uAllGroupsStep W coeffWs radWs) (uConst c true)
    let Gacc := W + radWs.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2)
    let Gstep := Gacc + W + (9 * M + 1) + 1
    let G := 1 + s * Gstep
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2 < uNumWires c + G ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction s with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uConst_enc_le c true
    exact ⟨h1a, by omega, by unfold uNumWires; omega, by omega⟩
  | succ s ih =>
    rcases ih with ⟨ha, hb, hw, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range s).foldl (uAllGroupsStep W coeffWs radWs) (uConst c true)
    set Gacc := W + radWs.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2)
    set Gstep := Gacc + W + (9 * M + 1) + 1
    set G0 := 1 + s * Gstep
    set G1 := 1 + (s + 1) * Gstep
    have hGeq : G0 + Gacc + W + (9 * M + 1) + 1 = G1 := by dsimp only [G0, G1, Gstep]; ring
    change prev.1.1 = _ at ha; change prev.1.2.1 ≤ c.2.1 + G0 at hb
    change (encUCirc prev.1).length ≤ (encUCirc c).length + G0 * (4 * natBitLen (uNumWires c + G0) + 14) at he
    dsimp only [uAllGroupsStep, uAccGroup]
    set r1 := (List.range radWs.length).foldl (uAccGroupStep coeffWs radWs (radWs.getD s [])) (uConstNat prev.1 W 0)
    set r2 := uConstNat r1.1 W 0
    set r3 := cbUEqVec r2.1 r1.2 r2.2
    set r4 := uAnd r3.1 prev.2 r3.2
    obtain ⟨h1a, h1b, h1l, _, h1e⟩ := uAccGroup_foldl_enc_le W coeffWs radWs (radWs.getD s []) prev.1 radWs.length M hWM hC hR
    obtain ⟨h2a, h2b, h2l, _, h2e⟩ := uConstNat_enc_le r1.1 W 0
    obtain ⟨h3a, h3b, _, h3e⟩ := cbUEqVec_enc_le r2.1 r1.2 r2.2
    obtain ⟨h4a, h4b, h4w, h4e⟩ := uAnd_enc_le r3.1 prev.2 r3.2
    change r1.1.1 = _ at h1a; change r1.1.2.1 ≤ prev.1.2.1 + Gacc at h1b; change r1.2.length ≤ M at h1l
    change (encUCirc r1.1).length ≤ (encUCirc prev.1).length + Gacc * (4 * natBitLen (uNumWires prev.1 + Gacc) + 14) at h1e
    change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change (encUCirc r2.1).length ≤ _ at h2e
    change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change (encUCirc r3.1).length ≤ _ at h3e
    change r4.1.1 = _ at h4a; change r4.1.2.1 = _ at h4b; change r4.2 = _ at h4w; change (encUCirc r4.1).length ≤ _ at h4e
    clear_value r1 r2 r3 r4
    have hnw_p : uNumWires prev.1 ≤ uNumWires c + G0 := by unfold uNumWires; omega
    have hnw1 : uNumWires r1.1 ≤ uNumWires c + G0 + Gacc := by unfold uNumWires; omega
    have hnw2 : uNumWires r2.1 ≤ uNumWires c + G0 + Gacc + W := by unfold uNumWires; omega
    have hnw3 : uNumWires r3.1 ≤ uNumWires c + G0 + Gacc + W + (9 * M + 1) := by unfold uNumWires; omega
    have hG4_le : 9 * min r1.2.length r2.2.length + 1 ≤ 9 * M + 1 := by omega
    change r4.1.1 = c.1 ∧ r4.1.2.1 ≤ c.2.1 + G1 ∧ r4.2 < uNumWires c + G1 ∧ _
    refine ⟨by omega, by omega, by unfold uNumWires at hnw3 ⊢; omega, ?_⟩
    set B := natBitLen (uNumWires c + G1)
    have hs1 := uCirc_enc_step_add he h1e (B := B) (C := 14) (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h2e' : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have hs2 := uCirc_enc_step_add hs1 h2e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + (9 * M + 1) * (4 * B + 14) :=
      uCirc_enc_mono_G h3e (show 9 * min r1.2.length r2.2.length + 1 ≤ 9 * M + 1 by omega) (natBitLen_mono' (by omega)) le_rfl
    have hs3 := uCirc_enc_step_add hs2 h3e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have h4e' : (encUCirc r4.1).length ≤ (encUCirc r3.1).length + 1 * (4 * natBitLen (uNumWires r3.1) + 14) := by omega
    have hs4 := uCirc_enc_step_add hs3 h4e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at hs4; exact hs4

lemma uAccGroupStep_polyTM :
    PolyTM
      (encProd (encProd (encList (encList encNat)) (encProd (encList (encList encNat)) (encList encNat)))
        (encProd (encProd encUCirc (encList encNat)) encNat))
      (encProd encUCirc (encList encNat))
      (fun t => uAccGroupStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  let eL := encList encNat
  let eLL := encList eL
  let eEnv := encProd eLL (encProd eLL eL)
  let eS := encProd encUCirc eL
  let eIn := encProd eEnv (encProd eS encNat)
  let eD := encProd eL eL -- `(coeffT, st.2)`
  -- Stage 1: `(t) -> ((coeffT, st.2), r1)` where `r1 = cbUMulVec st.1 radT radS`
  have hS1 : PolyTM eIn (encProd eD (encProd encUCirc eL))
      (fun t =>
        let radT := t.1.2.1.getD t.2.2 []
        let coeffT := t.1.1.getD t.2.2 []
        ((coeffT, t.2.1.2), cbUMulVec t.2.1.1 radT t.1.2.2)) := by
    have hRadT : PolyTM eIn eL (fun t => t.1.2.1.getD t.2.2 []) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.listGetD (splitEncList splitEncNat) [])
    have hCoeffT : PolyTM eIn eL (fun t => t.1.1.getD t.2.2 []) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.listGetD (splitEncList splitEncNat) [])
    have hR1 : PolyTM eIn (encProd encUCirc eL) (fun t => cbUMulVec t.2.1.1 (t.1.2.1.getD t.2.2 []) t.1.2.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
        (PolyTM.pair hRadT (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))) cbUMulVec_polyTM
    exact PolyTM.pair (PolyTM.pair hCoeffT (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))) hR1
  -- Stage 2: `(D, r1) -> ((D, r1.2), r2)` where `r2 = cbUSqrtVec r1.1 r1.2`
  have hS2 : PolyTM (encProd eD (encProd encUCirc eL)) (encProd (encProd eD eL) (encProd encUCirc eL))
      (fun p => ((p.1, p.2.2), cbUSqrtVec p.2.1 p.2.2)) :=
    PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' PolyTM.snd cbUSqrtVec_polyTM)
  -- Stage 3: `((D, r1.2), r2) -> (((D, r1.2), r2.2), r3)` where `r3 = cbUMulVec r2.1 r2.2 r2.2`
  have hS3 : PolyTM (encProd (encProd eD eL) (encProd encUCirc eL))
      (encProd (encProd (encProd eD eL) eL) (encProd encUCirc eL))
      (fun p => ((p.1, p.2.2), cbUMulVec p.2.1 p.2.2 p.2.2)) :=
    PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of PolyTM.snd))) cbUMulVec_polyTM)
  -- Stage 4: `(((D, r1.2), r2.2), r3) -> ((D, r2.2), r4)` where `r4 = cbUEqVec r3.1 r3.2 r1.2`
  have hS4 : PolyTM (encProd (encProd (encProd eD eL) eL) (encProd encUCirc eL))
      (encProd (encProd eD eL) (encProd encUCirc encNat))
      (fun p => ((p.1.1.1, p.1.2), cbUEqVec p.2.1 p.2.2 p.1.1.2)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.snd_of PolyTM.fst))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))) cbUEqVec_polyTM)
  -- Stage 5: `((D, r2.2), r4) -> ((st.2, r4.2), r5)` where `r5 = cbUMulVec r4.1 coeffT r2.2`
  have hS5 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat))
      (encProd (encProd eL encNat) (encProd encUCirc eL))
      (fun p => ((p.1.1.2, p.2.2), cbUMulVec p.2.1 p.1.1.1 p.1.2)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.snd_of PolyTM.fst))) cbUMulVec_polyTM)
  -- Stage 6: `((st.2, r4.2), r5) -> ((st.2, r4.2), r6)` where `r6 = cbUAddVec r5.1 st.2 r5.2`
  have hS6 : PolyTM (encProd (encProd eL encNat) (encProd encUCirc eL))
      (encProd (encProd eL encNat) (encProd encUCirc eL))
      (fun p => (p.1, cbUAddVec p.2.1 p.1.1 p.2.2)) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))) cbUAddVec_polyTM)
  -- Stage 7: `((st.2, r4.2), r6) -> uMuxVec r6.1 r4.2 r6.2 st.2`
  have hS7 : PolyTM (encProd (encProd eL encNat) (encProd encUCirc eL)) (encProd encUCirc eL)
      (fun p => uMuxVec p.2.1 p.1.2 p.2.2 p.1.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_of PolyTM.fst)))) uMuxVec_polyTM
  have hAll := (((((hS1.comp' hS2).comp' hS3).comp' hS4).comp' hS5).comp' hS6).comp' hS7
  exact PolyTM.of_eq (fun _ => rfl) hAll

lemma uAccGroup_polyTM :
    PolyTM
      (encProd (encProd encUnary (encProd (encList (encList encNat)) (encProd (encList (encList encNat)) (encList encNat)))) encUCirc)
      (encProd encUCirc (encList encNat))
      (fun p => uAccGroup p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let eL := encList encNat
  let eLL := encList eL
  let eIn := encProd (encProd encUnary (encProd eLL (encProd eLL eL))) encUCirc
  let eEnv := encProd eLL (encProd eLL eL)
  let eS := encProd encUCirc eL
  have hEnv : PolyTM eIn eEnv (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hInit : PolyTM eIn eS (fun p => uConstNat p.2 p.1.1 0) :=
    PolyTM.comp' (PolyTM.pair PolyTM.snd (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.const eIn encNat 0))) uConstNat_polyTM
  have hSteps : PolyTM eIn encNat (fun p => p.1.2.2.1.length) :=
    PolyTM.comp' (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.listLen (splitEncList splitEncNat))
  let B : Polynomial ℕ := Polynomial.C 300000 * Polynomial.X ^ 5 + Polynomial.C 300000 * Polynomial.X ^ 4 +
    Polynomial.C 300000 * Polynomial.X ^ 3 + Polynomial.C 300000 * Polynomial.X ^ 2 +
    Polynomial.C 300000 * Polynomial.X + Polynomial.C 50000
  have hLoop := PolyTM.natLoop_on hEnv hInit hSteps Polynomial.X (fun p => by
    have h1 : p.1.2.2.1.length + 1 ≤ (eLL p.1.2.2.1).length := encList_length_ge eL _
    have h2 : (eLL p.1.2.2.1).length ≤ (eIn p).length :=
      le_trans (left_le_encProd_length eLL eL p.1.2.2)
        (le_trans (right_le_encProd_length eLL _ p.1.2)
          (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length _ encUCirc p)))
    simpa only [Polynomial.eval_X] using by omega) uAccGroupStep_polyTM B (fun p k hk => by
      set N := (eIn p).length
      have hW : p.1.1 ≤ N := le_trans (by simp [encUnary])
        (le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length _ encUCirc p))
      have hC_le : (eLL p.1.2.1).length ≤ N :=
        le_trans (left_le_encProd_length eLL _ p.1.2)
          (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length _ encUCirc p))
      have hR_le : (eLL p.1.2.2.1).length ≤ N :=
        le_trans (left_le_encProd_length eLL eL p.1.2.2)
          (le_trans (right_le_encProd_length eLL _ p.1.2)
            (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length _ encUCirc p)))
      have hkN : k ≤ N := by have := encList_length_ge eL p.1.2.2.1; dsimp only [eLL] at hR_le; omega
      have hc : (encUCirc p.2).length ≤ N := right_le_encProd_length _ encUCirc p
      have hnw : natBitLen (uNumWires p.2) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2) (by omega)
      have hC_mem : ∀ l ∈ p.1.2.1, l.length ≤ N := fun l hl => by
        have h1 : l.length + 1 ≤ (eL l).length := encList_length_ge encNat l
        have h2 : (eL l).length ≤ (eLL p.1.2.1).length := encList_mem_length_le eL hl
        omega
      have hR_mem : ∀ l ∈ p.1.2.2.1, l.length ≤ N := fun l hl => by
        have h1 : l.length + 1 ≤ (eL l).length := encList_length_ge encNat l
        have h2 : (eL l).length ≤ (eLL p.1.2.2.1).length := encList_mem_length_le eL hl
        omega
      set r := (List.range k).foldl (uAccGroupStep p.1.2.1 p.1.2.2.1 p.1.2.2.2) (uConstNat p.2 p.1.1 0)
      obtain ⟨_, _, hl, hm, he_r⟩ := uAccGroup_foldl_enc_le p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 k N hW hC_mem hR_mem
      set Gstep := 120 * N ^ 3 + 484 * N ^ 2 + 346 * N + 2
      set G := p.1.1 + k * Gstep
      have hG_le : G ≤ 120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 3 * N := by
        have h1 := Nat.mul_le_mul hkN (le_refl Gstep)
        have h2 : N * Gstep = 120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 2 * N := by dsimp only [Gstep]; ring
        dsimp only [G]; omega
      have hblG : natBitLen (uNumWires p.2 + G) ≤ 10 * N + 35 := by
        have h1 := natBitLen_add_le' (uNumWires p.2) G
        have h2 : G ≤ (N + 1) * (N + 1) * ((N + 1) * (121 * (N + 1))) := by
          have hring : (N + 1) * (N + 1) * ((N + 1) * (121 * (N + 1))) = 121 * N ^ 4 + 484 * N ^ 3 + 726 * N ^ 2 + 484 * N + 121 := by ring
          omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) ((N + 1) * (121 * (N + 1)))
        have h5 := natBitLen_mul_le' (N + 1) (N + 1)
        have h6 := natBitLen_mul_le' (N + 1) (121 * (N + 1))
        have h7 := natBitLen_mul_le' 121 (N + 1)
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h121 : natBitLen 121 = 7 := by unfold natBitLen; norm_num
        omega
      have he_r' : (encUCirc r.1).length ≤ N + (120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 3 * N) * (4 * (10 * N + 35) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2 + G) + 14 ≤ 4 * (10 * N + 35) + 14 by omega)
        have he_r1 : (encUCirc r.1).length ≤ (encUCirc p.2).length + G * (4 * natBitLen (uNumWires p.2 + G) + 14) := he_r
        linarith only [he_r1, hmul, hc]
      have hL_r' : (encList encNat r.2).length ≤ N * (2 * (10 * N + 35) + 2) + 1 := by
        have h1 := encList_length_le_of_forall encNat r.2 (2 * (10 * N + 35) + 1) (fun w hw => by
          have := encNat_length_le w; have := natBitLen_mono' (le_of_lt (hm w hw)); omega)
        have hmul := Nat.mul_le_mul hl (le_refl (2 * (10 * N + 35) + 2))
        linarith only [h1, hmul]
      have hp1 := encProd_length encUCirc eL r
      have hB : B.eval N = 300000 * N ^ 5 + 300000 * N ^ 4 + 300000 * N ^ 3 + 300000 * N ^ 2 + 300000 * N + 50000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS, eL] at hp1 ⊢; rw [hp1, hB]
      have hr1 : (120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 3 * N) * (4 * (10 * N + 35) + 14) =
          4800 * N ^ 5 + 37840 * N ^ 4 + 88376 * N ^ 3 + 53404 * N ^ 2 + 462 * N := by ring
      have hr2 : N * (2 * (10 * N + 35) + 2) = 20 * N ^ 2 + 72 * N := by ring
      rw [hr1] at he_r'; rw [hr2] at hL_r'; omega)
  exact PolyTM.of_eq (fun _ => rfl) hLoop

lemma uBuildExactZero_polyTM :
    PolyTM
      (encProd encUnary (encProd encUCirc (encProd (encList (encList encNat)) (encList (encList encNat)))))
      (encProd encUCirc encNat)
      (fun p => uBuildExactZero p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eL := encList encNat
  let eLL := encList eL
  let eIn := encProd encUnary (encProd encUCirc (encProd eLL eLL))
  let eEnv := encProd encUnary (encProd eLL eLL)
  let eS := encProd encUCirc encNat
  have hStep : PolyTM (encProd eEnv (encProd eS encNat)) eS
      (fun t => uAllGroupsStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
    let eStepIn := encProd eEnv (encProd eS encNat)
    -- Stage 1: `(t) -> ((W_u, st.2), r1)` where `r1 = uAccGroup W coeffWs radWs (radWs.getD s []) st.1`
    have hS1 : PolyTM eStepIn (encProd (encProd encUnary encNat) (encProd encUCirc eL))
        (fun t => ((t.1.1, t.2.1.2), uAccGroup t.1.1 t.1.2.1 t.1.2.2 (t.1.2.2.getD t.2.2 []) t.2.1.1)) := by
      have hRadS : PolyTM eStepIn eL (fun t => t.1.2.2.getD t.2.2 []) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
          (PolyTM.listGetD (splitEncList splitEncNat) [])
      have hR1 : PolyTM eStepIn (encProd encUCirc eL)
          (fun t => uAccGroup t.1.1 t.1.2.1 t.1.2.2 (t.1.2.2.getD t.2.2 []) t.2.1.1) :=
        PolyTM.comp' (PolyTM.pair
          (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
            (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
              (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) hRadS)))
          (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))) uAccGroup_polyTM
      exact PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))) hR1
    -- Stage 2: `((W_u, st.2), r1) -> ((st.2, r1.2), r2)` where `r2 = uConstNat r1.1 W 0`
    have hS2 : PolyTM (encProd (encProd encUnary encNat) (encProd encUCirc eL))
        (encProd (encProd encNat eL) (encProd encUCirc eL))
        (fun p => ((p.1.2, p.2.2), uConstNat p.2.1 p.1.1 0)) :=
      PolyTM.pair (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
          (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.const _ encNat 0))) uConstNat_polyTM)
    -- Stage 3: `((st.2, r1.2), r2) -> (st.2, r3)` where `r3 = cbUEqVec r2.1 r1.2 r2.2`
    have hS3 : PolyTM (encProd (encProd encNat eL) (encProd encUCirc eL))
        (encProd encNat (encProd encUCirc encNat))
        (fun p => (p.1.1, cbUEqVec p.2.1 p.1.2 p.2.2)) :=
      PolyTM.pair (PolyTM.fst_of PolyTM.fst)
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
          (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))) cbUEqVec_polyTM)
    -- Stage 4: `(st.2, r3) -> uAnd r3.1 st.2 r3.2`
    have hS4 : PolyTM (encProd encNat (encProd encUCirc encNat)) eS
        (fun p => uAnd p.2.1 p.1 p.2.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM
    have hAll := ((hS1.comp' hS2).comp' hS3).comp' hS4
    exact PolyTM.of_eq (fun _ => rfl) hAll
  have hEnv : PolyTM eIn eEnv (fun p => (p.1, p.2.2)) := PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd)
  have hInit : PolyTM eIn eS (fun p => uConst p.2.1 true) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.const eIn encBool true)) uConst_polyTM
  have hSteps : PolyTM eIn encNat (fun p => p.2.2.2.length) :=
    PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.listLen (splitEncList splitEncNat))
  let B : Polynomial ℕ := Polynomial.C 300000 * Polynomial.X ^ 6 + Polynomial.C 300000 * Polynomial.X ^ 5 +
    Polynomial.C 300000 * Polynomial.X ^ 4 + Polynomial.C 300000 * Polynomial.X ^ 3 +
    Polynomial.C 300000 * Polynomial.X ^ 2 + Polynomial.C 300000 * Polynomial.X + Polynomial.C 50000
  have hLoop := PolyTM.natLoop_on hEnv hInit hSteps Polynomial.X (fun p => by
    have h1 : p.2.2.2.length + 1 ≤ (eLL p.2.2.2).length := encList_length_ge eL _
    have h2 : (eLL p.2.2.2).length ≤ (eIn p).length :=
      le_trans (right_le_encProd_length eLL eLL p.2.2)
        (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length encUnary _ p))
    simpa only [Polynomial.eval_X] using by omega) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hW : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary _ p)
      have hc : (encUCirc p.2.1).length ≤ N :=
        le_trans (left_le_encProd_length encUCirc _ p.2) (right_le_encProd_length encUnary _ p)
      have hC_le : (eLL p.2.2.1).length ≤ N :=
        le_trans (left_le_encProd_length eLL eLL p.2.2)
          (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length encUnary _ p))
      have hR_le : (eLL p.2.2.2).length ≤ N :=
        le_trans (right_le_encProd_length eLL eLL p.2.2)
          (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length encUnary _ p))
      have hRL : p.2.2.2.length ≤ N := by have := encList_length_ge eL p.2.2.2; dsimp only [eLL] at hR_le; omega
      have hkN : k ≤ N := le_trans hk hRL
      have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
      have hC_mem : ∀ l ∈ p.2.2.1, l.length ≤ N := fun l hl => by
        have h1 : l.length + 1 ≤ (eL l).length := encList_length_ge encNat l
        have h2 : (eL l).length ≤ (eLL p.2.2.1).length := encList_mem_length_le eL hl
        omega
      have hR_mem : ∀ l ∈ p.2.2.2, l.length ≤ N := fun l hl => by
        have h1 : l.length + 1 ≤ (eL l).length := encList_length_ge encNat l
        have h2 : (eL l).length ≤ (eLL p.2.2.2).length := encList_mem_length_le eL hl
        omega
      set r := (List.range k).foldl (uAllGroupsStep p.1 p.2.2.1 p.2.2.2) (uConst p.2.1 true)
      obtain ⟨_, _, hw, he_r⟩ := uAllGroups_foldl_enc_le p.1 p.2.2.1 p.2.2.2 p.2.1 k N hW hC_mem hR_mem
      set Gacc := p.1 + p.2.2.2.length * (120 * N ^ 3 + 484 * N ^ 2 + 346 * N + 2)
      set Gstep := Gacc + p.1 + (9 * N + 1) + 1
      set G := 1 + k * Gstep
      have hGacc_le : Gacc ≤ 120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 3 * N := by
        have h1 := Nat.mul_le_mul hRL (le_refl (120 * N ^ 3 + 484 * N ^ 2 + 346 * N + 2))
        have h2 : N * (120 * N ^ 3 + 484 * N ^ 2 + 346 * N + 2) = 120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 2 * N := by ring
        dsimp only [Gacc]; omega
      have hGstep_le : Gstep ≤ 120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 13 * N + 2 := by dsimp only [Gstep]; omega
      have hG_le : G ≤ 120 * N ^ 5 + 484 * N ^ 4 + 346 * N ^ 3 + 13 * N ^ 2 + 2 * N + 1 := by
        have h1 := Nat.mul_le_mul hkN hGstep_le
        have h2 : N * (120 * N ^ 4 + 484 * N ^ 3 + 346 * N ^ 2 + 13 * N + 2) = 120 * N ^ 5 + 484 * N ^ 4 + 346 * N ^ 3 + 13 * N ^ 2 + 2 * N := by ring
        dsimp only [G]; omega
      have hblG : natBitLen (uNumWires p.2.1 + G) ≤ 12 * N + 40 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.1) G
        have h2 : G ≤ (N + 1) * (N + 1) * ((N + 1) * ((N + 1) * (121 * (N + 1)))) := by
          have hring : (N + 1) * (N + 1) * ((N + 1) * ((N + 1) * (121 * (N + 1)))) =
              121 * N ^ 5 + 605 * N ^ 4 + 1210 * N ^ 3 + 1210 * N ^ 2 + 605 * N + 121 := by ring
          omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) ((N + 1) * ((N + 1) * (121 * (N + 1))))
        have h5 := natBitLen_mul_le' (N + 1) (N + 1)
        have h6 := natBitLen_mul_le' (N + 1) ((N + 1) * (121 * (N + 1)))
        have h7 := natBitLen_mul_le' (N + 1) (121 * (N + 1))
        have h8 := natBitLen_mul_le' 121 (N + 1)
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h121 : natBitLen 121 = 7 := by unfold natBitLen; norm_num
        omega
      have he_r' : (encUCirc r.1).length ≤ N + (120 * N ^ 5 + 484 * N ^ 4 + 346 * N ^ 3 + 13 * N ^ 2 + 2 * N + 1) * (4 * (12 * N + 40) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2.1 + G) + 14 ≤ 4 * (12 * N + 40) + 14 by omega)
        have he_r1 : (encUCirc r.1).length ≤ (encUCirc p.2.1).length + G * (4 * natBitLen (uNumWires p.2.1 + G) + 14) := he_r
        linarith only [he_r1, hmul, hc]
      have hw_r' : (encNat r.2).length ≤ 2 * (12 * N + 40) + 1 := by
        have h1 := encNat_length_le r.2
        have h2 : r.2 < uNumWires p.2.1 + G := hw
        have h3 := natBitLen_mono' (le_of_lt h2)
        omega
      have hp1 := encProd_length encUCirc encNat r
      have hB : B.eval N = 300000 * N ^ 6 + 300000 * N ^ 5 + 300000 * N ^ 4 + 300000 * N ^ 3 +
          300000 * N ^ 2 + 300000 * N + 50000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS] at hp1 ⊢; rw [hp1, hB]
      have hr1 : (120 * N ^ 5 + 484 * N ^ 4 + 346 * N ^ 3 + 13 * N ^ 2 + 2 * N + 1) * (4 * (12 * N + 40) + 14) =
          5760 * N ^ 6 + 44112 * N ^ 5 + 100824 * N ^ 4 + 60828 * N ^ 3 + 2358 * N ^ 2 + 396 * N + 174 := by ring
      rw [hr1] at he_r'; omega)
  exact PolyTM.of_eq (fun _ => rfl) hLoop

private lemma uCircOfCB_accGroup (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f)
    (s : Fin f.length) (k : ℕ) (hk : k ≤ f.length) (c : CircuitBuilder (witnessLen X)) (hext : pt.cb'.Extends c) :
    (List.range k).foldl (uAccGroupStep
      (List.ofFn (fun t => List.ofFn (pt.coeffW t)))
      (List.ofFn (fun t => List.ofFn (pt.radW t)))
      (List.ofFn (pt.radW s))) (uConstNat (uCircOfCB c) (uniformBitWidth X) 0) =
      let r := buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf) s k hk c hext
      (uCircOfCB r.1.1, List.ofFn r.1.2) := by
  have hRadGet : ∀ (i : ℕ) (hi : i < f.length),
      (List.ofFn (fun t => List.ofFn (pt.radW t))).getD i [] = List.ofFn (pt.radW ⟨i, hi⟩) := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  have hCoeffGet : ∀ (i : ℕ) (hi : i < f.length),
      (List.ofFn (fun t => List.ofFn (pt.coeffW t))).getD i [] = List.ofFn (pt.coeffW ⟨i, hi⟩) := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    have hz := nat_brecOn_zero_eq (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf) s)
      (buildExactZero.accGroup._f X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf) s) (fun _ => by delta buildExactZero.accGroup; rfl)
    conv_rhs => rw [hz]; delta buildExactZero.accGroup._f
    dsimp only []
    simp only [uCircOfCB_mkConstVec_cb, uCircOfCB_mkConstVec_wires]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have ⟨b_ag, hb_ag⟩ := nat_brecOn_succ_eq (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf) s)
      (buildExactZero.accGroup._f X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf) s) (fun _ => by delta buildExactZero.accGroup; rfl) k
    have hstep := congrFun (congrFun (congrFun hb_ag hk) c) hext
    conv at hstep =>
      rhs
      delta buildExactZero.accGroup._f
      whnf
    dsimp (config := { iota := false, beta := false, zeta := false, proj := true }) only [] at hstep
    split at hstep
    rename_i cb1 wSum ext1 ltSum corSum hrec
    rw [hrec]
    dsimp (config := { zeta := true, zetaDelta := false, beta := true, iota := false, proj := true }) only [] at hstep
    split at hstep; rename_i cb2 wProd ext2 ltProd corProd heq2
    split at hstep; rename_i cb3 wSq ext3 ltSq corSq heq3
    split at hstep; rename_i cb4 wSq2 ext4 ltSq2 corSq2 heq4
    split at hstep; rename_i cb5 wEq ext5 ltEq corEq heq5
    split at hstep; rename_i cb6 wTerm ext6 ltTerm corTerm heq6
    split at hstep; rename_i cb7 wAdded ext7 ltAdded corAdded heq7
    split at hstep; rename_i cb8 wNewSum ext8 ltNewSum corNewSum heq8
    have h2cb : uCircOfCB cb2 = (cbUMulVec (uCircOfCB cb1) (List.ofFn (pt.radW ⟨k, hk⟩)) (List.ofFn (pt.radW s))).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq2; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_cb]
    have h2w : List.ofFn wProd = (cbUMulVec (uCircOfCB cb1) (List.ofFn (pt.radW ⟨k, hk⟩)) (List.ofFn (pt.radW s))).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq2; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_wires]
    have h3cb : uCircOfCB cb3 = (cbUSqrtVec (uCircOfCB cb2) (List.ofFn wProd)).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkSqrtVec_cb]
    have h3w : List.ofFn wSq = (cbUSqrtVec (uCircOfCB cb2) (List.ofFn wProd)).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkSqrtVec_wires]
    have h4cb : uCircOfCB cb4 = (cbUMulVec (uCircOfCB cb3) (List.ofFn wSq) (List.ofFn wSq)).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_cb]
    have h4w : List.ofFn wSq2 = (cbUMulVec (uCircOfCB cb3) (List.ofFn wSq) (List.ofFn wSq)).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_wires]
    have h5cb : uCircOfCB cb5 = (cbUEqVec (uCircOfCB cb4) (List.ofFn wSq2) (List.ofFn wProd)).1 := by
      have h := congrArg (uCircOfCB ∘ WireResult.cb') heq5; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkEqVec_cb]
    have h5w : wEq = (cbUEqVec (uCircOfCB cb4) (List.ofFn wSq2) (List.ofFn wProd)).2 := by
      have h := congrArg WireResult.wire heq5; dsimp only at h; rw [← h, uCircOfCB_mkEqVec_wire]
    have h6cb : uCircOfCB cb6 = (cbUMulVec (uCircOfCB cb5) (List.ofFn (pt.coeffW ⟨k, hk⟩)) (List.ofFn wSq)).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq6; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_cb]
    have h6w : List.ofFn wTerm = (cbUMulVec (uCircOfCB cb5) (List.ofFn (pt.coeffW ⟨k, hk⟩)) (List.ofFn wSq)).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq6; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMulVec_wires]
    have h7cb : uCircOfCB cb7 = (cbUAddVec (uCircOfCB cb6) (List.ofFn wSum) (List.ofFn wTerm)).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq7; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAddVec_cb]
    have h7w : List.ofFn wAdded = (cbUAddVec (uCircOfCB cb6) (List.ofFn wSum) (List.ofFn wTerm)).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq7; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAddVec_wires]
    have h8cb : uCircOfCB cb8 = (uMuxVec (uCircOfCB cb7) wEq (List.ofFn wAdded) (List.ofFn wSum)).1 := by
      have h := congrArg (uCircOfCB ∘ VecResult.cb') heq8; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_cb]
    have h8w : List.ofFn wNewSum = (uMuxVec (uCircOfCB cb7) wEq (List.ofFn wAdded) (List.ofFn wSum)).2 := by
      have h := congrArg (List.ofFn ∘ VecResult.wires) heq8; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkMuxVec_wires]
    dsimp only []
    rw [hstep]
    dsimp only [uAccGroupStep]
    have hklt : k < f.length := hk
    rw [hRadGet k hklt, hCoeffGet k hklt]
    simp only [h8cb, h8w, h7cb, h7w, h6cb, h6w, h5cb, h5w, h4cb, h4w, h3cb, h3w, h2cb, h2w]

set_option maxHeartbeats 800000 in
lemma uCircOfCB_buildExactZero (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f) :
    uBuildExactZero (uniformBitWidth X) (uCircOfCB pt.cb')
      (List.ofFn (fun t => List.ofFn (pt.coeffW t)))
      (List.ofFn (fun t => List.ofFn (pt.radW t))) =
      let r := buildExactZero X hm cb f hf pt
      (uCircOfCB r.1.1, r.1.2) := by
  set coeffWs := List.ofFn (fun t => List.ofFn (pt.coeffW t))
  set radWs := List.ofFn (fun t => List.ofFn (pt.radW t))
  have hRadGet : ∀ (i : ℕ) (hi : i < f.length), radWs.getD i [] = List.ofFn (pt.radW ⟨i, hi⟩) := by
    intro i hi; simp [radWs, List.getD_eq_getElem?_getD, hi]
  have hAll : ∀ (k : ℕ) (hk : k ≤ f.length),
      (List.range k).foldl (uAllGroupsStep (uniformBitWidth X) coeffWs radWs) (uConst (uCircOfCB pt.cb') true) =
        let r := buildExactZero.allGroups X hm cb f hf pt (uniformBitWidth_ge_four X)
          (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf)) k hk
        (uCircOfCB r.1.1, r.1.2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      have hz := nat_brecOn_zero_eq (buildExactZero.allGroups X hm cb f hf pt (uniformBitWidth_ge_four X)
          (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf)))
        (buildExactZero.allGroups._f X hm cb f hf pt (uniformBitWidth_ge_four X)
          (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf))) (fun _ => by delta buildExactZero.allGroups; rfl)
      conv_rhs => rw [hz]; delta buildExactZero.allGroups._f
      dsimp only []
      simp only [uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have ⟨b_all, hb_all⟩ := nat_brecOn_succ_eq (buildExactZero.allGroups X hm cb f hf pt (uniformBitWidth_ge_four X)
          (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf)))
        (buildExactZero.allGroups._f X hm cb f hf pt (uniformBitWidth_ge_four X)
          (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf))) (fun _ => by delta buildExactZero.allGroups; rfl) k
      have hstep := congrFun hb_all hk
      conv at hstep =>
        rhs
        delta buildExactZero.allGroups._f
        whnf
      dsimp (config := { iota := false, beta := false, zeta := false, proj := true }) only [] at hstep
      split at hstep
      rename_i cb1 wPrev ext1 ltPrev corPrev hrec
      rw [hrec]
      dsimp (config := { zeta := true, zetaDelta := false, beta := true, iota := false, proj := true }) only [] at hstep
      split at hstep; rename_i cb2 wGS ext2 ltGS corGS heq2
      split at hstep; rename_i cb3 wZero ext3 ltZero corZero heq3
      split at hstep; rename_i cb4 wIsZ ext4 ltIsZ corIsZ heq4
      split at hstep; rename_i cb5 wNew ext5 ltNew corNew heq5
      have h2 := congrArg (fun res => (uCircOfCB res.1.1, List.ofFn res.1.2)) heq2
      rw [← uCircOfCB_accGroup X hm cb f hf pt ⟨k, hk⟩ f.length le_rfl cb1 ext1] at h2
      dsimp only at h2
      have h2cb : uCircOfCB cb2 = ((List.range f.length).foldl (uAccGroupStep coeffWs radWs (List.ofFn (pt.radW ⟨k, hk⟩))) (uConstNat (uCircOfCB cb1) (uniformBitWidth X) 0)).1 :=
        (congrArg Prod.fst h2).symm
      have h2w : List.ofFn wGS = ((List.range f.length).foldl (uAccGroupStep coeffWs radWs (List.ofFn (pt.radW ⟨k, hk⟩))) (uConstNat (uCircOfCB cb1) (uniformBitWidth X) 0)).2 :=
        (congrArg Prod.snd h2).symm
      have h3cb : uCircOfCB cb3 = (uConstNat (uCircOfCB cb2) (uniformBitWidth X) 0).1 := by
        have h := congrArg (uCircOfCB ∘ VecResult.cb') heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_cb]
      have h3w : List.ofFn wZero = (uConstNat (uCircOfCB cb2) (uniformBitWidth X) 0).2 := by
        have h := congrArg (List.ofFn ∘ VecResult.wires) heq3; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkConstVec_wires]
      have h4cb : uCircOfCB cb4 = (cbUEqVec (uCircOfCB cb3) (List.ofFn wGS) (List.ofFn wZero)).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq4; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkEqVec_cb]
      have h4w : wIsZ = (cbUEqVec (uCircOfCB cb3) (List.ofFn wGS) (List.ofFn wZero)).2 := by
        have h := congrArg WireResult.wire heq4; dsimp only at h; rw [← h, uCircOfCB_mkEqVec_wire]
      have h5cb : uCircOfCB cb5 = (uAnd (uCircOfCB cb4) wPrev wIsZ).1 := by
        have h := congrArg (uCircOfCB ∘ WireResult.cb') heq5; dsimp only [Function.comp] at h; rw [← h, uCircOfCB_mkAnd_cb]
      have h5w : wNew = (uAnd (uCircOfCB cb4) wPrev wIsZ).2 := by
        have h := congrArg WireResult.wire heq5; dsimp only at h; rw [← h, uCircOfCB_mkAnd_wire]
      dsimp only []
      rw [hstep]
      dsimp only [uAllGroupsStep, uAccGroup]
      have hklt : k < f.length := hk
      rw [show radWs.length = f.length by simp [radWs], hRadGet k hklt]
      simp only [h5cb, h5w, h4cb, h4w, h3cb, h3w, h2cb, h2w]
  unfold uBuildExactZero buildExactZero; dsimp only []
  change (List.range radWs.length).foldl (uAllGroupsStep (uniformBitWidth X) coeffWs radWs) (uConst (uCircOfCB pt.cb') true) = _
  rw [show radWs.length = f.length by simp [radWs], hAll f.length le_rfl]
  rcases buildExactZero.allGroups X hm cb f hf pt (uniformBitWidth_ge_four X)
    (buildExactZero.accGroup X hm cb f pt (uniformBitWidth_ge_four X) (poly_bounds_of_mem X f hf)) f.length le_rfl with
    ⟨⟨cbF, wF⟩, _, _, _⟩
  rfl

/-! ### 2C.6. Signed Row Compilation (`uBuildSignedRow`) -/

def uSignedRowStep (wT : ℕ) (coeffWs alphaWs : List (List ℕ)) (st : UCirc × List URowTerm) (k : ℕ) :
    UCirc × List URowTerm :=
  let cw := coeffWs.getD k []
  let aw := alphaWs.getD k []
  let r1 := cbUNegTwosVec st.1 cw
  let r2 := uMuxVec r1.1 wT cw r1.2
  (r2.1, (r2.2, aw) :: st.2)

def uBuildSignedRow (m W : ℕ) (c : UCirc) (coeffWs alphaWs : List (List ℕ)) (wT : ℕ) :
    UCirc × List URowTerm :=
  if coeffWs.length == 0 then
    let r0 := uConstNat c W 0
    let rf := uConst r0.1 false
    (rf.1, [(r0.2, List.replicate m rf.2)])
  else
    let r := (List.range coeffWs.length).foldl (uSignedRowStep wT coeffWs alphaWs) (c, [])
    (r.1, r.2.reverse)

lemma uSignedRow_foldl_enc_le (wT : ℕ) (coeffWs alphaWs : List (List ℕ)) (c : UCirc) (k M Wα : ℕ)
    (hC : ∀ l ∈ coeffWs, l.length ≤ M) (hA : ∀ l ∈ alphaWs, l.length ≤ M)
    (hAM : ∀ l ∈ alphaWs, ∀ w ∈ l, w < Wα) :
    let res := (List.range k).foldl (uSignedRowStep wT coeffWs alphaWs) (c, [])
    let Gstep := 28 * M ^ 2 + 11 * M
    let G := k * Gstep
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2.length = k ∧
    (∀ t ∈ res.2, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
    (∀ t ∈ res.2, (∀ w ∈ t.1, w < uNumWires c + G) ∧ (∀ w ∈ t.2, w < Wα)) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction k with
  | zero => exact ⟨rfl, by simp, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨ha, hb, hl, htl, htm, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uSignedRowStep wT coeffWs alphaWs) (c, [])
    set Gstep := 28 * M ^ 2 + 11 * M
    change prev.1.1 = _ at ha; change prev.1.2.1 ≤ c.2.1 + k * Gstep at hb; change prev.2.length = k at hl
    change (encUCirc prev.1).length ≤ (encUCirc c).length + (k * Gstep) * (4 * natBitLen (uNumWires c + k * Gstep) + 14) at he
    dsimp only [uSignedRowStep]
    set cw := coeffWs.getD k []
    set aw := alphaWs.getD k []
    have hcwM : cw.length ≤ M := list_getD_length_le coeffWs k M hC
    have hawM : aw.length ≤ M := list_getD_length_le alphaWs k M hA
    have hawW : ∀ w ∈ aw, w < Wα := by
      intro w hw; dsimp only [aw] at hw; rw [List.getD_eq_getElem?_getD] at hw
      cases h : alphaWs[k]? with
      | none => simp [h] at hw
      | some l => simp [h] at hw; exact hAM l (List.mem_of_getElem? h) w hw
    set r1 := cbUNegTwosVec prev.1 cw
    set r2 := uMuxVec r1.1 wT cw r1.2
    obtain ⟨h1a, h1b, h1l, _, h1e⟩ := cbUNegTwosVec_enc_le prev.1 cw
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := uMuxVec_enc_le r1.1 wT cw r1.2
    change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change r1.2.length = _ at h1l; change (encUCirc r1.1).length ≤ _ at h1e
    change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change ∀ w ∈ r2.2, _ at h2m; change (encUCirc r2.1).length ≤ _ at h2e
    clear_value r1 r2
    have hG1 : 2 * cw.length + cw.length * (28 * cw.length + 2) ≤ 28 * M ^ 2 + 4 * M := by
      have := Nat.mul_le_mul hcwM (show 28 * cw.length + 2 ≤ 28 * M + 2 by omega); nlinarith
    have hG2 : 7 * cw.length ≤ 7 * M := by omega
    have hGeq : k * Gstep + (28 * M ^ 2 + 4 * M) + 7 * M = (k + 1) * Gstep := by dsimp only [Gstep]; ring
    have hnw_p : uNumWires prev.1 ≤ uNumWires c + k * Gstep := by unfold uNumWires; omega
    have hnw1 : uNumWires r1.1 ≤ uNumWires c + k * Gstep + (28 * M ^ 2 + 4 * M) := by unfold uNumWires; omega
    refine ⟨by omega, by omega, by simp [hl], ?_, ?_, ?_⟩
    · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'; exact ⟨by dsimp only; omega, hawM⟩; exact htl t ht'
    · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨fun w hw => by dsimp only at hw; have := h2m w hw; omega, fun w hw => by dsimp only at hw; have := hawW w hw; omega⟩
      · exact ⟨fun w hw => by have := (htm t ht').1 w hw; omega, fun w hw => by have := (htm t ht').2 w hw; omega⟩
    · set B := natBitLen (uNumWires c + (k + 1) * Gstep)
      have h1e' : (encUCirc r1.1).length ≤ (encUCirc prev.1).length + (28 * M ^ 2 + 4 * M) * (4 * B + 14) :=
        uCirc_enc_mono_G h1e hG1 (natBitLen_mono' (by omega)) le_rfl
      have hs1 := uCirc_enc_step_add he h1e' (B := B) (C := 14) (natBitLen_mono' (by omega)) le_rfl le_rfl le_rfl
      have h2e' : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + (7 * M) * (4 * B + 14) := by
        have hring : cw.length * (28 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 98) =
            (7 * cw.length) * (4 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 14) := by ring
        have h2e1 : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + (7 * cw.length) * (4 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 14) := by
          linarith only [h2e, hring]
        exact uCirc_enc_mono_G h2e1 hG2 (natBitLen_mono' (by omega)) le_rfl
      have hs2 := uCirc_enc_step_add hs1 h2e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
      rw [hGeq] at hs2; exact hs2

lemma uSignedRow_foldl_enc_le_any (wT : ℕ) (coeffWs alphaWs : List (List ℕ)) (c : UCirc) (j N : ℕ)
    (hC : ∀ l ∈ coeffWs, l.length ≤ N) (hA : ∀ l ∈ alphaWs, (encList encNat l).length ≤ N) :
    let r := (List.range j).foldl (uSignedRowStep wT coeffWs alphaWs) (c, [])
    let Gstep := 28 * N ^ 2 + 11 * N
    r.1.1 = c.1 ∧ r.1.2.1 ≤ c.2.1 + j * Gstep ∧ r.2.length = j ∧
    (∀ t ∈ r.2, t.1.length ≤ N ∧ (∀ w ∈ t.1, w < uNumWires c + j * Gstep) ∧ (encList encNat t.2).length ≤ N + 1) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + (j * Gstep) * (4 * natBitLen (uNumWires c + j * Gstep) + 14) := by
  induction j with
  | zero => exact ⟨rfl, by simp, rfl, by simp, by simp⟩
  | succ j ihj =>
    rcases ihj with ⟨ha, hb, hl, htm, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range j).foldl (uSignedRowStep wT coeffWs alphaWs) (c, [])
    set Gstep := 28 * N ^ 2 + 11 * N
    change prev.1.1 = _ at ha; change prev.1.2.1 ≤ c.2.1 + j * Gstep at hb; change prev.2.length = j at hl
    change (encUCirc prev.1).length ≤ (encUCirc c).length + (j * Gstep) * (4 * natBitLen (uNumWires c + j * Gstep) + 14) at he
    dsimp only [uSignedRowStep]
    set cw := coeffWs.getD j []
    set aw := alphaWs.getD j []
    have hcwM : cw.length ≤ N := list_getD_length_le coeffWs j N hC
    have hawE : (encList encNat aw).length ≤ N + 1 := by
      dsimp only [aw]; rw [List.getD_eq_getElem?_getD]
      cases h : alphaWs[j]? with
      | none => simp [encList]
      | some l => simp only [Option.getD_some]; have := hA l (List.mem_of_getElem? h); omega
    set r1 := cbUNegTwosVec prev.1 cw
    set r2 := uMuxVec r1.1 wT cw r1.2
    obtain ⟨h1a, h1b, h1l, _, h1e⟩ := cbUNegTwosVec_enc_le prev.1 cw
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := uMuxVec_enc_le r1.1 wT cw r1.2
    change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change r1.2.length = _ at h1l; change (encUCirc r1.1).length ≤ _ at h1e
    change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change ∀ w ∈ r2.2, _ at h2m; change (encUCirc r2.1).length ≤ _ at h2e
    clear_value r1 r2
    have hG1 : 2 * cw.length + cw.length * (28 * cw.length + 2) ≤ 28 * N ^ 2 + 4 * N := by
      have h1 := Nat.mul_le_mul hcwM (show 28 * cw.length + 2 ≤ 28 * N + 2 by omega)
      have h2 : N * (28 * N + 2) = 28 * N ^ 2 + 2 * N := by ring
      omega
    have hG2 : 7 * cw.length ≤ 7 * N := by omega
    have hGeq : j * Gstep + (28 * N ^ 2 + 4 * N) + 7 * N = (j + 1) * Gstep := by dsimp only [Gstep]; ring
    have hnw_p : uNumWires prev.1 ≤ uNumWires c + j * Gstep := by unfold uNumWires; omega
    have hnw1 : uNumWires r1.1 ≤ uNumWires c + j * Gstep + (28 * N ^ 2 + 4 * N) := by unfold uNumWires; omega
    refine ⟨by omega, by omega, by simp [hl], ?_, ?_⟩
    · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨by dsimp only; omega, fun w hw => by dsimp only at hw; have := h2m w hw; omega, hawE⟩
      · exact ⟨(htm t ht').1, fun w hw => by have := (htm t ht').2.1 w hw; omega, (htm t ht').2.2⟩
    · set B0 := natBitLen (uNumWires c + (j + 1) * Gstep)
      have hnw_le1 : uNumWires prev.1 + (28 * N ^ 2 + 4 * N) ≤ uNumWires c + (j + 1) * Gstep := by omega
      have h1e' := uCirc_enc_mono_G h1e hG1 (natBitLen_mono' hnw_le1) le_rfl
      have hs1 := uCirc_enc_step_add he h1e' (B := B0) (C := 14) (natBitLen_mono' (by omega)) le_rfl le_rfl le_rfl
      have h2e' : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + (7 * N) * (4 * B0 + 14) := by
        have hring : cw.length * (28 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 98) =
            (7 * cw.length) * (4 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 14) := by ring
        have h2e1 : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + (7 * cw.length) * (4 * natBitLen (uNumWires r1.1 + 7 * cw.length) + 14) := by
          linarith only [h2e, hring]
        exact uCirc_enc_mono_G h2e1 hG2 (natBitLen_mono' (by omega)) le_rfl
      have hs2 := uCirc_enc_step_add hs1 h2e' (B := B0) (C := 14) le_rfl le_rfl le_rfl le_rfl
      rw [hGeq] at hs2; exact hs2

lemma uBuildSignedRow_enc_le (m W : ℕ) (c : UCirc) (coeffWs alphaWs : List (List ℕ)) (wT M Wα : ℕ)
    (hWM : W ≤ M) (hmM : m ≤ M) (hC : ∀ l ∈ coeffWs, l.length ≤ M) (hA : ∀ l ∈ alphaWs, l.length ≤ M)
    (hAM : ∀ l ∈ alphaWs, ∀ w ∈ l, w < Wα) :
    let res := uBuildSignedRow m W c coeffWs alphaWs wT
    let G := (W + 1) + coeffWs.length * (28 * M ^ 2 + 11 * M)
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2.length ≤ coeffWs.length + 1 ∧
    (∀ t ∈ res.2, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
    (∀ t ∈ res.2, (∀ w ∈ t.1, w < uNumWires c + G) ∧ (∀ w ∈ t.2, w < max Wα (uNumWires c + G))) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold uBuildSignedRow; dsimp only
  split_ifs with h0
  · dsimp only []
    obtain ⟨h0a, h0b, h0l, h0m, h0e⟩ := uConstNat_enc_le c W 0
    obtain ⟨hfa, hfb, hfw, hfe⟩ := uConst_enc_le (uConstNat c W 0).1 false
    refine ⟨by omega, by omega, by simp, ?_, ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨by dsimp only; omega, by simp; omega⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      refine ⟨fun w hw => by have := h0m w hw; omega, fun w hw => by rw [List.mem_replicate] at hw; rcases hw with ⟨_, rfl⟩; unfold uNumWires; omega⟩
    · set G := (W + 1) + coeffWs.length * (28 * M ^ 2 + 11 * M)
      set B := natBitLen (uNumWires c + G)
      have h0e' : (encUCirc (uConstNat c W 0).1).length ≤ (encUCirc c).length + W * (4 * B + 14) := by
        have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
      have hfe' : (encUCirc (uConst (uConstNat c W 0).1 false).1).length ≤ (encUCirc (uConstNat c W 0).1).length + 1 * (4 * B + 14) := by omega
      have hs := uCirc_enc_step_add h0e' hfe' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
      have hle : (W + 1) * (4 * B + 14) ≤ G * (4 * B + 14) := Nat.mul_le_mul_right _ (by omega)
      omega
  · obtain ⟨ha, hb, hl, htl, htm, he⟩ := uSignedRow_foldl_enc_le wT coeffWs alphaWs c coeffWs.length M Wα hC hA hAM
    set G0 := coeffWs.length * (28 * M ^ 2 + 11 * M)
    set G := (W + 1) + G0
    refine ⟨ha, by dsimp only [G, G0]; omega, by simp [hl],
      fun t ht => htl t (List.mem_reverse.mp ht),
      fun t ht => ⟨fun w hw => by have := (htm t (List.mem_reverse.mp ht)).1 w hw; dsimp only [G, G0]; omega,
                   fun w hw => by have := (htm t (List.mem_reverse.mp ht)).2 w hw; omega⟩, ?_⟩
    exact uCirc_enc_mono_G he (by dsimp only [G, G0]; omega) le_rfl le_rfl

lemma uBuildSignedRow_polyTM :
    PolyTM
      (encProd (encProd encUnary encUnary)
        (encProd encUCirc (encProd (encList (encList encNat)) (encProd (encList (encList encNat)) encNat))))
      (encProd encUCirc (encList encURowTerm))
      (fun p => uBuildSignedRow p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let eL := encList encNat
  let eLL := encList eL
  let eR := encList encURowTerm
  let eIn := encProd (encProd encUnary encUnary) (encProd encUCirc (encProd eLL (encProd eLL encNat)))
  let eS := encProd encUCirc eR
  have hCond : PolyTM eIn encBool (fun p => p.2.2.1.length == 0) :=
    PolyTM.comp₂
      (PolyTM.comp' (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.listLen (splitEncList splitEncNat)))
      (PolyTM.const eIn encNat 0) PolyTM.natBeq
  have hThen : PolyTM eIn eS (fun p =>
      let r0 := uConstNat p.2.1 p.1.2 0
      let rf := uConst r0.1 false
      (rf.1, [(r0.2, List.replicate p.1.1 rf.2)])) := by
    have hR0 : PolyTM eIn (encProd encUCirc eL) (fun p => uConstNat p.2.1 p.1.2 0) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.const eIn encNat 0))) uConstNat_polyTM
    have hRf : PolyTM eIn (encProd encUCirc encNat) (fun p => uConst (uConstNat p.2.1 p.1.2 0).1 false) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hR0) (PolyTM.const eIn encBool false)) uConst_polyTM
    have hM : PolyTM eIn encNat (fun p => p.1.1) := PolyTM.toNat_of (PolyTM.fst_of PolyTM.fst)
    have hRep := PolyTM.listReplicate_on hM (PolyTM.snd_of hRf) Polynomial.X (fun p => by
      have h1 : p.1.1 ≤ (encUnary p.1.1).length := by simp [encUnary]
      have h2 : (encUnary p.1.1).length ≤ (eIn p).length :=
        le_trans (left_le_encProd_length encUnary encUnary p.1) (left_le_encProd_length _ _ p)
      simpa only [Polynomial.eval_X] using le_trans h1 h2)
    have hTerm : PolyTM eIn encURowTerm (fun p =>
        let r0 := uConstNat p.2.1 p.1.2 0
        let rf := uConst r0.1 false
        (r0.2, List.replicate p.1.1 rf.2)) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.snd_of hR0) hRep) PolyTM.prod_to_cat
    exact PolyTM.pair (PolyTM.fst_of hRf) (PolyTM.comp' (PolyTM.pair hTerm (PolyTM.const eIn eR [])) (PolyTM.listCons encURowTerm))
  have hElse : PolyTM eIn eS (fun p =>
      let r := (List.range p.2.2.1.length).foldl (uSignedRowStep p.2.2.2.2 p.2.2.1 p.2.2.2.1) (p.2.1, [])
      (r.1, r.2.reverse)) := by
    let eEnv := encProd encNat (encProd eLL eLL)
    have hStep : PolyTM (encProd eEnv (encProd eS encNat)) eS
        (fun t => uSignedRowStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
      let eStepIn := encProd eEnv (encProd eS encNat)
      have hS1 : PolyTM eStepIn (encProd (encProd (encProd encNat (encProd eL eL)) eR) (encProd encUCirc eL))
          (fun t =>
            let cw := t.1.2.1.getD t.2.2 []
            let aw := t.1.2.2.getD t.2.2 []
            (((t.1.1, (cw, aw)), t.2.1.2), cbUNegTwosVec t.2.1.1 cw)) := by
        have hCW : PolyTM eStepIn eL (fun t => t.1.2.1.getD t.2.2 []) :=
          PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
            (PolyTM.listGetD (splitEncList splitEncNat) [])
        have hAW : PolyTM eStepIn eL (fun t => t.1.2.2.getD t.2.2 []) :=
          PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
            (PolyTM.listGetD (splitEncList splitEncNat) [])
        have hR1 : PolyTM eStepIn (encProd encUCirc eL) (fun t => cbUNegTwosVec t.2.1.1 (t.1.2.1.getD t.2.2 [])) :=
          PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) hCW) cbUNegTwosVec_polyTM
        exact PolyTM.pair (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair hCW hAW))
          (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))) hR1
      have hS2 : PolyTM (encProd (encProd (encProd encNat (encProd eL eL)) eR) (encProd encUCirc eL)) eS
          (fun q =>
            let r2 := uMuxVec q.2.1 q.1.1.1 q.1.1.2.1 q.2.2
            (r2.1, (r2.2, q.1.1.2.2) :: q.1.2)) := by
        have hR2 : PolyTM (encProd (encProd (encProd encNat (encProd eL eL)) eR) (encProd encUCirc eL)) (encProd encUCirc eL)
            (fun q => uMuxVec q.2.1 q.1.1.1 q.1.1.2.1 q.2.2) :=
          PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
            (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
              (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))) (PolyTM.snd_of PolyTM.snd)))) uMuxVec_polyTM
        have hTerm : PolyTM (encProd (encProd (encProd encNat (encProd eL eL)) eR) (encProd encUCirc eL)) encURowTerm
            (fun q => ((uMuxVec q.2.1 q.1.1.1 q.1.1.2.1 q.2.2).2, q.1.1.2.2)) :=
          PolyTM.comp' (PolyTM.pair (PolyTM.snd_of hR2) (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))) PolyTM.prod_to_cat
        exact PolyTM.pair (PolyTM.fst_of hR2)
          (PolyTM.comp' (PolyTM.pair hTerm (PolyTM.snd_of PolyTM.fst)) (PolyTM.listCons encURowTerm))
      exact PolyTM.of_eq (fun _ => rfl) (hS1.comp' hS2)
    have hEnv : PolyTM eIn eEnv (fun p => (p.2.2.2.2, (p.2.2.1, p.2.2.2.1))) :=
      PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
        (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
    have hInit : PolyTM eIn eS (fun p => (p.2.1, [])) :=
      PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.const eIn eR [])
    have hSteps : PolyTM eIn encNat (fun p => p.2.2.1.length) :=
      PolyTM.comp' (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.listLen (splitEncList splitEncNat))
    let B : Polynomial ℕ := Polynomial.C 10000 * Polynomial.X ^ 4 + Polynomial.C 10000 * Polynomial.X ^ 3 +
      Polynomial.C 10000 * Polynomial.X ^ 2 + Polynomial.C 10000 * Polynomial.X + Polynomial.C 5000
    have hLoop := PolyTM.natLoop_on hEnv hInit hSteps Polynomial.X (fun p => by
      have h1 : p.2.2.1.length + 1 ≤ (eLL p.2.2.1).length := encList_length_ge eL _
      have h2 : (eLL p.2.2.1).length ≤ (eIn p).length :=
        le_trans (left_le_encProd_length eLL _ p.2.2)
          (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p))
      simpa only [Polynomial.eval_X] using by omega) hStep B (fun p k hk => by
        set N := (eIn p).length
        have hc : (encUCirc p.2.1).length ≤ N :=
          le_trans (left_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p)
        have hC_le : (eLL p.2.2.1).length ≤ N :=
          le_trans (left_le_encProd_length eLL _ p.2.2)
            (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p))
        have hA_le : (eLL p.2.2.2.1).length ≤ N :=
          le_trans (left_le_encProd_length eLL encNat p.2.2.2)
            (le_trans (right_le_encProd_length eLL _ p.2.2)
              (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p)))
        have hkN : k ≤ N := by have := encList_length_ge eL p.2.2.1; dsimp only [eLL] at hC_le; omega
        have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
        have hC_mem : ∀ l ∈ p.2.2.1, l.length ≤ N := fun l hl => by
          have h1 : l.length + 1 ≤ (eL l).length := encList_length_ge encNat l
          have h2 : (eL l).length ≤ (eLL p.2.2.1).length := encList_mem_length_le eL hl
          omega
        have hA_enc : ∀ l ∈ p.2.2.2.1, (encList encNat l).length ≤ N := fun l hl =>
          le_trans (encList_mem_length_le eL hl) hA_le
        set r := (List.range k).foldl (uSignedRowStep p.2.2.2.2 p.2.2.1 p.2.2.2.1) (p.2.1, [])
        obtain ⟨_, _, hl, htm, he_r⟩ := uSignedRow_foldl_enc_le_any p.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.1 k N hC_mem hA_enc
        change r.2.length = k at hl
        set G := k * (28 * N ^ 2 + 11 * N)
        have hG_le : G ≤ 28 * N ^ 3 + 11 * N ^ 2 := by
          have h1 := Nat.mul_le_mul hkN (le_refl (28 * N ^ 2 + 11 * N))
          have h2 : N * (28 * N ^ 2 + 11 * N) = 28 * N ^ 3 + 11 * N ^ 2 := by ring
          dsimp only [G]; omega
        have hblG : natBitLen (uNumWires p.2.1 + G) ≤ 8 * N + 25 := by
          have h1 := natBitLen_add_le' (uNumWires p.2.1) G
          have h2 : G ≤ (N + 1) * ((N + 1) * (28 * (N + 1))) := by
            have hring : (N + 1) * ((N + 1) * (28 * (N + 1))) = 28 * N ^ 3 + 84 * N ^ 2 + 84 * N + 28 := by ring
            omega
          have h3 := natBitLen_mono' h2
          have h4 := natBitLen_mul_le' (N + 1) ((N + 1) * (28 * (N + 1)))
          have h5 := natBitLen_mul_le' (N + 1) (28 * (N + 1))
          have h6 := natBitLen_mul_le' 28 (N + 1)
          have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
          have h28 : natBitLen 28 = 5 := by unfold natBitLen; norm_num
          omega
        have he_r' : (encUCirc r.1).length ≤ N + (28 * N ^ 3 + 11 * N ^ 2) * (4 * (8 * N + 25) + 14) := by
          have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2.1 + G) + 14 ≤ 4 * (8 * N + 25) + 14 by omega)
          have he_r1 : (encUCirc r.1).length ≤ (encUCirc p.2.1).length + G * (4 * natBitLen (uNumWires p.2.1 + G) + 14) := he_r
          linarith only [he_r1, hmul, hc]
        have hR_r' : (encList encURowTerm r.2).length ≤ N * (N * (2 * (8 * N + 25) + 2) + N + 3) + 1 := by
          have h1 := encList_length_le_of_forall encURowTerm r.2 (N * (2 * (8 * N + 25) + 2) + N + 2) (fun t ht => by
            rcases htm t ht with ⟨ht1l, ht1m, ht2e⟩
            have hc1 := encList_length_le_of_forall encNat t.1 (2 * (8 * N + 25) + 1) (fun w hw => by
              have := encNat_length_le w; have := natBitLen_mono' (le_of_lt (ht1m w hw)); omega)
            have hmul := Nat.mul_le_mul ht1l (le_refl (2 * (8 * N + 25) + 2))
            dsimp only [encURowTerm, encCat]; simp only [List.length_append]
            linarith only [hc1, hmul, ht2e])
          have hmul := Nat.mul_le_mul (show r.2.length ≤ N by omega) (le_refl (N * (2 * (8 * N + 25) + 2) + N + 3))
          linarith only [h1, hmul]
        have hp1 := encProd_length encUCirc eR r
        have hB : B.eval N = 10000 * N ^ 4 + 10000 * N ^ 3 + 10000 * N ^ 2 + 10000 * N + 5000 := by simp [B]
        change (eS r).length ≤ B.eval N
        dsimp only [eS, eR] at hp1 ⊢; rw [hp1, hB]
        have hr1 : (28 * N ^ 3 + 11 * N ^ 2) * (4 * (8 * N + 25) + 14) = 896 * N ^ 4 + 3544 * N ^ 3 + 1254 * N ^ 2 := by ring
        have hr2 : N * (N * (2 * (8 * N + 25) + 2) + N + 3) = 16 * N ^ 3 + 53 * N ^ 2 + 3 * N := by ring
        rw [hr1] at he_r'; rw [hr2] at hR_r'; omega)
    have hRev : PolyTM eS eS (fun r => (r.1, r.2.reverse)) :=
      PolyTM.pair PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.listReverse splitEncURowTerm))
    exact PolyTM.of_eq (fun _ => rfl) (hLoop.comp' hRev)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite hCond hThen hElse)

def uRowOfRaw {m W : ℕ} (row : List (RawRowTerm m W)) : List URowTerm :=
  row.map fun t => (List.ofFn t.coeffW, List.ofFn t.alphaW)

lemma uCircOfCB_buildSignedRow (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f)
    (wT : ℕ) (ltT : wT < pt.cb'.numWires) {sT : (Fin (witnessLen X) → Bool) → Bool}
    (corT : ∀ w, pt.cb'.eval w wT ltT = sT w) :
    uBuildSignedRow X.m (uniformBitWidth X) (uCircOfCB pt.cb')
      (List.ofFn (fun t => List.ofFn (pt.coeffW t)))
      (List.ofFn (fun t => List.ofFn (pt.alphaW t))) wT =
      let r := buildSignedRow X hm cb f hf pt wT ltT corT
      (uCircOfCB r.1.1, uRowOfRaw r.1.2) := by
  rcases f with _ | ⟨mon0, tl⟩
  · unfold uBuildSignedRow buildSignedRow; dsimp only [List.length_nil, uRowOfRaw]
    simp only [List.length_ofFn, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.ofFn_const,
      uCircOfCB_mkConstVec_cb, uCircOfCB_mkConstVec_wires, uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire]
  · set coeffWs := List.ofFn (fun t => List.ofFn (pt.coeffW t))
    set alphaWs := List.ofFn (fun t => List.ofFn (pt.alphaW t))
    have hCoeffGet : ∀ (i : ℕ) (hi : i < (mon0 :: tl).length), coeffWs.getD i [] = List.ofFn (pt.coeffW ⟨i, hi⟩) := by
      intro i hi; dsimp only [coeffWs]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [Nat.lt_succ_iff.mp hi]
    have hAlphaGet : ∀ (i : ℕ) (hi : i < (mon0 :: tl).length), alphaWs.getD i [] = List.ofFn (pt.alphaW ⟨i, hi⟩) := by
      intro i hi; dsimp only [alphaWs]; rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [Nat.lt_succ_iff.mp hi]
    have hGo : ∀ (k : ℕ) (hk : k ≤ (mon0 :: tl).length),
        (List.range k).foldl (uSignedRowStep wT coeffWs alphaWs) (uCircOfCB pt.cb', []) =
          let r := buildSignedRow.go X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl k hk
          (uCircOfCB r.1.1, (uRowOfRaw r.1.2).reverse) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil]
        have hz := nat_brecOn_zero_eq
          (buildSignedRow.go X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl)
          (buildSignedRow.go._f X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl)
          (fun _ => by delta buildSignedRow.go; rfl)
        conv_rhs => rw [hz]; delta buildSignedRow.go._f
        rfl
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        let g {P : CircuitBuilder (witnessLen X) × List (RawRowTerm X.m (uniformBitWidth X)) → Prop} (res : { r // P r }) : UCirc × List URowTerm :=
          (uCircOfCB res.1.1, (uRowOfRaw res.1.2).reverse)
        change _ = g _
        have ⟨b_go, hb_go⟩ := nat_brecOn_succ_eq
          (buildSignedRow.go X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl)
          (buildSignedRow.go._f X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl)
          (fun _ => by delta buildSignedRow.go; rfl) k
        conv_rhs =>
          arg 1
          rw [hb_go]
          delta buildSignedRow.go._f
          whnf
        dsimp (config := { iota := false, beta := false, zeta := false, proj := true }) only []
        rcases buildSignedRow.go X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl k (by omega) with
          ⟨⟨cb1, prevRows⟩, _, _, _, _⟩
        dsimp (config := { iota := true, beta := true, zeta := false, proj := false }) only [g, uRowOfRaw]
        dsimp only [uSignedRowStep]
        rw [hCoeffGet k hk, hAlphaGet k hk]
        simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append,
          uCircOfCB_mkNegTwosVec_cb, uCircOfCB_mkNegTwosVec_wires,
          uCircOfCB_mkMuxVec_cb, uCircOfCB_mkMuxVec_wires]
    unfold uBuildSignedRow buildSignedRow
    dsimp only [List.length_cons]
    change (if coeffWs.length == 0 then _ else _) = _
    rw [show coeffWs.length = tl.length + 1 by simp [coeffWs]]
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    have hGoF := hGo (tl.length + 1) le_rfl
    rw [hGoF]
    rcases buildSignedRow.go X hm cb (mon0 :: tl) pt wT ltT corT (uniformBitWidth_ge_four X) (poly_bounds_of_mem X (mon0 :: tl) hf) tl.length rfl (tl.length + 1) le_rfl with
      ⟨⟨cbF, rowsF⟩, _, _, _, _⟩
    simp only [List.reverse_reverse]

/-! ### 2C.7. Formula Compilation (`uBuildFormula`) and `toWeakRowSystem_polyTM_of_bound` -/

abbrev UFItem := ℕ × ℕ × List (List URowTerm)

def encUFItem : UFItem → List Bool :=
  encProd encNat (encProd encNat (encList (encList encURowTerm)))

lemma splitEncUFItem : HasPolySplitter encUFItem :=
  HasPolySplitter.prod (HasPolySplitter.prod (splitEncList (splitEncList splitEncURowTerm)))

def uBuildFormulaStep (m n W : ℕ) (ds : List ℕ) (st : UCirc × ℕ × List UFItem) (tok : UQFToken) :
    UCirc × ℕ × List UFItem :=
  let c := st.1
  let geOff := st.2.1
  let stk := st.2.2
  if tok.1 == 0 then
    let pt := uBuildPolyTerms m n W ds c tok.2
    let ez := uBuildExactZero W pt.1 pt.2.1 pt.2.2.2
    let rt := uConst ez.1 true
    (rt.1, geOff, (ez.2, rt.2, []) :: stk)
  else if tok.1 == 1 then
    let tIdx := n * m + n + geOff
    let pt := uBuildPolyTerms m n W ds c tok.2
    let ez := uBuildExactZero W pt.1 pt.2.1 pt.2.2.2
    let rNotT := uNot ez.1 tIdx
    let rBad := uAnd rNotT.1 rNotT.2 ez.2
    let rExcl := uNot rBad.1 rBad.2
    let sr := uBuildSignedRow m W rExcl.1 pt.2.1 pt.2.2.1 tIdx
    (sr.1, geOff + 1, (tIdx, rExcl.2, [sr.2]) :: stk)
  else if tok.1 == 2 then
    let rb := uConst c false
    let rt := uConst rb.1 true
    (rt.1, geOff, (rb.2, rt.2, []) :: stk)
  else if tok.1 == 3 then
    let rb := uConst c true
    let rt := uConst rb.1 true
    (rt.1, geOff, (rb.2, rt.2, []) :: stk)
  else if tok.1 == 4 then
    match stk with
    | [] => st
    | a :: rest =>
      let rn := uNot c a.1
      (rn.1, geOff, (rn.2, a.2.1, a.2.2) :: rest)
  else if tok.1 == 5 then
    match stk with
    | b :: a :: rest =>
      let rv := uAnd c a.1 b.1
      let re := uAnd rv.1 a.2.1 b.2.1
      (re.1, geOff, (rv.2, re.2, a.2.2 ++ b.2.2) :: rest)
    | _ => st
  else
    match stk with
    | b :: a :: rest =>
      let rv := uOr c a.1 b.1
      let re := uAnd rv.1 a.2.1 b.2.1
      (re.1, geOff, (rv.2, re.2, a.2.2 ++ b.2.2) :: rest)
    | _ => st

def uBuildFormula (m n W : ℕ) (ds : List ℕ) (c : UCirc) (toks : List UQFToken) : UCirc × UFItem :=
  let r := toks.foldl (uBuildFormulaStep m n W ds) (c, 0, [])
  (r.1, r.2.2.headD (0, 0, []))

def uFormGStep (M : ℕ) : ℕ :=
  let Gmon := (M + 1) + M * ((28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10)) +
    (M + M * (28 * M ^ 2 + 11 * M))
  let Gpt := M * Gmon
  let Gez := 1 + M * (M + M * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + M + (9 * M + 1) + 1)
  let Gsr := (M + 1) + M * (28 * M ^ 2 + 11 * M)
  Gpt + Gez + Gsr + 10

set_option maxHeartbeats 800000 in
lemma uBuildFormulaStep_enc_le (m n W : ℕ) (ds : List ℕ) (c : UCirc) (geOff : ℕ) (stk : List UFItem)
    (tok : UQFToken) (M Wmax : ℕ)
    (hmM : m ≤ M) (hnM : n ≤ M) (hWM : W ≤ M) (hdsM : ds.length ≤ M) (hflM : tok.2.length ≤ M)
    (hW1 : uNumWires c + uFormGStep M ≤ Wmax) (hW2 : n * m + n + geOff + 1 ≤ Wmax)
    (hStkW : ∀ it ∈ stk, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax)
    (hStkRL : ∀ it ∈ stk, ∀ row ∈ it.2.2, row.length ≤ M + 1)
    (hStkTL : ∀ it ∈ stk, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M)
    (hStkTW : ∀ it ∈ stk, ∀ row ∈ it.2.2, ∀ t ∈ row,
      (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) :
    let res := uBuildFormulaStep m n W ds (c, geOff, stk) tok
    let G := uFormGStep M
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2.1 ≤ geOff + 1 ∧
    res.2.2.length ≤ stk.length + 1 ∧
    (res.2.2.map (fun it => it.2.2.length)).sum ≤ (stk.map (fun it => it.2.2.length)).sum + 1 ∧
    (∀ it ∈ res.2.2, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, row.length ≤ M + 1) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, ∀ t ∈ row,
      (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  set G := uFormGStep M
  have hG_ge10 : 10 ≤ G := by dsimp only [G, uFormGStep]; omega
  unfold uBuildFormulaStep; dsimp only
  split_ifs with h0 h1 h2 h3 h4 h5
  · -- tag 0: eqZero
    obtain ⟨hpa, hpb, hpl1, hpl2, hpl3, hpcL, hpaL, hprL, hpcW, hpaW, hprW, hpe⟩ := uBuildPolyTerms_enc_le m n W ds c tok.2
    set pt := uBuildPolyTerms m n W ds c tok.2
    set Gmon0 := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    set Gpt0 := tok.2.length * Gmon0
    have hGmon_le : Gmon0 ≤ (M + 1) + M * ((28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10)) +
        (M + M * (28 * M ^ 2 + 11 * M)) := by
      have hW2' : W ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hWM 2
      have h1 := Nat.mul_le_mul hmM (show 56 * W ^ 2 + 22 * W + 10 ≤ 56 * M ^ 2 + 22 * M + 10 by omega)
      have h2 := Nat.mul_le_mul hnM (show (28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10) ≤
        (28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10) by omega)
      have h3 := Nat.mul_le_mul hdsM (show 28 * W ^ 2 + 11 * W ≤ 28 * M ^ 2 + 11 * M by omega)
      dsimp only [Gmon0]; omega
    have hGpt_le : Gpt0 ≤ M * ((M + 1) + M * ((28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10)) +
        (M + M * (28 * M ^ 2 + 11 * M))) := Nat.mul_le_mul hflM hGmon_le
    obtain ⟨hea, heb, hew, hee⟩ := uAllGroups_foldl_enc_le W pt.2.1 pt.2.2.2 pt.1 pt.2.2.2.length M hWM
      (fun l hl => by rw [hpcL l hl]; exact hWM) (fun l hl => by rw [hprL l hl]; exact hWM)
    set ez := uBuildExactZero W pt.1 pt.2.1 pt.2.2.2
    change ez.1.1 = pt.1.1 at hea
    change ez.1.2.1 ≤ pt.1.2.1 + _ at heb
    change ez.2 < uNumWires pt.1 + _ at hew
    set Gez0 := 1 + pt.2.2.2.length * (W + pt.2.2.2.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + W + (9 * M + 1) + 1)
    change (encUCirc pt.1).length ≤ (encUCirc c).length + Gpt0 * (4 * natBitLen (uNumWires c + Gpt0) + 14) at hpe
    change (encUCirc ez.1).length ≤ (encUCirc pt.1).length + Gez0 * (4 * natBitLen (uNumWires pt.1 + Gez0) + 14) at hee
    have hGez_le : Gez0 ≤ 1 + M * (M + M * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + M + (9 * M + 1) + 1) := by
      have h1 : pt.2.2.2.length ≤ M := by omega
      have h2 := Nat.mul_le_mul h1 (le_refl (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2))
      have h3 := Nat.mul_le_mul h1 (show W + pt.2.2.2.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + W + (9 * M + 1) + 1 ≤
        M + M * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + M + (9 * M + 1) + 1 by omega)
      dsimp only [Gez0]; omega
    obtain ⟨hta, htb, htw, hte⟩ := uConst_enc_le ez.1 true
    set rt := uConst ez.1 true
    have hGsum : Gpt0 + Gez0 + 1 ≤ G := by dsimp only [G, uFormGStep]; omega
    have hnw_pt : uNumWires pt.1 = uNumWires c + Gpt0 := by unfold uNumWires; omega
    have hnw_ez : uNumWires ez.1 ≤ uNumWires c + Gpt0 + Gez0 := by unfold uNumWires; omega
    change rt.1.1 = c.1 ∧ rt.1.2.1 ≤ c.2.1 + G ∧ geOff ≤ geOff + 1 ∧
      ((ez.2, rt.2, []) :: stk).length ≤ stk.length + 1 ∧
      (((ez.2, rt.2, []) :: stk).map (fun it => it.2.2.length)).sum ≤ (stk.map (fun it => it.2.2.length)).sum + 1 ∧
      (∀ it ∈ (ez.2, rt.2, []) :: stk, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax) ∧
      (∀ it ∈ (ez.2, rt.2, []) :: stk, ∀ row ∈ it.2.2, row.length ≤ M + 1) ∧
      (∀ it ∈ (ez.2, rt.2, []) :: stk, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
      (∀ it ∈ (ez.2, rt.2, []) :: stk, ∀ row ∈ it.2.2, ∀ t ∈ row, (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) ∧
      (encUCirc rt.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14)
    clear_value pt ez rt Gmon0 Gpt0 Gez0
    refine ⟨by omega, by omega, by omega, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
      · refine ⟨by dsimp only; omega, by dsimp only; unfold uNumWires at hnw_ez hW1; omega⟩
      · exact hStkW it hit'
    · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkRL it hit' row hrow
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTL it hit' row hrow t ht
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTW it hit' row hrow t ht
    · clear_value G
      set B0 := natBitLen (uNumWires c + G)
      have hs1 := uCirc_enc_step_add hpe hee (B := B0) (C := 14)
        (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
      have hte' : (encUCirc rt.1).length ≤ (encUCirc ez.1).length + 1 * (4 * B0 + 14) := by omega
      have hs2 := uCirc_enc_step_add hs1 hte' (B := B0) (C := 14) le_rfl le_rfl le_rfl le_rfl
      have hmul := Nat.mul_le_mul_right (4 * B0 + 14) hGsum
      linarith only [hs2, hmul]
  · -- tag 1: geZero
    set tIdx := n * m + n + geOff
    obtain ⟨hpa, hpb, hpl1, hpl2, hpl3, hpcL, hpaL, hprL, hpcW, hpaW, hprW, hpe⟩ := uBuildPolyTerms_enc_le m n W ds c tok.2
    set pt := uBuildPolyTerms m n W ds c tok.2
    set Gmon0 := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    set Gpt0 := tok.2.length * Gmon0
    have hGmon_le : Gmon0 ≤ (M + 1) + M * ((28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10)) +
        (M + M * (28 * M ^ 2 + 11 * M)) := by
      have hW2' : W ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hWM 2
      have h1 := Nat.mul_le_mul hmM (show 56 * W ^ 2 + 22 * W + 10 ≤ 56 * M ^ 2 + 22 * M + 10 by omega)
      have h2 := Nat.mul_le_mul hnM (show (28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10) ≤
        (28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10) by omega)
      have h3 := Nat.mul_le_mul hdsM (show 28 * W ^ 2 + 11 * W ≤ 28 * M ^ 2 + 11 * M by omega)
      dsimp only [Gmon0]; omega
    have hGpt_le : Gpt0 ≤ M * ((M + 1) + M * ((28 * M ^ 2 + 11 * M + 3) + M * (56 * M ^ 2 + 22 * M + 10)) +
        (M + M * (28 * M ^ 2 + 11 * M))) := Nat.mul_le_mul hflM hGmon_le
    obtain ⟨hea, heb, hew, hee⟩ := uAllGroups_foldl_enc_le W pt.2.1 pt.2.2.2 pt.1 pt.2.2.2.length M hWM
      (fun l hl => by rw [hpcL l hl]; exact hWM) (fun l hl => by rw [hprL l hl]; exact hWM)
    set ez := uBuildExactZero W pt.1 pt.2.1 pt.2.2.2
    change ez.1.1 = pt.1.1 at hea
    change ez.1.2.1 ≤ pt.1.2.1 + _ at heb
    change ez.2 < uNumWires pt.1 + _ at hew
    set Gez0 := 1 + pt.2.2.2.length * (W + pt.2.2.2.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + W + (9 * M + 1) + 1)
    change (encUCirc pt.1).length ≤ (encUCirc c).length + Gpt0 * (4 * natBitLen (uNumWires c + Gpt0) + 14) at hpe
    change (encUCirc ez.1).length ≤ (encUCirc pt.1).length + Gez0 * (4 * natBitLen (uNumWires pt.1 + Gez0) + 14) at hee
    have hGez_le : Gez0 ≤ 1 + M * (M + M * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + M + (9 * M + 1) + 1) := by
      have h1 : pt.2.2.2.length ≤ M := by omega
      have h2 := Nat.mul_le_mul h1 (le_refl (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2))
      have h3 := Nat.mul_le_mul h1 (show W + pt.2.2.2.length * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + W + (9 * M + 1) + 1 ≤
        M + M * (120 * M ^ 3 + 484 * M ^ 2 + 346 * M + 2) + M + (9 * M + 1) + 1 by omega)
      dsimp only [Gez0]; omega
    obtain ⟨hna, hnb, hnw, hne⟩ := uNot_enc_le ez.1 tIdx
    set rNotT := uNot ez.1 tIdx
    obtain ⟨hba, hbb, hbw, hbe⟩ := uAnd_enc_le rNotT.1 rNotT.2 ez.2
    set rBad := uAnd rNotT.1 rNotT.2 ez.2
    obtain ⟨hxa, hxb, hxw, hxe⟩ := uNot_enc_le rBad.1 rBad.2
    set rExcl := uNot rBad.1 rBad.2
    have hnw_pt : uNumWires pt.1 = uNumWires c + Gpt0 := by unfold uNumWires; omega
    have hnw_ez : uNumWires ez.1 ≤ uNumWires c + Gpt0 + Gez0 := by unfold uNumWires; omega
    have hnw_ex : uNumWires rExcl.1 ≤ uNumWires c + Gpt0 + Gez0 + 3 := by unfold uNumWires; omega
    obtain ⟨hsa, hsb, hsl, hstl, hstw, hse⟩ := uBuildSignedRow_enc_le m W rExcl.1 pt.2.1 pt.2.2.1 tIdx M (uNumWires c + Gpt0) hWM hmM
      (fun l hl => by rw [hpcL l hl]; exact hWM) (fun l hl => by rw [hpaL l hl]; exact hmM) hpaW
    set sr := uBuildSignedRow m W rExcl.1 pt.2.1 pt.2.2.1 tIdx
    set Gsr0 := (W + 1) + pt.2.1.length * (28 * M ^ 2 + 11 * M)
    change (encUCirc sr.1).length ≤ (encUCirc rExcl.1).length + Gsr0 * (4 * natBitLen (uNumWires rExcl.1 + Gsr0) + 14) at hse
    have hGsr_le : Gsr0 ≤ (M + 1) + M * (28 * M ^ 2 + 11 * M) := by
      have h1 := Nat.mul_le_mul (show pt.2.1.length ≤ M by omega) (le_refl (28 * M ^ 2 + 11 * M))
      dsimp only [Gsr0]; omega
    have hGsum : Gpt0 + Gez0 + 3 + Gsr0 ≤ G := by dsimp only [G, uFormGStep]; omega
    change sr.1.1 = c.1 ∧ sr.1.2.1 ≤ c.2.1 + G ∧ geOff + 1 ≤ geOff + 1 ∧
      ((tIdx, rExcl.2, [sr.2]) :: stk).length ≤ stk.length + 1 ∧
      (((tIdx, rExcl.2, [sr.2]) :: stk).map (fun it => it.2.2.length)).sum ≤ (stk.map (fun it => it.2.2.length)).sum + 1 ∧
      (∀ it ∈ (tIdx, rExcl.2, [sr.2]) :: stk, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax) ∧
      (∀ it ∈ (tIdx, rExcl.2, [sr.2]) :: stk, ∀ row ∈ it.2.2, row.length ≤ M + 1) ∧
      (∀ it ∈ (tIdx, rExcl.2, [sr.2]) :: stk, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
      (∀ it ∈ (tIdx, rExcl.2, [sr.2]) :: stk, ∀ row ∈ it.2.2, ∀ t ∈ row, (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) ∧
      (encUCirc sr.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14)
    clear_value pt ez rNotT rBad rExcl sr Gmon0 Gpt0 Gez0 Gsr0
    refine ⟨by omega, by omega, by omega, by simp, by simp [Nat.add_comm], ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
      · refine ⟨by dsimp only [tIdx]; omega, by dsimp only; unfold uNumWires at hnw_ex hW1; omega⟩
      · exact hStkW it hit'
    · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
      · simp only [List.mem_singleton] at hrow; subst hrow; omega
      · exact hStkRL it hit' row hrow
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp only [List.mem_singleton] at hrow; subst hrow; exact hstl t ht
      · exact hStkTL it hit' row hrow t ht
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp only [List.mem_singleton] at hrow; subst hrow
        exact ⟨fun w hw => by have := (hstw t ht).1 w hw; omega,
               fun w hw => by have := (hstw t ht).2 w hw; omega⟩
      · exact hStkTW it hit' row hrow t ht
    · clear_value G
      set B0 := natBitLen (uNumWires c + G)
      have hs1 := uCirc_enc_step_add hpe hee (B := B0) (C := 14)
        (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
      have hne' : (encUCirc rNotT.1).length ≤ (encUCirc ez.1).length + 1 * (4 * B0 + 14) := by
        have := natBitLen_mono' (show uNumWires ez.1 ≤ uNumWires c + G by omega); omega
      have hbe' : (encUCirc rBad.1).length ≤ (encUCirc rNotT.1).length + 1 * (4 * B0 + 14) := by
        have := natBitLen_mono' (show uNumWires rNotT.1 ≤ uNumWires c + G by unfold uNumWires at hnw_ez ⊢; omega); omega
      have hxe' : (encUCirc rExcl.1).length ≤ (encUCirc rBad.1).length + 1 * (4 * B0 + 14) := by
        have := natBitLen_mono' (show uNumWires rBad.1 ≤ uNumWires c + G by unfold uNumWires at hnw_ez ⊢; omega); omega
      have hs2 := uCirc_enc_step_add hs1 hne' (B := B0) (C := 14) le_rfl le_rfl le_rfl le_rfl
      have hs3 := uCirc_enc_step_add hs2 hbe' (B := B0) (C := 14) le_rfl le_rfl le_rfl le_rfl
      have hs4 := uCirc_enc_step_add hs3 hxe' (B := B0) (C := 14) le_rfl le_rfl le_rfl le_rfl
      have hs5 := uCirc_enc_step_add hs4 hse (B := B0) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
      have hmul := Nat.mul_le_mul_right (4 * B0 + 14) (show Gpt0 + Gez0 + 1 + 1 + 1 + Gsr0 ≤ G by omega)
      linarith only [hs5, hmul]
  · -- tag 2: const false
    dsimp only []
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uConst_enc_le c false
    obtain ⟨h2a, h2b, h2w, h2e⟩ := uConst_enc_le (uConst c false).1 true
    refine ⟨by omega, by omega, by omega, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
      · refine ⟨by dsimp only; unfold uNumWires at hW1; omega, by dsimp only; unfold uNumWires at hW1; omega⟩
      · exact hStkW it hit'
    · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkRL it hit' row hrow
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTL it hit' row hrow t ht
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTW it hit' row hrow t ht
    · have h1 := Nat.mul_le_mul_left 2 (show 14 ≤ 4 * natBitLen (uNumWires c + G) + 14 by omega)
      have h2 := Nat.mul_le_mul_right (4 * natBitLen (uNumWires c + G) + 14) (show 2 ≤ G by omega)
      linarith only [h1e, h2e, h1, h2]
  · -- tag 3: const true
    dsimp only []
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uConst_enc_le c true
    obtain ⟨h2a, h2b, h2w, h2e⟩ := uConst_enc_le (uConst c true).1 true
    refine ⟨by omega, by omega, by omega, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
      · refine ⟨by dsimp only; unfold uNumWires at hW1; omega, by dsimp only; unfold uNumWires at hW1; omega⟩
      · exact hStkW it hit'
    · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkRL it hit' row hrow
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTL it hit' row hrow t ht
    · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
      · simp at hrow
      · exact hStkTW it hit' row hrow t ht
    · have h1 := Nat.mul_le_mul_left 2 (show 14 ≤ 4 * natBitLen (uNumWires c + G) + 14 by omega)
      have h2 := Nat.mul_le_mul_right (4 * natBitLen (uNumWires c + G) + 14) (show 2 ≤ G by omega)
      linarith only [h1e, h2e, h1, h2]
  · -- tag 4: not
    cases stk with
    | nil =>
      dsimp only []
      refine ⟨rfl, by omega, by omega, by simp, by simp, by simp, by simp, by simp, by simp, by omega⟩
    | cons a rest =>
      dsimp only []
      obtain ⟨h1a, h1b, h1w, h1e⟩ := uNot_enc_le c a.1
      refine ⟨by omega, by omega, by omega, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
        · have ha := hStkW a (List.mem_cons_self ..)
          refine ⟨by dsimp only; unfold uNumWires at hW1; omega, by dsimp only; omega⟩
        · exact hStkW it (List.mem_cons_of_mem _ hit')
      · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
        · exact hStkRL a (List.mem_cons_self ..) row hrow
        · exact hStkRL it (List.mem_cons_of_mem _ hit') row hrow
      · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
        · exact hStkTL a (List.mem_cons_self ..) row hrow t ht
        · exact hStkTL it (List.mem_cons_of_mem _ hit') row hrow t ht
      · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
        · exact hStkTW a (List.mem_cons_self ..) row hrow t ht
        · exact hStkTW it (List.mem_cons_of_mem _ hit') row hrow t ht
      · have hb := natBitLen_mono' (show uNumWires c ≤ uNumWires c + G by omega)
        have h2 := Nat.mul_le_mul_right (4 * natBitLen (uNumWires c + G) + 14) (show 1 ≤ G by omega)
        linarith only [h1e, hb, h2]
  · -- tag 5: and
    cases stk with
    | nil =>
      dsimp only []
      refine ⟨rfl, by omega, by omega, by simp, by simp, by simp, by simp, by simp, by simp, by omega⟩
    | cons b stk1 =>
      cases stk1 with
      | nil =>
        dsimp only []
        refine ⟨rfl, by omega, by omega, by simp, by simp, hStkW, hStkRL, hStkTL, hStkTW, by omega⟩
      | cons a rest =>
        dsimp only []
        obtain ⟨h1a, h1b, h1w, h1e⟩ := uAnd_enc_le c a.1 b.1
        obtain ⟨h2a, h2b, h2w, h2e⟩ := uAnd_enc_le (uAnd c a.1 b.1).1 a.2.1 b.2.1
        refine ⟨by omega, by omega, by omega, by simp, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
          · refine ⟨by dsimp only; unfold uNumWires at hW1; omega, by dsimp only; unfold uNumWires at hW1; omega⟩
          · exact hStkW it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit'))
        · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkRL a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1
            · exact hStkRL b (List.mem_cons_self ..) row h2
          · exact hStkRL it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow
        · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkTL a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1 t ht
            · exact hStkTL b (List.mem_cons_self ..) row h2 t ht
          · exact hStkTL it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow t ht
        · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkTW a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1 t ht
            · exact hStkTW b (List.mem_cons_self ..) row h2 t ht
          · exact hStkTW it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow t ht
        · have hb1 := natBitLen_mono' (show uNumWires c ≤ uNumWires c + G by omega)
          have hb2 := natBitLen_mono' (show uNumWires (uAnd c a.1 b.1).1 ≤ uNumWires c + G by unfold uNumWires; omega)
          have h2 := Nat.mul_le_mul_right (4 * natBitLen (uNumWires c + G) + 14) (show 2 ≤ G by omega)
          linarith only [h1e, h2e, hb1, hb2, h2]
  · -- tag 6 (else): or
    cases stk with
    | nil =>
      dsimp only []
      refine ⟨rfl, by omega, by omega, by simp, by simp, by simp, by simp, by simp, by simp, by omega⟩
    | cons b stk1 =>
      cases stk1 with
      | nil =>
        dsimp only []
        refine ⟨rfl, by omega, by omega, by simp, by simp, hStkW, hStkRL, hStkTL, hStkTW, by omega⟩
      | cons a rest =>
        dsimp only []
        obtain ⟨h1a, h1b, h1w, h1e⟩ := uOr_enc_le c a.1 b.1
        obtain ⟨h2a, h2b, h2w, h2e⟩ := uAnd_enc_le (uOr c a.1 b.1).1 a.2.1 b.2.1
        refine ⟨by omega, by omega, by omega, by simp, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro it hit; rcases List.mem_cons.mp hit with rfl | hit'
          · refine ⟨by dsimp only; unfold uNumWires at hW1; omega, by dsimp only; unfold uNumWires at hW1; omega⟩
          · exact hStkW it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit'))
        · intro it hit row hrow; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkRL a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1
            · exact hStkRL b (List.mem_cons_self ..) row h2
          · exact hStkRL it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow
        · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkTL a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1 t ht
            · exact hStkTL b (List.mem_cons_self ..) row h2 t ht
          · exact hStkTL it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow t ht
        · intro it hit row hrow t ht; rcases List.mem_cons.mp hit with rfl | hit'
          · rcases List.mem_append.mp hrow with h1 | h2
            · exact hStkTW a (List.mem_cons_of_mem _ (List.mem_cons_self ..)) row h1 t ht
            · exact hStkTW b (List.mem_cons_self ..) row h2 t ht
          · exact hStkTW it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit')) row hrow t ht
        · have hb1 := natBitLen_mono' (show uNumWires c + 4 ≤ uNumWires c + G by omega)
          have hb2 := natBitLen_mono' (show uNumWires (uOr c a.1 b.1).1 ≤ uNumWires c + G by unfold uNumWires; omega)
          have h2 := Nat.mul_le_mul_right (4 * natBitLen (uNumWires c + G) + 14) (show 5 ≤ G by omega)
          linarith only [h1e, h2e, hb1, hb2, h2]

lemma uBuildFormula_foldl_enc_le (m n W : ℕ) (ds : List ℕ) (toks : List UQFToken)
    (c : UCirc) (geOff : ℕ) (stk : List UFItem) (M Wmax : ℕ)
    (hmM : m ≤ M) (hnM : n ≤ M) (hWM : W ≤ M) (hdsM : ds.length ≤ M)
    (htoksM : ∀ tok ∈ toks, tok.2.length ≤ M)
    (hW1 : uNumWires c + toks.length * uFormGStep M ≤ Wmax)
    (hW2 : n * m + n + geOff + toks.length ≤ Wmax)
    (hStkW : ∀ it ∈ stk, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax)
    (hStkRL : ∀ it ∈ stk, ∀ row ∈ it.2.2, row.length ≤ M + 1)
    (hStkTL : ∀ it ∈ stk, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M)
    (hStkTW : ∀ it ∈ stk, ∀ row ∈ it.2.2, ∀ t ∈ row,
      (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) :
    let res := toks.foldl (uBuildFormulaStep m n W ds) (c, geOff, stk)
    let G := toks.length * uFormGStep M
    res.1.1 = c.1 ∧ res.1.2.1 ≤ c.2.1 + G ∧ res.2.1 ≤ geOff + toks.length ∧
    res.2.2.length ≤ stk.length + toks.length ∧
    (res.2.2.map (fun it => it.2.2.length)).sum ≤ (stk.map (fun it => it.2.2.length)).sum + toks.length ∧
    (∀ it ∈ res.2.2, it.1 ≤ Wmax ∧ it.2.1 ≤ Wmax) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, row.length ≤ M + 1) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, ∀ t ∈ row, t.1.length ≤ M ∧ t.2.length ≤ M) ∧
    (∀ it ∈ res.2.2, ∀ row ∈ it.2.2, ∀ t ∈ row,
      (∀ w ∈ t.1, w ≤ Wmax) ∧ (∀ w ∈ t.2, w ≤ Wmax)) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction toks generalizing c geOff stk with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]
    exact ⟨trivial, le_rfl, le_rfl, le_rfl, le_rfl, hStkW, hStkRL, hStkTL, hStkTW, le_rfl⟩
  | cons tok rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hGeq : (rest.length + 1) * uFormGStep M = uFormGStep M + rest.length * uFormGStep M := by ring
    simp only [List.length_cons] at hW1 hW2
    rw [hGeq] at hW1
    obtain ⟨h1a, h1b, h1g, h1l, h1sum, h1w, h1rl, h1tl, h1tw, h1e⟩ :=
      uBuildFormulaStep_enc_le m n W ds c geOff stk tok M Wmax hmM hnM hWM hdsM
        (htoksM tok (List.mem_cons_self ..)) (by omega) (by omega) hStkW hStkRL hStkTL hStkTW
    set s1 := uBuildFormulaStep m n W ds (c, geOff, stk) tok
    have hnw1 : uNumWires s1.1 ≤ uNumWires c + uFormGStep M := by unfold uNumWires; omega
    obtain ⟨h2a, h2b, h2g, h2l, h2sum, h2w, h2rl, h2tl, h2tw, h2e⟩ :=
      ih s1.1 s1.2.1 s1.2.2 (fun t ht => htoksM t (List.mem_cons_of_mem _ ht))
        (by omega) (by omega) h1w h1rl h1tl h1tw
    have hfold_eq : rest.foldl (uBuildFormulaStep m n W ds) (s1.1, s1.2.1, s1.2.2) =
        rest.foldl (uBuildFormulaStep m n W ds) s1 := rfl
    rw [hfold_eq] at h2a h2b h2g h2l h2sum h2w h2rl h2tl h2tw h2e
    refine ⟨by omega, by omega, by omega, by omega, by omega, h2w, h2rl, h2tl, h2tw, ?_⟩
    set B0 := natBitLen (uNumWires c + (rest.length + 1) * uFormGStep M)
    have hs := uCirc_enc_step_add h1e h2e (B := B0) (C := 14)
      (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [← hGeq] at hs; exact hs

lemma uBuildFormulaStep_polyTM :
    PolyTM
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat)))
        (encProd (encProd encUCirc (encProd encNat (encList encUFItem))) encUQFToken))
      (encProd encUCirc (encProd encNat (encList encUFItem)))
      (fun t => uBuildFormulaStep t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  let eEnv := encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat))
  let eSt := encProd encUCirc (encProd encNat (encList encUFItem))
  let eIn := encProd eEnv (encProd eSt encUQFToken)
  let eL := encList encNat
  let eLL := encList eL
  let eRow := encList encURowTerm
  let eRows := encList eRow
  let eStk := encList encUFItem
  have hTokTag : PolyTM eIn encNat (fun t => t.2.2.1) :=
    PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_cat splitEncNat)
  have hTokPoly : PolyTM eIn encUPoly (fun t => t.2.2.2) :=
    PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_cat splitEncNat)
  have hM : PolyTM eIn encUnary (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hN : PolyTM eIn encUnary (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hW : PolyTM eIn encUnary (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hDs : PolyTM eIn eL (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hC : PolyTM eIn encUCirc (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hGe : PolyTM eIn encNat (fun t => t.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
  have hStk : PolyTM eIn eStk (fun t => t.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
  have hPT : PolyTM eIn (encProd encUCirc (encProd eLL (encProd eLL eLL)))
      (fun t => uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.pair hM (PolyTM.pair hN (PolyTM.pair hW hDs))) (PolyTM.pair hC hTokPoly))
      uBuildPolyTerms_polyTM
  have hEZ : PolyTM eIn (encProd encUCirc encNat)
      (fun t =>
        let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
        uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2) :=
    PolyTM.comp' (PolyTM.pair hW (PolyTM.pair (PolyTM.fst_of hPT)
      (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hPT)) (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hPT))))))
      uBuildExactZero_polyTM
  -- Branch 0: eqZero
  have hB0 : PolyTM eIn eSt (fun t =>
      let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
      let ez := uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2
      let rt := uConst ez.1 true
      (rt.1, t.2.1.2.1, (ez.2, rt.2, []) :: t.2.1.2.2)) := by
    have hRT := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hEZ) (PolyTM.const eIn encBool true)) uConst_polyTM
    have hIt : PolyTM eIn encUFItem (fun t =>
        let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
        let ez := uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2
        let rt := uConst ez.1 true
        (ez.2, rt.2, [])) :=
      PolyTM.pair (PolyTM.snd_of hEZ) (PolyTM.pair (PolyTM.snd_of hRT) (PolyTM.const eIn eRows []))
    exact PolyTM.pair (PolyTM.fst_of hRT)
      (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hStk) (PolyTM.listCons encUFItem)))
  -- Branch 1: geZero
  have hB1 : PolyTM eIn eSt (fun t =>
      let tIdx := t.1.1.2 * t.1.1.1 + t.1.1.2 + t.2.1.2.1
      let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
      let ez := uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2
      let rNotT := uNot ez.1 tIdx
      let rBad := uAnd rNotT.1 rNotT.2 ez.2
      let rExcl := uNot rBad.1 rBad.2
      let sr := uBuildSignedRow t.1.1.1 t.1.2.1 rExcl.1 pt.2.1 pt.2.2.1 tIdx
      (sr.1, t.2.1.2.1 + 1, (tIdx, rExcl.2, [sr.2]) :: t.2.1.2.2)) := by
    have hTIdx : PolyTM eIn encNat (fun t => t.1.1.2 * t.1.1.1 + t.1.1.2 + t.2.1.2.1) :=
      PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.toNat_of hN) (PolyTM.toNat_of hM) PolyTM.natMul)
        (PolyTM.toNat_of hN) PolyTM.natAdd) hGe PolyTM.natAdd
    have hNotT := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hEZ) hTIdx) uNot_polyTM
    have hBad := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hNotT) (PolyTM.pair (PolyTM.snd_of hNotT) (PolyTM.snd_of hEZ))) uAnd_polyTM
    have hExcl := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hBad) (PolyTM.snd_of hBad)) uNot_polyTM
    have hSR := PolyTM.comp' (PolyTM.pair (PolyTM.pair hM hW)
      (PolyTM.pair (PolyTM.fst_of hExcl)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hPT))
          (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hPT))) hTIdx)))) uBuildSignedRow_polyTM
    have hRows1 : PolyTM eIn eRows (fun t =>
        let tIdx := t.1.1.2 * t.1.1.1 + t.1.1.2 + t.2.1.2.1
        let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
        let ez := uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2
        let rNotT := uNot ez.1 tIdx
        let rBad := uAnd rNotT.1 rNotT.2 ez.2
        let rExcl := uNot rBad.1 rBad.2
        let sr := uBuildSignedRow t.1.1.1 t.1.2.1 rExcl.1 pt.2.1 pt.2.2.1 tIdx
        [sr.2]) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.snd_of hSR) (PolyTM.const eIn eRows [])) (PolyTM.listCons eRow)
    have hIt : PolyTM eIn encUFItem (fun t =>
        let tIdx := t.1.1.2 * t.1.1.1 + t.1.1.2 + t.2.1.2.1
        let pt := uBuildPolyTerms t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.2.2
        let ez := uBuildExactZero t.1.2.1 pt.1 pt.2.1 pt.2.2.2
        let rNotT := uNot ez.1 tIdx
        let rBad := uAnd rNotT.1 rNotT.2 ez.2
        let rExcl := uNot rBad.1 rBad.2
        let sr := uBuildSignedRow t.1.1.1 t.1.2.1 rExcl.1 pt.2.1 pt.2.2.1 tIdx
        (tIdx, rExcl.2, [sr.2])) :=
      PolyTM.pair hTIdx (PolyTM.pair (PolyTM.snd_of hExcl) hRows1)
    exact PolyTM.pair (PolyTM.fst_of hSR)
      (PolyTM.pair (PolyTM.comp' hGe PolyTM.natSucc) (PolyTM.comp' (PolyTM.pair hIt hStk) (PolyTM.listCons encUFItem)))
  -- Branch 2: const false
  have hB2 : PolyTM eIn eSt (fun t =>
      let rb := uConst t.2.1.1 false
      let rt := uConst rb.1 true
      (rt.1, t.2.1.2.1, (rb.2, rt.2, []) :: t.2.1.2.2)) := by
    have hRB := PolyTM.comp' (PolyTM.pair hC (PolyTM.const eIn encBool false)) uConst_polyTM
    have hRT := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hRB) (PolyTM.const eIn encBool true)) uConst_polyTM
    have hIt := PolyTM.pair (PolyTM.snd_of hRB) (PolyTM.pair (PolyTM.snd_of hRT) (PolyTM.const eIn eRows []))
    exact PolyTM.pair (PolyTM.fst_of hRT) (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hStk) (PolyTM.listCons encUFItem)))
  -- Branch 3: const true
  have hB3 : PolyTM eIn eSt (fun t =>
      let rb := uConst t.2.1.1 true
      let rt := uConst rb.1 true
      (rt.1, t.2.1.2.1, (rb.2, rt.2, []) :: t.2.1.2.2)) := by
    have hRB := PolyTM.comp' (PolyTM.pair hC (PolyTM.const eIn encBool true)) uConst_polyTM
    have hRT := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hRB) (PolyTM.const eIn encBool true)) uConst_polyTM
    have hIt := PolyTM.pair (PolyTM.snd_of hRB) (PolyTM.pair (PolyTM.snd_of hRT) (PolyTM.const eIn eRows []))
    exact PolyTM.pair (PolyTM.fst_of hRT) (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hStk) (PolyTM.listCons encUFItem)))
  -- Stack accessors for unary/binary ops
  have hEmpty : PolyTM eIn encBool (fun t => t.2.1.2.2.isEmpty) :=
    PolyTM.comp' hStk (PolyTM.listIsEmpty encUFItem)
  have hTop1 : PolyTM eIn encUFItem (fun t => t.2.1.2.2.headD (0, 0, [])) :=
    PolyTM.comp' hStk (PolyTM.listHeadD splitEncUFItem (0, 0, []))
  have hTail1 : PolyTM eIn eStk (fun t => t.2.1.2.2.tail) :=
    PolyTM.comp' hStk (PolyTM.listTail splitEncUFItem)
  have hTail1Empty : PolyTM eIn encBool (fun t => t.2.1.2.2.tail.isEmpty) :=
    PolyTM.comp' hTail1 (PolyTM.listIsEmpty encUFItem)
  have hTop2 : PolyTM eIn encUFItem (fun t => t.2.1.2.2.tail.headD (0, 0, [])) :=
    PolyTM.comp' hTail1 (PolyTM.listHeadD splitEncUFItem (0, 0, []))
  have hTail2 : PolyTM eIn eStk (fun t => t.2.1.2.2.tail.tail) :=
    PolyTM.comp' hTail1 (PolyTM.listTail splitEncUFItem)
  -- Branch 4: not
  have hB4 : PolyTM eIn eSt (fun t =>
      match t.2.1.2.2 with
      | [] => t.2.1
      | a :: rest => let rn := uNot t.2.1.1 a.1; (rn.1, t.2.1.2.1, (rn.2, a.2.1, a.2.2) :: rest)) := by
    have hRN := PolyTM.comp' (PolyTM.pair hC (PolyTM.fst_of hTop1)) uNot_polyTM
    have hIt := PolyTM.pair (PolyTM.snd_of hRN) (PolyTM.snd_of hTop1)
    have hNonEmpty := PolyTM.pair (PolyTM.fst_of hRN) (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hTail1) (PolyTM.listCons encUFItem)))
    refine PolyTM.of_eq (fun t => by cases t.2.1.2.2 <;> rfl) (PolyTM.ite hEmpty (PolyTM.fst_of PolyTM.snd) hNonEmpty)
  -- Branch 5: and
  have hB5 : PolyTM eIn eSt (fun t =>
      match t.2.1.2.2 with
      | b :: a :: rest =>
        let rv := uAnd t.2.1.1 a.1 b.1
        let re := uAnd rv.1 a.2.1 b.2.1
        (re.1, t.2.1.2.1, (rv.2, re.2, a.2.2 ++ b.2.2) :: rest)
      | _ => t.2.1) := by
    have hRV := PolyTM.comp' (PolyTM.pair hC (PolyTM.pair (PolyTM.fst_of hTop2) (PolyTM.fst_of hTop1))) uAnd_polyTM
    have hRE := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hRV)
      (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hTop2)) (PolyTM.fst_of (PolyTM.snd_of hTop1)))) uAnd_polyTM
    have hApp := PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hTop2)) (PolyTM.snd_of (PolyTM.snd_of hTop1)))
      (PolyTM.listAppend eRow)
    have hIt := PolyTM.pair (PolyTM.snd_of hRV) (PolyTM.pair (PolyTM.snd_of hRE) hApp)
    have hTwo := PolyTM.pair (PolyTM.fst_of hRE) (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hTail2) (PolyTM.listCons encUFItem)))
    have hBadStk := PolyTM.ite hEmpty (PolyTM.const eIn encBool true) hTail1Empty
    refine PolyTM.of_eq (fun t => by rcases t.2.1.2.2 with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> rfl)
      (PolyTM.ite hBadStk (PolyTM.fst_of PolyTM.snd) hTwo)
  -- Branch 6: or
  have hB6 : PolyTM eIn eSt (fun t =>
      match t.2.1.2.2 with
      | b :: a :: rest =>
        let rv := uOr t.2.1.1 a.1 b.1
        let re := uAnd rv.1 a.2.1 b.2.1
        (re.1, t.2.1.2.1, (rv.2, re.2, a.2.2 ++ b.2.2) :: rest)
      | _ => t.2.1) := by
    have hRV := PolyTM.comp' (PolyTM.pair hC (PolyTM.pair (PolyTM.fst_of hTop2) (PolyTM.fst_of hTop1))) uOr_polyTM
    have hRE := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hRV)
      (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hTop2)) (PolyTM.fst_of (PolyTM.snd_of hTop1)))) uAnd_polyTM
    have hApp := PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hTop2)) (PolyTM.snd_of (PolyTM.snd_of hTop1)))
      (PolyTM.listAppend eRow)
    have hIt := PolyTM.pair (PolyTM.snd_of hRV) (PolyTM.pair (PolyTM.snd_of hRE) hApp)
    have hTwo := PolyTM.pair (PolyTM.fst_of hRE) (PolyTM.pair hGe (PolyTM.comp' (PolyTM.pair hIt hTail2) (PolyTM.listCons encUFItem)))
    have hBadStk := PolyTM.ite hEmpty (PolyTM.const eIn encBool true) hTail1Empty
    refine PolyTM.of_eq (fun t => by rcases t.2.1.2.2 with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> rfl)
      (PolyTM.ite hBadStk (PolyTM.fst_of PolyTM.snd) hTwo)
  have hEq : ∀ k : ℕ, PolyTM eIn encBool (fun t => t.2.2.1 == k) := fun k =>
    PolyTM.comp₂ hTokTag (PolyTM.const eIn encNat k) PolyTM.natBeq
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite (hEq 0) hB0
      (PolyTM.ite (hEq 1) hB1
        (PolyTM.ite (hEq 2) hB2
          (PolyTM.ite (hEq 3) hB3
            (PolyTM.ite (hEq 4) hB4
              (PolyTM.ite (hEq 5) hB5 hB6))))))

set_option maxHeartbeats 400000 in
lemma uBuildFormula_polyTM :
    PolyTM
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat)))
        (encProd encUCirc (encList encUQFToken)))
      (encProd encUCirc encUFItem)
      (fun p => uBuildFormula p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let eEnv := encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat))
  let eIn := encProd eEnv (encProd encUCirc (encList encUQFToken))
  let eSt := encProd encUCirc (encProd encNat (encList encUFItem))
  let B : Polynomial ℕ := Polynomial.C 300000 * Polynomial.X ^ 7 + Polynomial.C 300000 * Polynomial.X ^ 6 +
    Polynomial.C 300000 * Polynomial.X ^ 5 + Polynomial.C 300000 * Polynomial.X ^ 4 +
    Polynomial.C 300000 * Polynomial.X ^ 3 + Polynomial.C 300000 * Polynomial.X ^ 2 +
    Polynomial.C 300000 * Polynomial.X + Polynomial.C 50000
  have hInit : PolyTM eIn eSt (fun p => (p.2.1, 0, [])) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.const eIn encNat 0) (PolyTM.const eIn (encList encUFItem) []))
  have hFold := PolyTM.listFoldl_on (ea := eEnv) (es := eSt) (encA := encUQFToken) (eg := eIn)
    splitEncUQFToken PolyTM.fst hInit (PolyTM.snd_of PolyTM.snd) uBuildFormulaStep_polyTM B (fun p k _ => by
      set N := (eIn p).length
      have hmN : p.1.1.1 ≤ N := by
        have h1 : p.1.1.1 ≤ (encUnary p.1.1.1).length := by simp [encUnary]
        have h2 : (encUnary p.1.1.1).length ≤ N :=
          le_trans (left_le_encProd_length encUnary encUnary p.1.1)
            (le_trans (left_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p))
        omega
      have hnN : p.1.1.2 ≤ N := by
        have h1 : p.1.1.2 ≤ (encUnary p.1.1.2).length := by simp [encUnary]
        have h2 : (encUnary p.1.1.2).length ≤ N :=
          le_trans (right_le_encProd_length encUnary encUnary p.1.1)
            (le_trans (left_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p))
        omega
      have hWN : p.1.2.1 ≤ N := by
        have h1 : p.1.2.1 ≤ (encUnary p.1.2.1).length := by simp [encUnary]
        have h2 : (encUnary p.1.2.1).length ≤ N :=
          le_trans (left_le_encProd_length encUnary (encList encNat) p.1.2)
            (le_trans (right_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p))
        omega
      have hdsN : p.1.2.2.length ≤ N := by
        have h1 : p.1.2.2.length + 1 ≤ (encList encNat p.1.2.2).length := encList_length_ge encNat _
        have h2 : (encList encNat p.1.2.2).length ≤ N :=
          le_trans (right_le_encProd_length encUnary (encList encNat) p.1.2)
            (le_trans (right_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p))
        omega
      have hcN : (encUCirc p.2.1).length ≤ N :=
        le_trans (left_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p)
      have htoks_le : (encList encUQFToken p.2.2).length ≤ N :=
        le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length _ _ p)
      have htlN : (p.2.2.take k).length ≤ N := by
        have h1 : p.2.2.length + 1 ≤ (encList encUQFToken p.2.2).length := encList_length_ge encUQFToken _
        have h2 : (p.2.2.take k).length ≤ p.2.2.length := by simp [List.length_take]
        omega
      have htoksM : ∀ tok ∈ p.2.2.take k, tok.2.length ≤ N := fun tok ht => by
        have ht' := List.mem_of_mem_take ht
        have h1 : tok.2.length + 1 ≤ (encUPoly tok.2).length := encList_length_ge encUMon tok.2
        have h2 : (encUPoly tok.2).length ≤ (encUQFToken tok).length := by simp [encUQFToken, encCat]
        have h3 : (encUQFToken tok).length ≤ (encList encUQFToken p.2.2).length := encList_mem_length_le encUQFToken ht'
        omega
      have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
      set Wmax := uNumWires p.2.1 + (N * uFormGStep N + N * N + 2 * N + 2)
      set Gs := 176 * N ^ 5 + 562 * N ^ 4 + 406 * N ^ 3 + 29 * N ^ 2 + 4 * N + 12
      have hGs_eq : uFormGStep N = Gs := by unfold uFormGStep; dsimp only [Gs]; ring
      set G := (p.2.2.take k).length * uFormGStep N
      have hG_le : G ≤ N * Gs := by rw [← hGs_eq]; exact Nat.mul_le_mul htlN le_rfl
      have hG_poly : N * Gs = 176 * N ^ 6 + 562 * N ^ 5 + 406 * N ^ 4 + 29 * N ^ 3 + 4 * N ^ 2 + 12 * N := by
        dsimp only [Gs]; ring
      have hWmax_bl : natBitLen Wmax ≤ 15 * N + 45 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.1) (N * uFormGStep N + N * N + 2 * N + 2)
        have h2 : N * uFormGStep N + N * N + 2 * N + 2 ≤ 200 * (N + 1) ^ 6 := by
          have hr : 200 * (N + 1) ^ 6 = 200 * N ^ 6 + 1200 * N ^ 5 + 3000 * N ^ 4 + 4000 * N ^ 3 + 3000 * N ^ 2 + 1200 * N + 200 := by ring
          have hNN : N * N = N ^ 2 := by ring
          rw [hGs_eq, hG_poly, hNN]; omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' 200 ((N + 1) ^ 6)
        have h5 := natBitLen_pow_le (N + 1) 6
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h200 : natBitLen 200 = 8 := by unfold natBitLen; norm_num
        dsimp only [Wmax]; omega
      have hNM : p.1.1.2 * p.1.1.1 ≤ N * N := Nat.mul_le_mul hnN hmN
      obtain ⟨_, _, hge_r, hl_r, hsum_r, hw_r, hrl_r, htl_r, htw_r, he_r⟩ :=
        uBuildFormula_foldl_enc_le p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (p.2.2.take k) p.2.1 0 [] N Wmax
          hmN hnN hWN hdsN htoksM (by dsimp only [Wmax]; have := Nat.mul_le_mul htlN (le_refl (uFormGStep N)); omega)
          (by dsimp only [Wmax]; omega) (by simp) (by simp) (by simp) (by simp)
      set r := (p.2.2.take k).foldl (uBuildFormulaStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) (p.2.1, 0, [])
      change r.2.1 ≤ 0 + (p.2.2.take k).length at hge_r
      have hblG : natBitLen (uNumWires p.2.1 + G) ≤ 15 * N + 45 :=
        le_trans (natBitLen_mono' (by dsimp only [Wmax, G]; have := Nat.mul_le_mul htlN (le_refl (uFormGStep N)); omega)) hWmax_bl
      have he_r' : (encUCirc r.1).length ≤ N + (N * Gs) * (4 * (15 * N + 45) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2.1 + G) + 14 ≤ 4 * (15 * N + 45) + 14 by omega)
        have he1 : (encUCirc r.1).length ≤ (encUCirc p.2.1).length + G * (4 * natBitLen (uNumWires p.2.1 + G) + 14) := he_r
        linarith only [he1, hmul, hcN]
      have hge_enc : (encNat r.2.1).length ≤ 2 * (15 * N + 45) + 1 := by
        have h1 := encNat_length_le r.2.1
        have h2 := natBitLen_mono' (show r.2.1 ≤ Wmax by dsimp only [Wmax]; omega)
        omega
      have hRowEnc : ∀ it ∈ r.2.2, ∀ row ∈ it.2.2,
          (encList encURowTerm row).length ≤ (N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 1 := by
        intro it hit row hrow
        have h1 := encList_length_le_of_forall encURowTerm row (2 * (N * (2 * (15 * N + 45) + 2) + 1)) (fun t ht => by
          have htL := htl_r it hit row hrow t ht
          have htW := htw_r it hit row hrow t ht
          have h1a := encList_length_le_of_forall encNat t.1 (2 * (15 * N + 45) + 1) (fun w hw => by
            have := encNat_length_le w; have := natBitLen_mono' (htW.1 w hw); omega)
          have h1b := encList_length_le_of_forall encNat t.2 (2 * (15 * N + 45) + 1) (fun w hw => by
            have := encNat_length_le w; have := natBitLen_mono' (htW.2 w hw); omega)
          have hm1 := Nat.mul_le_mul htL.1 (le_refl (2 * (15 * N + 45) + 2))
          have hm2 := Nat.mul_le_mul htL.2 (le_refl (2 * (15 * N + 45) + 2))
          dsimp only [encURowTerm, encCat]; simp only [List.length_append]; linarith only [h1a, h1b, hm1, hm2])
        have h2 := Nat.mul_le_mul (hrl_r it hit row hrow) (le_refl (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1))
        linarith only [h1, h2]
      have hStkEnc : (encList encUFItem r.2.2).length ≤
          N * (8 * (15 * N + 45) + 40 + N * ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 2)) + 1 := by
        have h1 := encList_length_le_of_forall encUFItem r.2.2
          (8 * (15 * N + 45) + 39 + N * ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 2)) (fun it hit => by
            have hitW := hw_r it hit
            have hw1 : (encNat it.1).length ≤ 2 * (15 * N + 45) + 1 := by
              have := encNat_length_le it.1; have := natBitLen_mono' hitW.1; omega
            have hw2 : (encNat it.2.1).length ≤ 2 * (15 * N + 45) + 1 := by
              have := encNat_length_le it.2.1; have := natBitLen_mono' hitW.2; omega
            have hrowsLen : it.2.2.length ≤ N := by
              have hmem : it.2.2.length ≤ (r.2.2.map (fun it => it.2.2.length)).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem hit)
              simp only [List.map_nil, List.sum_nil, zero_add] at hsum_r
              omega
            have hrowsE := encList_length_le_of_forall (encList encURowTerm) it.2.2
              ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 1) (hRowEnc it hit)
            have hmul := Nat.mul_le_mul hrowsLen (le_refl ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 2))
            have hp1 := encProd_length encNat (encProd encNat (encList (encList encURowTerm))) it
            have hp2 := encProd_length encNat (encList (encList encURowTerm)) it.2
            dsimp only [encUFItem]; rw [hp1, hp2]; linarith only [hw1, hw2, hrowsE, hmul])
        have hlen_le : r.2.2.length ≤ N := by simp only [List.length_nil, zero_add] at hl_r; omega
        have hmul := Nat.mul_le_mul hlen_le
          (le_refl (8 * (15 * N + 45) + 40 + N * ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 2)))
        linarith only [h1, hmul]
      have hp1 := encProd_length encUCirc (encProd encNat (encList encUFItem)) r
      have hp2 := encProd_length encNat (encList encUFItem) r.2
      have hB : B.eval N = 300000 * N ^ 7 + 300000 * N ^ 6 + 300000 * N ^ 5 + 300000 * N ^ 4 +
        300000 * N ^ 3 + 300000 * N ^ 2 + 300000 * N + 50000 := by simp [B]
      change (eSt r).length ≤ B.eval N
      dsimp only [eSt]; rw [hp1, hp2, hB]
      have hr1 : (N * Gs) * (4 * (15 * N + 45) + 14) =
        10560 * N ^ 7 + 67864 * N ^ 6 + 133388 * N ^ 5 + 80504 * N ^ 4 + 5866 * N ^ 3 + 1496 * N ^ 2 + 2328 * N := by
        rw [hG_poly]; ring
      have hr2 : N * (8 * (15 * N + 45) + 40 + N * ((N + 1) * (2 * (N * (2 * (15 * N + 45) + 2) + 1) + 1) + 2)) =
        60 * N ^ 5 + 244 * N ^ 4 + 187 * N ^ 3 + 125 * N ^ 2 + 400 * N := by ring
      rw [hr1] at he_r'; rw [hr2] at hStkEnc
      have hN7 : 0 ≤ N ^ 7 := Nat.zero_le _
      have hN6 : 0 ≤ N ^ 6 := Nat.zero_le _
      have hN5 : 0 ≤ N ^ 5 := Nat.zero_le _
      have hN4 : 0 ≤ N ^ 4 := Nat.zero_le _
      have hN3 : 0 ≤ N ^ 3 := Nat.zero_le _
      have hN2 : 0 ≤ N ^ 2 := Nat.zero_le _
      have hN1 : 0 ≤ N := Nat.zero_le _
      linarith only [he_r', hge_enc, hStkEnc, hN7, hN6, hN5, hN4, hN3, hN2, hN1])
  have hOut : PolyTM eSt (encProd encUCirc encUFItem) (fun r => (r.1, r.2.2.headD (0, 0, []))) :=
    PolyTM.pair PolyTM.fst (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.listHeadD splitEncUFItem (0, 0, [])))
  exact PolyTM.of_eq (fun _ => rfl) (hFold.comp' hOut)

private lemma qf_brecOn_not_eq {n : ℕ} {motive : QFFormula n → Sort*}
    (f : (φ : QFFormula n) → motive φ)
    (F : (φ : QFFormula n) → QFFormula.below (motive := motive) φ → motive φ)
    (hf : ∀ φ, f φ = QFFormula.brecOn φ F) (ψ : QFFormula n) :
    ∃ b : QFFormula.below (motive := motive) ψ,
      f (.not ψ) = F (.not ψ) ⟨f ψ, b⟩ := by
  rw [hf (.not ψ), hf ψ]; exact ⟨_, rfl⟩

private lemma qf_brecOn_and_eq {n : ℕ} {motive : QFFormula n → Sort*}
    (f : (φ : QFFormula n) → motive φ)
    (F : (φ : QFFormula n) → QFFormula.below (motive := motive) φ → motive φ)
    (hf : ∀ φ, f φ = QFFormula.brecOn φ F) (ψ₁ ψ₂ : QFFormula n) :
    ∃ (b₁ : QFFormula.below (motive := motive) ψ₁) (b₂ : QFFormula.below (motive := motive) ψ₂),
      f (.and ψ₁ ψ₂) = F (.and ψ₁ ψ₂) ⟨⟨f ψ₁, b₁⟩, ⟨f ψ₂, b₂⟩⟩ := by
  rw [hf (.and ψ₁ ψ₂), hf ψ₁, hf ψ₂]; exact ⟨_, _, rfl⟩

private lemma qf_brecOn_or_eq {n : ℕ} {motive : QFFormula n → Sort*}
    (f : (φ : QFFormula n) → motive φ)
    (F : (φ : QFFormula n) → QFFormula.below (motive := motive) φ → motive φ)
    (hf : ∀ φ, f φ = QFFormula.brecOn φ F) (ψ₁ ψ₂ : QFFormula n) :
    ∃ (b₁ : QFFormula.below (motive := motive) ψ₁) (b₂ : QFFormula.below (motive := motive) ψ₂),
      f (.or ψ₁ ψ₂) = F (.or ψ₁ ψ₂) ⟨⟨f ψ₁, b₁⟩, ⟨f ψ₂, b₂⟩⟩ := by
  rw [hf (.or ψ₁ ψ₂), hf ψ₁, hf ψ₂]; exact ⟨_, _, rfl⟩

private lemma uCircOfCB_pushGate_cb {n : ℕ} (cb : CircuitBuilder n) (g : RawGate) (hwf) :
    uCircOfCB (cb.pushGate g hwf).1 = (uPushGate (uCircOfCB cb) g).1 :=
  (congrArg Prod.fst (uCircOfCB_pushGate cb g hwf)).symm

private lemma uCircOfCB_pushGate_wire {n : ℕ} (cb : CircuitBuilder n) (g : RawGate) (hwf) :
    (cb.pushGate g hwf).2 = (uPushGate (uCircOfCB cb) g).2 :=
  (congrArg Prod.snd (uCircOfCB_pushGate cb g hwf)).symm

set_option maxHeartbeats 400000 in
lemma uCircOfCB_buildFormula (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (φ : QFFormula X.n)
    (geOff : ℕ) (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length)
    (hpol : ∀ f ∈ collectAllPolys φ, f ∈ collectAllPolys X.formula)
    (stk : List UFItem) :
    (uQFToRPN (uQFFormulaOf φ)).foldl
      (uBuildFormulaStep X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq))
      (uCircOfCB cb, geOff, stk) =
      let r := buildFormula X hm cb φ geOff hge hpol
      (uCircOfCB r.cb', geOff + (collectGeAtoms φ).length,
        (r.valW, r.exclW, r.rows.map uRowOfRaw) :: stk) := by
  induction φ generalizing cb geOff stk with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_nil, add_zero]
      unfold uBuildFormulaStep
      simp only [beq_self_eq_true, ↓reduceIte]
      conv_lhs => rw [uCircOfCB_buildPolyTerms X hm (uniformBitWidth X) cb f]
      have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
      conv_lhs => rw [uCircOfCB_buildExactZero X hm cb f hf (buildPolyTerms X hm (uniformBitWidth X) cb f)]
      conv_rhs => delta buildFormula buildFormula._f; dsimp only []
      rcases buildExactZero X hm cb f hf (buildPolyTerms X hm (uniformBitWidth X) cb f) with ⟨⟨cb1, wZ⟩, _, _, _⟩
      dsimp only []
      simp only [uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire, List.map_nil]
    | geZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_singleton]
      unfold uBuildFormulaStep
      simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
      have hstep : buildFormula X hm cb (.atom (.geZero f)) geOff hge hpol =
          buildFormula._f X hm (.atom (.geZero f)) PUnit.unit cb geOff hge hpol := rfl
      conv at hstep => rhs; delta buildFormula._f; whnf
      split at hstep; rename_i _ cb1 wZ ext1 ltZ corZ h1
      conv at hstep => rhs; whnf
      split at hstep; rename_i _ cb6 row6 ext6 non6 lt6 cor6 h6
      rw [hstep]
      dsimp only []
      conv_lhs => rw [uCircOfCB_buildPolyTerms X hm (uniformBitWidth X) cb f]
      conv_lhs => rw [uCircOfCB_buildExactZero X hm cb f hf (buildPolyTerms X hm (uniformBitWidth X) cb f)]
      conv_lhs => rw [h1]
      dsimp only []
      have hsr := congrArg (fun p => (uCircOfCB p.1.1, uRowOfRaw p.1.2)) h6
      dsimp only at hsr
      rw [← uCircOfCB_buildSignedRow] at hsr
      have hsr1 := congrArg Prod.fst hsr
      have hsr2 := congrArg Prod.snd hsr
      dsimp only at hsr1 hsr2
      simp only [uCircOfCB_pushGate_cb, uCircOfCB_pushGate_wire] at hsr1 hsr2 ⊢
      have hNot1 : uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff) =
          uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff)) := by
        unfold uNot; rw [if_pos (by unfold uNumWires uCircOfCB witnessLen; simp [collectGeAtoms] at hge; omega)]
      have hAnd1 : uAnd (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).1
          (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).2 wZ =
          uPushGate (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).1
            (.and (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).2 wZ) := by
        rw [hNot1]; unfold uAnd
        rw [if_pos ⟨by unfold uPushGate uNumWires; dsimp only; omega,
          by unfold uPushGate uNumWires uCircOfCB; dsimp [CircuitBuilder.numWires] at ltZ ⊢; omega⟩]
      have hNot2 : uNot (uAnd (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).1
          (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).2 wZ).1
          (uAnd (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).1
          (uNot (uCircOfCB cb1) (X.n * X.m + X.n + geOff)).2 wZ).2 =
          uPushGate (uPushGate (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).1
            (.and (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).2 wZ)).1
            (.not (uPushGate (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).1
            (.and (uPushGate (uCircOfCB cb1) (.not (X.n * X.m + X.n + geOff))).2 wZ)).2) := by
        rw [hAnd1]; unfold uNot
        rw [if_pos (by unfold uPushGate uNumWires; dsimp only; omega)]
      rw [hNot2, hsr1, hsr2]
      rfl
  | const b =>
    cases b
    · simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_nil, add_zero]
      unfold uBuildFormulaStep
      conv_rhs => delta buildFormula buildFormula._f; dsimp only []
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      simp only [uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire, List.map_nil]
    · simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_nil, add_zero]
      unfold uBuildFormulaStep
      conv_rhs => delta buildFormula buildFormula._f; dsimp only []
      simp only [↓reduceIte, beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      simp only [uCircOfCB_mkConst_cb, uCircOfCB_mkConst_wire, List.map_nil]
  | not ψ ih =>
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, List.foldl_cons, List.foldl_nil, collectGeAtoms]
    rw [ih cb geOff hge hpol stk]
    unfold uBuildFormulaStep
    simp only [beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨b, hb⟩ := qf_brecOn_not_eq (fun φ cb' g hg hp => buildFormula X hm cb' φ g hg hp)
      (buildFormula._f X hm) (fun _ => by delta buildFormula; rfl) ψ
    have hstep := congrFun (congrFun (congrFun (congrFun hb cb) geOff) hge) hpol
    conv at hstep => rhs; delta buildFormula._f; dsimp (config := { zeta := true, beta := true, iota := true, proj := false }) only []
    rw [hstep]
    dsimp only []
    rw [uCircOfCB_mkNot_cb, uCircOfCB_mkNot_wire]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_append]
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hp1 : ∀ f ∈ collectAllPolys ψ₁, f ∈ collectAllPolys X.formula := fun f hf => hpol f (by simp [collectAllPolys, hf])
    have hp2 : ∀ f ∈ collectAllPolys ψ₂, f ∈ collectAllPolys X.formula := fun f hf => hpol f (by simp [collectAllPolys, hf])
    rw [ih₁ cb geOff hge1 hp1 stk, ih₂ _ (geOff + (collectGeAtoms ψ₁).length) hge2 hp2 _]
    unfold uBuildFormulaStep
    simp only [beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨b₁, b₂, hb⟩ := qf_brecOn_and_eq (fun φ cb' g hg hp => buildFormula X hm cb' φ g hg hp)
      (buildFormula._f X hm) (fun _ => by delta buildFormula; rfl) ψ₁ ψ₂
    have hstep := congrFun (congrFun (congrFun (congrFun hb cb) geOff) hge) hpol
    conv at hstep => rhs; delta buildFormula._f; dsimp (config := { zeta := true, beta := true, iota := true, proj := false }) only []
    rw [hstep]
    dsimp only []
    rw [uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire,
      uCircOfCB_mkAnd_cb, List.map_append]
    exact Prod.ext rfl (Prod.ext (add_assoc ..) rfl)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, List.foldl_cons, List.foldl_nil, collectGeAtoms, List.length_append]
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hp1 : ∀ f ∈ collectAllPolys ψ₁, f ∈ collectAllPolys X.formula := fun f hf => hpol f (by simp [collectAllPolys, hf])
    have hp2 : ∀ f ∈ collectAllPolys ψ₂, f ∈ collectAllPolys X.formula := fun f hf => hpol f (by simp [collectAllPolys, hf])
    rw [ih₁ cb geOff hge1 hp1 stk, ih₂ _ (geOff + (collectGeAtoms ψ₁).length) hge2 hp2 _]
    unfold uBuildFormulaStep
    simp only [beq_iff_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨b₁, b₂, hb⟩ := qf_brecOn_or_eq (fun φ cb' g hg hp => buildFormula X hm cb' φ g hg hp)
      (buildFormula._f X hm) (fun _ => by delta buildFormula; rfl) ψ₁ ψ₂
    have hstep := congrFun (congrFun (congrFun (congrFun hb cb) geOff) hge) hpol
    conv at hstep => rhs; delta buildFormula._f; dsimp (config := { zeta := true, beta := true, iota := true, proj := false }) only []
    rw [hstep]
    dsimp only []
    rw [uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkOr_cb, uCircOfCB_mkOr_wire,
      List.map_append]
    exact Prod.ext rfl (Prod.ext (add_assoc ..) rfl)

/-! ### 2C.7b. Complete `toWeakRowSystem` Compiler (`toWeakRowSystem_polyTM_of_bound`, Deliverable 1) -/

private lemma intBitLen_le_encInt_len (z : ℤ) : intBitLen z ≤ (encInt z).length := by
  unfold intBitLen encInt
  simp only [List.length_cons]
  have h1 := natBitLen_le_encNat_length z.natAbs
  unfold natBitLen at h1 ⊢
  omega

private lemma sparseMonomialSize_le_enc {n : ℕ} (mon : SparseMonomial n) :
    sparseMonomialSize mon ≤ (encSparseMonomial mon).length := by
  unfold sparseMonomialSize encSparseMonomial encFinFun
  rw [List.length_append]
  have hc := intBitLen_le_encInt_len mon.coeff
  have hexp : ∀ (l : List ℕ), l.sum + l.length + 1 ≤ (encList encUnary l).length := by
    intro l
    induction l with
    | nil => simp [encList]
    | cons a t ih =>
      simp only [encList, encUnary, List.length_cons, List.length_append, List.length_replicate,
        List.sum_cons]
      omega
  have hsum : (∑ i : Fin n, mon.exps i) = (List.ofFn mon.exps).sum := by
    rw [List.sum_ofFn]
  have hlen : (List.ofFn mon.exps).length = n := List.length_ofFn
  have h1 := hexp (List.ofFn mon.exps)
  omega

private lemma sparsePolySize_le_enc {n : ℕ} (f : SparsePoly n) :
    sparsePolySize f ≤ (encSparsePoly f).length := by
  unfold sparsePolySize encSparsePoly
  induction f with
  | nil => simp [encList]
  | cons mon t ih =>
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := sparseMonomialSize_le_enc mon
    omega

private lemma qfFormulaSize_le_enc {n : ℕ} (φ : QFFormula n) :
    qfFormulaSize φ ≤ (encQFFormula φ).length := by
  induction φ with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [qfFormulaSize, encQFFormula, encQFAtom, List.length_cons]
      have := sparsePolySize_le_enc f; omega
    | geZero f =>
      simp only [qfFormulaSize, encQFFormula, encQFAtom, List.length_cons]
      have := sparsePolySize_le_enc f; omega
  | const b => simp [qfFormulaSize, encQFFormula]
  | not ψ ih => simp only [qfFormulaSize, encQFFormula, List.length_cons]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp only [qfFormulaSize, encQFFormula, List.length_cons, List.length_append]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp only [qfFormulaSize, encQFFormula, List.length_cons, List.length_append]; omega

private lemma plletr_m_le (P : Polynomial ℕ) (x : BoundedPLLETR P) :
    x.1.m ≤ (encBoundedPLLETR P x).length := by
  have h1 := encList_length_ge encIntVec2 (List.ofFn x.1.pairs)
  simp only [List.length_ofFn] at h1
  unfold encBoundedPLLETR encodePLLETR encFinFun
  simp only [List.length_append]
  omega

private lemma plletr_bitSize_le (P : Polynomial ℕ) (x : BoundedPLLETR P) :
    Sized.bitSize x.1 ≤ 2 * (encBoundedPLLETR P x).length + P.eval (encBoundedPLLETR P x).length + 2 := by
  have hm := plletr_m_le P x
  have hn : x.1.n ≤ P.eval (encBoundedPLLETR P x).length := x.2
  have hvecs : (∑ e : Fin x.1.m, intVec2BitLen (x.1.pairs e)) ≤ (encFinFun encIntVec2 x.1.pairs).length := by
    unfold encFinFun
    have hlist : ∀ (l : List IntVec2), (l.map intVec2BitLen).sum ≤ (encList encIntVec2 l).length := by
      intro l
      induction l with
      | nil => simp [encList]
      | cons v t ih =>
        simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
        have hv : intVec2BitLen v ≤ (encIntVec2 v).length := by
          unfold intVec2BitLen encIntVec2
          rw [List.length_append]
          have ha := intBitLen_le_encInt_len v.a
          have hb := intBitLen_le_encInt_len v.b
          omega
        omega
    have hsum : (∑ e : Fin x.1.m, intVec2BitLen (x.1.pairs e)) = ((List.ofFn x.1.pairs).map intVec2BitLen).sum := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum]; exact hlist (List.ofFn x.1.pairs)
  have hform := qfFormulaSize_le_enc x.1.formula
  have hlen : (encBoundedPLLETR P x).length =
      (encNat x.1.m).length + (encFinFun encIntVec2 x.1.pairs).length +
      (encNat x.1.n).length + (encQFFormula x.1.formula).length := by
    unfold encBoundedPLLETR encodePLLETR; simp only [List.length_append]
  dsimp only [Sized.bitSize]
  omega

private lemma plletr_uniformBitWidth_le (P : Polynomial ℕ) (x : BoundedPLLETR P) :
    uniformBitWidth x.1 ≤
      (Polynomial.C 10 * (Polynomial.C 2 * Polynomial.X + P + Polynomial.C 3) ^ 2).eval (encBoundedPLLETR P x).length := by
  have h1 := uniformBitWidth_le x.1
  have h2 := plletr_bitSize_le P x
  set N := (encBoundedPLLETR P x).length
  have h3 : Sized.bitSize x.1 + 1 ≤ 2 * N + P.eval N + 3 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have heval : (Polynomial.C 10 * (Polynomial.C 2 * Polynomial.X + P + Polynomial.C 3) ^ 2).eval N =
      10 * (2 * N + P.eval N + 3) ^ 2 := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  rw [heval]
  calc uniformBitWidth x.1 ≤ 10 * (Sized.bitSize x.1 + 1) ^ 2 := h1
    _ = 10 * ((Sized.bitSize x.1 + 1) * (Sized.bitSize x.1 + 1)) := by ring
    _ ≤ 10 * ((2 * N + P.eval N + 3) * (2 * N + P.eval N + 3)) := Nat.mul_le_mul_left 10 h4
    _ = 10 * (2 * N + P.eval N + 3) ^ 2 := by ring

/-- Untyped main-case compiler producing `UWeakRowSystem` (matching `toWeakRowSystemMain X hm`
bit-for-bit via `encUWeakRowSystem`). -/
private def uToWeakRowSystemMain (X : PLLETRInstance) : UWeakRowSystem :=
  let m := X.m
  let n := X.n
  let W := uniformBitWidth X
  let ds := (List.ofFn X.pairs).map IntVec2.normSq
  let c0 : UCirc := (witnessLen X, 0, [])
  let r1 := uBuildValidSel m n c0
  let r2 := uBuildFormula m n W ds r1.1 (uQFToRPN (uQFFormulaOf X.formula))
  let r3 := uAnd r2.1 r1.2 r2.2.2.1
  let r4 := uAnd r3.1 r3.2 r2.2.1
  let r5 := uConstNat r4.1 W 0
  let r6 := uConst r5.1 false
  let zeroTerm : URowTerm := (r5.2, List.replicate m r6.2)
  let rows := if r2.2.2.2.length == 0 then [[zeroTerm]] else r2.2.2.2
  (m, List.ofFn X.pairs, (r6.1.1, r6.1.2.1, r6.1.2.2.reverse), r4.2, W, rows.length, rows)

set_option maxHeartbeats 800000 in
private lemma uToWeakRowSystemMain_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encUWeakRowSystem (fun x => uToWeakRowSystemMain x.1) := by
  let eX := encBoundedPLLETR P
  let eEnv := encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat))
  have hmU : PolyTM eX encUnary (fun x => x.1.m) :=
    PolyTM.natToUnary (plletr_m_polyTM P) Polynomial.X (fun x => by simpa using plletr_m_le P x)
  have hnU : PolyTM eX encUnary (fun x => x.1.n) :=
    PolyTM.natToUnary (plletr_n_polyTM P) P (fun x => x.2)
  have hWU : PolyTM eX encUnary (fun x => uniformBitWidth x.1) :=
    PolyTM.natToUnary (plletr_uniformBitWidth_polyTM P)
      (Polynomial.C 10 * (Polynomial.C 2 * Polynomial.X + P + Polynomial.C 3) ^ 2)
      (plletr_uniformBitWidth_le P)
  have hds : PolyTM eX (encList encNat) (fun x => (List.ofFn x.1.pairs).map IntVec2.normSq) :=
    PolyTM.comp' (plletr_pairs_polyTM P) (PolyTM.listMap0 splitEncIntVec2 intVec2_normSq_polyTM)
  have hc0 : PolyTM eX encUCirc (fun x => ((witnessLen x.1, 0, []) : UCirc)) :=
    PolyTM.pair (plletr_witnessLen_polyTM P)
      (PolyTM.pair (PolyTM.const eX encNat 0) (PolyTM.const eX (encList encRawGate) []))
  have hr1 : PolyTM eX (encProd encUCirc encNat)
      (fun x => uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])) :=
    PolyTM.comp' (PolyTM.pair hmU (PolyTM.pair hnU hc0)) uBuildValidSel_polyTM
  have hEnv : PolyTM eX eEnv
      (fun x => ((x.1.m, x.1.n), uniformBitWidth x.1, (List.ofFn x.1.pairs).map IntVec2.normSq)) :=
    PolyTM.pair (PolyTM.pair hmU hnU) (PolyTM.pair hWU hds)
  have hr2 : PolyTM eX (encProd encUCirc encUFItem)
      (fun x => uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq)
        (uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])).1 (uQFToRPN (uQFFormulaOf x.1.formula))) :=
    PolyTM.comp' (PolyTM.pair hEnv (PolyTM.pair (PolyTM.fst_of hr1) (plletr_rpn_polyTM P)))
      uBuildFormula_polyTM
  have hr3 : PolyTM eX (encProd encUCirc encNat)
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        uAnd r2.1 r1.2 r2.2.2.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hr2)))))
      uAnd_polyTM
  have hr4 : PolyTM eX (encProd encUCirc encNat)
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        uAnd r3.1 r3.2 r2.2.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.fst_of (PolyTM.snd_of hr2))))
      uAnd_polyTM
  have hr5 : PolyTM eX (encProd encUCirc (encList encNat))
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        uConstNat r4.1 (uniformBitWidth x.1) 0) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair hWU (PolyTM.const eX encNat 0)))
      uConstNat_polyTM
  have hr6 : PolyTM eX (encProd encUCirc encNat)
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        uConst r5.1 false) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.const eX encBool false)) uConst_polyTM
  have hAlpha0 : PolyTM eX (encList encNat)
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        let r6 := uConst r5.1 false
        List.replicate x.1.m r6.2) :=
    PolyTM.listReplicate_on (plletr_m_polyTM P) (PolyTM.snd_of hr6) Polynomial.X (fun x => by simpa using plletr_m_le P x)
  have hZeroTerm : PolyTM eX encURowTerm
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        let r6 := uConst r5.1 false
        (r5.2, List.replicate x.1.m r6.2)) :=
    PolyTM.concat (PolyTM.snd_of hr5) hAlpha0
  have hZeroRow : PolyTM eX (encList encURowTerm)
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        let r6 := uConst r5.1 false
        [(r5.2, List.replicate x.1.m r6.2)]) :=
    PolyTM.comp₂ hZeroTerm (PolyTM.const eX (encList encURowTerm) []) (PolyTM.listCons encURowTerm)
  have hZeroRows : PolyTM eX (encList (encList encURowTerm))
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        let r6 := uConst r5.1 false
        [[(r5.2, List.replicate x.1.m r6.2)]]) :=
    PolyTM.comp₂ hZeroRow (PolyTM.const eX (encList (encList encURowTerm)) []) (PolyTM.listCons (encList encURowTerm))
  have hRawRows : PolyTM eX (encList (encList encURowTerm))
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        r2.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hr2))
  have hRowsEmpty : PolyTM eX encBool
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        r2.2.2.2.length == 0) :=
    PolyTM.comp₂ (PolyTM.comp' hRawRows (PolyTM.listLen (splitEncList splitEncURowTerm))) (PolyTM.const eX encNat 0) PolyTM.natBeq
  have hFinalRows := PolyTM.ite hRowsEmpty hZeroRows hRawRows
  have hFinalK := PolyTM.comp' hFinalRows (PolyTM.listLen (splitEncList splitEncURowTerm))
  have hCircOut : PolyTM eX (encCat encNat (encCat encNat (encList encRawGate)))
      (fun x =>
        let r1 := uBuildValidSel x.1.m x.1.n (witnessLen x.1, 0, [])
        let r2 := uBuildFormula x.1.m x.1.n (uniformBitWidth x.1) ((List.ofFn x.1.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf x.1.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth x.1) 0
        let r6 := uConst r5.1 false
        (r6.1.1, r6.1.2.1, r6.1.2.2.reverse)) := by
    have h1 := PolyTM.fst_of (PolyTM.fst_of hr6)
    have h2 := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of hr6))
    have h3 := PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of hr6))) (PolyTM.listReverse splitEncRawGate)
    exact PolyTM.concat h1 (PolyTM.concat h2 h3)
  have hAll := PolyTM.concat (plletr_m_polyTM P)
    (PolyTM.concat (plletr_pairs_polyTM P)
      (PolyTM.concat hCircOut
        (PolyTM.concat (PolyTM.snd_of hr4)
          (PolyTM.concat (plletr_uniformBitWidth_polyTM P)
            (PolyTM.concat hFinalK hFinalRows)))))
  exact PolyTM.of_eq (fun _ => rfl) hAll

private lemma uCircOfCB_raw_eq {n : ℕ} (cb : CircuitBuilder n) :
    (cb.toBoolCircuit.numInputs, cb.toBoolCircuit.numGates,
     (List.finRange cb.toBoolCircuit.numGates).map fun k => gateToRaw (cb.toBoolCircuit.gates k)) =
    ((uCircOfCB cb).1, (uCircOfCB cb).2.1, (uCircOfCB cb).2.2.reverse) := by
  have h := uCircOfCB_toBoolCircuit cb
  unfold uCircOfBoolCircuit at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.1) h
  have h3 := congrArg (fun p => p.2.2.reverse) h
  simp only [List.reverse_reverse] at h3
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma uCircOfCB_raw_eq_of_eq {n : ℕ} (cb : CircuitBuilder n) (u : UCirc) (h : uCircOfCB cb = u) :
    (u.1, u.2.1, u.2.2.reverse) =
    (cb.toBoolCircuit.numInputs, cb.toBoolCircuit.numGates,
     (List.finRange cb.toBoolCircuit.numGates).map fun k => gateToRaw (cb.toBoolCircuit.gates k)) := by
  rw [uCircOfCB_raw_eq, h]

private lemma list_map_eq_map_map {α β γ : Type*}
    (l : List α) (f : α → β) (h : β → γ) (g : α → γ)
    (heq : ∀ x, h (f x) = g x) :
    l.map g = (l.map f).map h := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, ih, heq]

set_option maxHeartbeats 800000 in
private lemma uToWeakRowSystemMain_eq (X : PLLETRInstance) (hm : 1 ≤ X.m) :
    uToWeakRowSystemMain X = uWeakRowSystemOf (toWeakRowSystemMain X hm) := by
  unfold uToWeakRowSystemMain
  dsimp only []
  have hc0 : ((witnessLen X, 0, []) : UCirc) = uCircOfCB (CircuitBuilder.empty (witnessLen X)) := rfl
  conv_lhs => rw [hc0, uCircOfCB_buildValidSel X (CircuitBuilder.empty (witnessLen X))]
  have hf := uCircOfCB_buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h) []
  unfold uBuildFormula
  conv_lhs => rw [hf]
  dsimp only [List.headD]
  have hmain : toWeakRowSystemMain X hm = (toWeakRowSystemMainSpec X hm).1 := rfl
  conv at hmain => rhs; delta toWeakRowSystemMainSpec; dsimp (config := { zeta := true, beta := true, iota := true, proj := false }) only []
  rw [hmain]; clear hmain
  by_cases hk : 1 ≤ (buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h)).rows.length
  · have hk1 : (((buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h)).rows.map uRowOfRaw).length == 0) = false := by
      rw [List.length_map]; exact beq_false_of_ne (by omega)
    simp only [hk, hk1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    unfold uWeakRowSystemOf; dsimp only []
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext (by simp) ?_)))))
    · dsimp only []
      apply uCircOfCB_raw_eq_of_eq
      rw [uCircOfCB_mkConst_cb, uCircOfCB_mkConstVec_cb,
        uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb]
    · dsimp only []
      rw [uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire]
    · dsimp only []
      conv_lhs =>
        rw [← List.ofFn_getElem (xs := (buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h)).rows)]
        rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      dsimp only [Function.comp]
      unfold uRowOfRaw
      conv_lhs => rw [← List.attach_map_val]
      dsimp only [BoolCircuit.numWires, CircuitBuilder.toBoolCircuit, CircuitBuilder.numWires]
      exact list_map_eq_map_map _ _ _ _ (fun _ => rfl)
  · have hk1 : (((buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h)).rows.map uRowOfRaw).length == 0) = true := by
      rw [List.length_map]; exact beq_iff_eq.mpr (by omega)
    simp only [hk, hk1, ↓reduceDIte, ↓reduceIte]
    unfold uWeakRowSystemOf; dsimp only []
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)))))
    · dsimp only []
      apply uCircOfCB_raw_eq_of_eq
      rw [uCircOfCB_mkConst_cb, uCircOfCB_mkConstVec_cb,
        uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb]
    · dsimp only []
      rw [uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire]
    · dsimp only [BoolCircuit.numWires, CircuitBuilder.toBoolCircuit, CircuitBuilder.numWires]
      simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
      congr 1; congr 1
      unfold uRowTermOf; dsimp only []
      refine Prod.ext ?_ ?_
      · dsimp only []
        rw [uCircOfCB_mkConstVec_wires, uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb]
      · dsimp only []
        rw [List.ofFn_const, uCircOfCB_mkConst_wire, uCircOfCB_mkConstVec_cb,
          uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire, uCircOfCB_mkAnd_cb]

/-- **Deliverable 1 (bounded form)**: `toWeakRowSystem` is in `PolyTM` whenever `X.n` is
polynomially bounded in `|encodePLLETR X|`. -/
theorem toWeakRowSystem_polyTM_of_bound (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encodeWeakRowSystem (fun x => toWeakRowSystem x.1) := by
  let eX := encBoundedPLLETR P
  have hMain : PolyTM eX encodeWeakRowSystem (fun x =>
      if h0 : x.1.n = 0 then trivialWeakRowSystem (evalZeroVarFormula (h0 ▸ x.1.formula))
      else if hm : 1 ≤ x.1.m then toWeakRowSystemMain x.1 hm
      else trivialWeakRowSystem false) := by
    have hn0 : PolyTM eX encBool (fun x => x.1.n == 0) :=
      PolyTM.comp₂ (plletr_n_polyTM P) (PolyTM.const eX encNat 0) PolyTM.natBeq
    have hm0 : PolyTM eX encBool (fun x => x.1.m == 0) :=
      PolyTM.comp₂ (plletr_m_polyTM P) (PolyTM.const eX encNat 0) PolyTM.natBeq
    have hEval0 : PolyTM eX encBool (fun x => uEvalZeroVar (uQFToRPN (uQFFormulaOf x.1.formula))) :=
      PolyTM.comp' (plletr_rpn_polyTM P) uEvalZeroVar_polyTM
    have hTriv0 : PolyTM eX encUWeakRowSystem
        (fun x => uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf x.1.formula))))) :=
      PolyTM.of_eq (fun x => by cases uEvalZeroVar (uQFToRPN (uQFFormulaOf x.1.formula)) <;> rfl)
        (PolyTM.ite hEval0
          (PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem true)))
          (PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem false))))
    have hTrivFalse : PolyTM eX encUWeakRowSystem
        (fun _ => uWeakRowSystemOf (trivialWeakRowSystem false)) :=
      PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem false))
    have hNonZero : PolyTM eX encUWeakRowSystem
        (fun x => if (x.1.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
                  else uToWeakRowSystemMain x.1) :=
      PolyTM.ite hm0 hTrivFalse (uToWeakRowSystemMain_polyTM P)
    have hAll : PolyTM eX encUWeakRowSystem
        (fun x => if (x.1.n == 0) = true
                  then uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf x.1.formula))))
                  else if (x.1.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
                  else uToWeakRowSystemMain x.1) :=
      PolyTM.ite hn0 hTriv0 hNonZero
    obtain ⟨m⟩ := hAll
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    have hm := m.outputsFun x
    rw [encodeWeakRowSystem_eq_u]
    suffices hEq : uWeakRowSystemOf
        (if h0 : x.1.n = 0 then trivialWeakRowSystem (evalZeroVarFormula (h0 ▸ x.1.formula))
         else if hm1 : 1 ≤ x.1.m then toWeakRowSystemMain x.1 hm1
         else trivialWeakRowSystem false) =
        (if (x.1.n == 0) = true
         then uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf x.1.formula))))
         else if (x.1.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
         else uToWeakRowSystemMain x.1) by
      rw [hEq]; exact hm
    by_cases h0 : x.1.n = 0
    · simp only [h0, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
      rcases x with ⟨⟨m', pairs', n', form'⟩, hx⟩
      dsimp only at h0 ⊢; subst h0; rw [uEvalZeroVar_eq form']
    · have h0b : (x.1.n == 0) = false := beq_false_of_ne h0
      simp only [h0, h0b, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      by_cases hm1 : 1 ≤ x.1.m
      · have hm0b : (x.1.m == 0) = false := beq_false_of_ne (by omega)
        simp only [hm1, hm0b, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        exact (uToWeakRowSystemMain_eq x.1 hm1).symm
      · have hm0b : (x.1.m == 0) = true := beq_iff_eq.mpr (by omega)
        simp only [hm1, hm0b, ↓reduceDIte, ↓reduceIte]
  exact PolyTM.of_eq (fun _ => rfl) hMain

end ToWeakRowSystemPolyTM

/-! ## Section 3: Complete Algebraic Lower-Bound Compiler (`plletrToPairedWord_polyTM_of_bound`, Deliverable 3) -/

section CompleteAlgebraicCompiler

private lemma uExistsBit_gates_ge (m i : ℕ) (c : UCirc) (k : ℕ) :
    c.2.1 + 1 + 3 * k ≤ ((List.range k).foldl (uExistsBitStep m i) (uConst c false)).1.2.1 := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, mul_zero, add_zero]
    obtain ⟨_, hb, _, _⟩ := uConst_enc_le c false; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [uExistsBitStep]
    obtain ⟨_, hb, _, _⟩ := uOr_enc_le ((List.range k).foldl (uExistsBitStep m i) (uConst c false)).1
      ((List.range k).foldl (uExistsBitStep m i) (uConst c false)).2 (i * m + k)
    omega

private lemma uAtMostOne_gates_ge (m i : ℕ) (c : UCirc) (k : ℕ) :
    c.2.1 ≤ ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).1.2.1 := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    obtain ⟨_, hb, _, _⟩ := uConst_enc_le c true; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [uAtMostOneStep]
    have hinner : ∀ (j : ℕ) (c0 : UCirc), c0.2.1 ≤
        ((List.range j).foldl (uAtMostOnePairsStep m i k) (uConst c0 true)).1.2.1 := by
      intro j c0
      induction j with
      | zero =>
        simp only [List.range_zero, List.foldl_nil]
        obtain ⟨_, hb, _, _⟩ := uConst_enc_le c0 true; omega
      | succ j ihj =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set p := (List.range j).foldl (uAtMostOnePairsStep m i k) (uConst c0 true)
        dsimp only [uAtMostOnePairsStep]
        split_ifs
        · obtain ⟨_, h1b, _, _⟩ := uAnd_enc_le p.1 (i * m + k) (i * m + j)
          obtain ⟨_, h2b, _, _⟩ := uNot_enc_le (uAnd p.1 (i * m + k) (i * m + j)).1
            (uAnd p.1 (i * m + k) (i * m + j)).2
          obtain ⟨_, h3b, _, _⟩ := uAnd_enc_le
            (uNot (uAnd p.1 (i * m + k) (i * m + j)).1 (uAnd p.1 (i * m + k) (i * m + j)).2).1
            p.2
            (uNot (uAnd p.1 (i * m + k) (i * m + j)).1 (uAnd p.1 (i * m + k) (i * m + j)).2).2
          omega
        · exact ihj
    have h1 := hinner m ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).1
    dsimp only [uAtMostOnePairs]
    obtain ⟨_, hab, _, _⟩ := uAnd_enc_le (uAtMostOnePairs m i k ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).1).1
      ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).2
      (uAtMostOnePairs m i k ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).1).2
    dsimp only [uAtMostOnePairs] at hab
    omega

private lemma uBuildValidSel_gates_ge (m : ℕ) (c : UCirc) (k : ℕ) :
    c.2.1 + k * (m + 1) ≤ ((List.range k).foldl (uBuildValidSelStep m) (uConst c true)).1.2.1 := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    obtain ⟨_, hb, _, _⟩ := uConst_enc_le c true; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uBuildValidSelStep m) (uConst c true)
    dsimp only [uBuildValidSelStep]
    have h1 : prev.1.2.1 + 1 + 3 * m ≤ (uExistsBit m k prev.1).1.2.1 := uExistsBit_gates_ge m k prev.1 m
    have h2 : (uExistsBit m k prev.1).1.2.1 ≤ (uAtMostOne m k (uExistsBit m k prev.1).1).1.2.1 :=
      uAtMostOne_gates_ge m k (uExistsBit m k prev.1).1 m
    obtain ⟨_, h3b, _, _⟩ := uAnd_enc_le (uAtMostOne m k (uExistsBit m k prev.1).1).1
      (uExistsBit m k prev.1).2 (uAtMostOne m k (uExistsBit m k prev.1).1).2
    obtain ⟨_, h4b, _, _⟩ := uAnd_enc_le
      (uAnd (uAtMostOne m k (uExistsBit m k prev.1).1).1 (uExistsBit m k prev.1).2 (uAtMostOne m k (uExistsBit m k prev.1).1).2).1
      prev.2
      (uAnd (uAtMostOne m k (uExistsBit m k prev.1).1).1 (uExistsBit m k prev.1).2 (uAtMostOne m k (uExistsBit m k prev.1).1).2).2
    have hmul : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := by ring
    omega

private lemma wrs_gates_add_k_le_len (S : WeakRowSystem) :
    S.circuit.numGates + S.k ≤ (encodeWeakRowSystem S).length := by
  unfold encodeWeakRowSystem encBoolCircuit encFinFun
  simp only [List.length_append]
  have h1 := encList_length_ge (fun k : Fin S.circuit.numGates => encGate (S.circuit.gates k))
    (List.finRange S.circuit.numGates)
  simp only [List.length_finRange] at h1
  have h2 := encList_length_ge (encList encRowTermSpec) (List.ofFn S.rowTerms)
  simp only [List.length_ofFn] at h2
  omega

set_option maxHeartbeats 800000 in
private lemma toWeakRowSystem_numInputs_le (X : PLLETRInstance) :
    (toWeakRowSystem X).circuit.numInputs ≤ (encodeWeakRowSystem (toWeakRowSystem X)).length := by
  unfold toWeakRowSystem
  split_ifs with h0 hm
  · simp [trivialWeakRowSystem]
  · refine le_trans ?_ (wrs_gates_add_k_le_len (toWeakRowSystemMain X hm))
    have hmain : toWeakRowSystemMain X hm = (toWeakRowSystemMainSpec X hm).1 := rfl
    conv at hmain => rhs; delta toWeakRowSystemMainSpec; dsimp (config := { zeta := true, beta := true, iota := true, proj := false }) only []
    rw [hmain]
    have hcb1_ge : X.n * X.m + X.n ≤ (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb'.gates.size := by
      have hu := uCircOfCB_buildValidSel X (CircuitBuilder.empty (witnessLen X))
      have hg := uBuildValidSel_gates_ge X.m (uCircOfCB (CircuitBuilder.empty (witnessLen X))) X.n
      have hu1 := congrArg (fun p => p.1.2.1) hu
      dsimp only [uBuildValidSel, uCircOfCB] at hu1 hg
      have h0size : (CircuitBuilder.empty (witnessLen X)).gates.size = 0 := rfl
      have hmul : X.n * (X.m + 1) = X.n * X.m + X.n := by ring
      omega
    have hExt : ∀ {n : ℕ} {c₁ c₂ : CircuitBuilder n}, c₁.Extends c₂ → c₁.gates.size ≤ c₂.gates.size := by
      intro _ _ _ he; have h1 := he.1; unfold CircuitBuilder.numWires at h1; omega
    have hrowsLen := (buildFormula X hm (buildValidSel X (CircuitBuilder.empty (witnessLen X))).cb' X.formula 0 (by omega) (fun _ h => h)).rowsLen
    split_ifs with hk
    · dsimp only [CircuitBuilder.toBoolCircuit]
      change X.n * X.m + X.n + (collectGeAtoms X.formula).length ≤ _
      refine Nat.add_le_add ?_ (by omega)
      exact le_trans hcb1_ge (le_trans (hExt (buildFormula ..).ext)
        (le_trans (hExt (CircuitBuilder.mkAnd ..).ext)
          (le_trans (hExt (CircuitBuilder.mkAnd ..).ext)
            (le_trans (hExt (CircuitBuilder.mkConstVec ..).ext) (hExt (CircuitBuilder.mkConst ..).ext)))))
    · dsimp only [CircuitBuilder.toBoolCircuit]
      change X.n * X.m + X.n + (collectGeAtoms X.formula).length ≤ _
      refine Nat.add_le_add ?_ (by omega)
      exact le_trans hcb1_ge (le_trans (hExt (buildFormula ..).ext)
        (le_trans (hExt (CircuitBuilder.mkAnd ..).ext)
          (le_trans (hExt (CircuitBuilder.mkAnd ..).ext)
            (le_trans (hExt (CircuitBuilder.mkConstVec ..).ext) (hExt (CircuitBuilder.mkConst ..).ext)))))
  · simp [trivialWeakRowSystem]

/-- **Deliverable 3 (bounded form)**: The complete algebraic lower-bound compiler
`compileWeakRowSystem ∘ toWeakRowSystem` is in `PolyTM` whenever `X.n` is polynomially bounded
in `|encodePLLETR X|`. -/
theorem plletrToPairedWord_polyTM_of_bound (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encodePairedReturnWord
      (fun x => compileWeakRowSystem (toWeakRowSystem x.1)) := by
  have h1 : PolyTM (encBoundedPLLETR P) (encBoundedWRS Polynomial.X)
      (fun x => ⟨toWeakRowSystem x.1, by simpa using toWeakRowSystem_numInputs_le x.1⟩) := by
    obtain ⟨m⟩ := toWeakRowSystem_polyTM_of_bound P
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => m.outputsFun x⟩⟩
  exact h1.comp (compileWeakRowSystem_polyTM_of_bound Polynomial.X)

end CompleteAlgebraicCompiler

/-! ## Section 4: Unconditional Standard-Encoding Compiler (`encodePLLETRStd`)

Standard ETR / PLL-ETR input encoding lists the `n` variables in unary (`encUnary X.n`),
matching `Sized PLLETRInstance` where `X.n` contributes `n` to `bitSize`.
With `encodePLLETRStd`, `X.n < (encodePLLETRStd X).length` holds unconditionally for every
`X : PLLETRInstance`, giving an unconditional `PolyTM` compiler from `PLLETRInstance` to
`PairedReturnWord`. -/

section UnconditionalStdPLLETR

/-- Standard binary encoding of `PLLETRInstance` with unary variable count `encUnary X.n`
(matching `Sized PLLETRInstance`). -/
def encodePLLETRStd (X : PLLETRInstance) : List Bool :=
  encNat X.m ++ encFinFun encIntVec2 X.pairs ++ encUnary X.n ++ encQFFormula X.formula

private lemma encodePLLETRStd_split (X : PLLETRInstance) :
    encodePLLETRStd X =
      encNat X.m ++ (encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))) := by
  unfold encodePLLETRStd encFinFun
  rw [← encUQFFormula_uQFFormulaOf, List.append_assoc, List.append_assoc]

private lemma std_m_polyTM : PolyTM encodePLLETRStd encNat (fun X => X.m) := by
  let eRest := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let ePair : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eRest p.2
  have h1 : PolyTM encodePLLETRStd ePair (fun X => (X.m, X)) :=
    PolyTM.reindex encodePLLETRStd_split
  have h2 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := eRest))
  exact PolyTM.of_eq (fun _ => rfl) h2

private lemma std_pairs_polyTM : PolyTM encodePLLETRStd (encList encIntVec2) (fun X => List.ofFn X.pairs) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eP2 (fun X => (List.ofFn X.pairs, X)) := PolyTM.reindex (fun _ => rfl)
  have h3 := PolyTM.comp' (PolyTM.comp' h1 h2) ((splitEncList splitEncIntVec2).fst_concat (eb := eT2))
  exact PolyTM.of_eq (fun _ => rfl) h3

private lemma std_nU_polyTM : PolyTM encodePLLETRStd encUnary (fun X => X.n) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encUnary p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUnary (fun X => X.n) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncUnary.fst_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma std_n_polyTM : PolyTM encodePLLETRStd encNat (fun X => X.n) :=
  PolyTM.toNat_of std_nU_polyTM

private lemma std_uFormula_polyTM : PolyTM encodePLLETRStd encUQFFormula (fun X => uQFFormulaOf X.formula) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encUnary p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUQFFormula (fun X => uQFFormulaOf X.formula) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncUnary.snd_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma std_rpn_polyTM :
    PolyTM encodePLLETRStd (encList encUQFToken) (fun X => uQFToRPN (uQFFormulaOf X.formula)) :=
  PolyTM.comp' std_uFormula_polyTM uQFToRPN_polyTM

private lemma std_geCount_polyTM :
    PolyTM encodePLLETRStd encNat (fun X => (collectGeAtoms X.formula).length) :=
  PolyTM.of_eq (fun X => uGeCount_eq X.formula) (PolyTM.comp' std_rpn_polyTM uGeCount_polyTM)

private lemma std_witnessLen_polyTM :
    PolyTM encodePLLETRStd encNat (fun X => witnessLen X) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ std_n_polyTM std_m_polyTM PolyTM.natMul) std_n_polyTM PolyTM.natAdd)
    std_geCount_polyTM PolyTM.natAdd

private lemma std_m_le (X : PLLETRInstance) : X.m ≤ (encodePLLETRStd X).length := by
  have h1 := encList_length_ge encIntVec2 (List.ofFn X.pairs)
  simp only [List.length_ofFn] at h1
  unfold encodePLLETRStd encFinFun; simp only [List.length_append]; omega

private lemma std_n_le (X : PLLETRInstance) : X.n ≤ (encodePLLETRStd X).length := by
  unfold encodePLLETRStd; simp only [List.length_append, encUnary, List.length_replicate]; omega

private lemma std_bitSize_le (X : PLLETRInstance) :
    Sized.bitSize X ≤ 3 * (encodePLLETRStd X).length + 2 := by
  have hm := std_m_le X
  have hn := std_n_le X
  have hvecs : (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) ≤ (encFinFun encIntVec2 X.pairs).length := by
    unfold encFinFun
    have hlist : ∀ (l : List IntVec2), (l.map intVec2BitLen).sum ≤ (encList encIntVec2 l).length := by
      intro l; induction l with
      | nil => simp [encList]
      | cons v t ih =>
        simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
        have hv : intVec2BitLen v ≤ (encIntVec2 v).length := by
          unfold intVec2BitLen encIntVec2; rw [List.length_append]
          have ha := intBitLen_le_encInt_len v.a; have hb := intBitLen_le_encInt_len v.b; omega
        omega
    have hsum : (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) = ((List.ofFn X.pairs).map intVec2BitLen).sum := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum]; exact hlist (List.ofFn X.pairs)
  have hform := qfFormulaSize_le_enc X.formula
  have hlen : (encodePLLETRStd X).length =
      (encNat X.m).length + (encFinFun encIntVec2 X.pairs).length +
      (encUnary X.n).length + (encQFFormula X.formula).length := by
    unfold encodePLLETRStd; simp only [List.length_append]
  dsimp only [Sized.bitSize]
  omega

private lemma std_uniformBitWidth_le (X : PLLETRInstance) :
    uniformBitWidth X ≤
      (Polynomial.C 10 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) ^ 2).eval (encodePLLETRStd X).length := by
  have h1 := uniformBitWidth_le X
  have h2 := std_bitSize_le X
  set N := (encodePLLETRStd X).length
  have h3 : Sized.bitSize X + 1 ≤ 3 * N + 3 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have heval : (Polynomial.C 10 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) ^ 2).eval N =
      10 * (3 * N + 3) ^ 2 := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  rw [heval]
  calc uniformBitWidth X ≤ 10 * (Sized.bitSize X + 1) ^ 2 := h1
    _ = 10 * ((Sized.bitSize X + 1) * (Sized.bitSize X + 1)) := by ring
    _ ≤ 10 * ((3 * N + 3) * (3 * N + 3)) := Nat.mul_le_mul_left 10 h4
    _ = 10 * (3 * N + 3) ^ 2 := by ring

private lemma std_maxNormSqProd_polyTM : PolyTM encodePLLETRStd encNat (fun X => maxNormSqProd X) := by
  have hNorms := PolyTM.comp' std_pairs_polyTM (PolyTM.listMap0 splitEncIntVec2 intVec2_normSq_polyTM)
  refine PolyTM.of_eq (fun X => ?_) (PolyTM.comp' hNorms PolyTM.listProdNat)
  unfold maxNormSqProd; rw [List.map_ofFn, Fin.prod_ofFn]; rfl

private lemma foldl_max_eq_foldr_max_std {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => max acc (f x)) init = max init (l.foldr (fun x acc => max (f x) acc) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]
    omega

set_option maxHeartbeats 800000 in
private lemma std_uniformBitWidth_polyTM : PolyTM encodePLLETRStd encNat (fun X => uniformBitWidth X) := by
  let eIn := encodePLLETRStd
  have hPolys : PolyTM eIn (encList encUPoly) (fun X => (collectAllPolys X.formula).map uPolyOf) :=
    PolyTM.of_eq (fun X => uCollectAllPolys_eq X.formula)
      (PolyTM.comp' std_rpn_polyTM uCollectAllPolys_polyTM)
  have hMaxD0 := std_maxNormSqProd_polyTM
  have hMaxD : PolyTM eIn encNat (fun X => maxNormSqProd X + 1) := PolyTM.comp' hMaxD0 PolyTM.natSucc
  have hMaxLen : PolyTM eIn encNat (fun X => (collectAllPolys X.formula).foldr (fun f acc => max f.length acc) 1) := by
    let eU : Unit → List Bool := fun _ => []
    let eQ := encProd eU (encProd encNat encUPoly)
    have hStep : PolyTM eQ encNat (fun q => max q.2.1 q.2.2.length) :=
      PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.listLen splitEncUMon)) PolyTM.natMax
    let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
    have hFold : PolyTM (encList encUPoly) encNat (fun ps => ps.foldl (fun acc f => max acc f.length) 1) :=
      PolyTM.listFoldl_on (ea := eU) (es := encNat) (encA := encUPoly) (eg := encList encUPoly)
        splitEncUPoly (PolyTM.const _ eU ()) (PolyTM.const _ encNat 1) (PolyTM.id _) hStep B (fun ps k _ => by
          have hle : ∀ (l : List UPoly) (init : ℕ), l.foldl (fun acc f => max acc f.length) init ≤ max init (encList encUPoly l).length := by
            intro l; induction l with
            | nil => intro init; simp [encList]
            | cons a t ih =>
              intro init; simp only [List.foldl_cons]
              have h1 := ih (max init a.length)
              have h2 : a.length < (encUPoly a).length := encList_length_ge encUMon a
              have h3 : (encList encUPoly (a :: t)).length = 1 + (encUPoly a).length + (encList encUPoly t).length := by
                simp [encList]; omega
              omega
          have htake : ∀ (l : List UPoly) (k : ℕ), (encList encUPoly (l.take k)).length ≤ (encList encUPoly l).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro k; cases k with
              | zero => simp [encList]
              | succ k => simp only [List.take_succ_cons, encList, List.length_cons, List.length_append]; have := ih k; omega
          have h1 := le_trans (hle (ps.take k) 1) (max_le_max_left 1 (htake ps k))
          have h2 := encNat_length_le ((ps.take k).foldl (fun acc f => max acc f.length) 1)
          have h3 : natBitLen ((ps.take k).foldl (fun acc f => max acc f.length) 1) ≤ (encList encUPoly ps).length + 2 := by
            unfold natBitLen; have := Nat.log_le_self 2 ((ps.take k).foldl (fun acc f => max acc f.length) 1); omega
          have hB : B.eval (encList encUPoly ps).length = 4 * (encList encUPoly ps).length + 8 := by simp [B]
          dsimp only [id]
          change (encNat ((ps.take k).foldl (fun acc f => max acc f.length) 1)).length ≤ B.eval _
          rw [hB]; omega)
    refine PolyTM.of_eq (fun X => ?_) (PolyTM.comp' hPolys hFold)
    rw [foldl_max_eq_foldr_max_std, List.foldr_map]
    have hfold_one : ∀ (l : List (SparsePoly X.n)),
        max 1 (l.foldr (fun f acc => max (uPolyOf f).length acc) 0) =
        l.foldr (fun f acc => max f.length acc) 1 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, ← ih, uPolyOf, List.length_map]; omega
    exact hfold_one (collectAllPolys X.formula)
  have hMaxC : PolyTM eIn encNat (fun X => (collectAllPolys X.formula).foldr (fun f acc => max (polyCoeffBound X f) acc) 1) := by
    let eQ := encProd encNat (encProd encNat encUPoly)
    have hStep : PolyTM eQ encNat (fun q => max q.2.1 ((uPolyMaxCoeff q.2.2 + 1) * q.1 ^ (uPolyMaxDeg q.2.2 + 1))) := by
      have hDeg1 : PolyTM eQ encNat (fun q => uPolyMaxDeg q.2.2 + 1) :=
        PolyTM.comp' (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) uPolyMaxDeg_polyTM) PolyTM.natSucc
      have hPow : PolyTM eQ encNat (fun q => q.1 ^ (uPolyMaxDeg q.2.2 + 1)) :=
        PolyTM.natPow_on PolyTM.fst hDeg1 (Polynomial.X + Polynomial.C 1) (fun q => by
          have h1 := uPolyMaxDeg_le_encLen q.2.2
          have h2 : (encUPoly q.2.2).length ≤ (eQ q).length :=
            le_trans (right_le_encProd_length encNat encUPoly q.2) (right_le_encProd_length encNat (encProd encNat encUPoly) q)
          dsimp only [eQ] at h2 ⊢; simp; omega)
      have hCoeff1 : PolyTM eQ encNat (fun q => uPolyMaxCoeff q.2.2 + 1) :=
        PolyTM.comp' (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) uPolyMaxCoeff_polyTM) PolyTM.natSucc
      exact PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp₂ hCoeff1 hPow PolyTM.natMul) PolyTM.natMax
    let B : Polynomial ℕ := Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 20
    have hFold := PolyTM.listFoldl_on (ea := encNat) (es := encNat) (encA := encUPoly) (eg := eIn)
      splitEncUPoly hMaxD (PolyTM.const eIn encNat 1) hPolys hStep B (fun X k _ => by
        set N := (eIn X).length
        have hD_bl : natBitLen (maxNormSqProd X + 1) ≤ 3 * N + 3 := by
          have hprod_bl : ∀ (l : List IntVec2), natBitLen (l.map IntVec2.normSq).prod ≤ 3 * (encList encIntVec2 l).length + 1 := by
            intro l; induction l with
            | nil => simp [natBitLen, encList]
            | cons u t ih =>
              simp only [List.map_cons, List.prod_cons, encList, List.length_cons, List.length_append]
              have hmul := natBitLen_mul_le' u.normSq (t.map IntVec2.normSq).prod
              have hu : natBitLen u.normSq ≤ 2 * (encIntVec2 u).length + 1 := by
                have h1 : natBitLen u.a.natAbs ≤ (encInt u.a).length := by
                  unfold encInt; simp; have := natBitLen_le_encNat_length u.a.natAbs; omega
                have h2 : natBitLen u.b.natAbs ≤ (encInt u.b).length := by
                  unfold encInt; simp; have := natBitLen_le_encNat_length u.b.natAbs; omega
                have hsq1 := natBitLen_mul_le' u.a.natAbs u.a.natAbs
                have hsq2 := natBitLen_mul_le' u.b.natAbs u.b.natAbs
                have hadd := natBitLen_add_le' (u.a.natAbs * u.a.natAbs) (u.b.natAbs * u.b.natAbs)
                unfold IntVec2.normSq encIntVec2; simp only [pow_two, List.length_append]; omega
              omega
          have hpairs_le : (encList encIntVec2 (List.ofFn X.pairs)).length ≤ N := by
            change _ ≤ (encodePLLETRStd X).length
            rw [encodePLLETRStd_split]; simp only [List.length_append]; omega
          have hmax_eq : maxNormSqProd X = ((List.ofFn X.pairs).map IntVec2.normSq).prod := by
            unfold maxNormSqProd; rw [List.map_ofFn, Fin.prod_ofFn]; rfl
          have h1 := hprod_bl (List.ofFn X.pairs)
          have h2 := natBitLen_add_le' (maxNormSqProd X) 1
          have h3 : natBitLen 1 = 1 := rfl
          rw [hmax_eq] at h2 ⊢; omega
        have hPol_le : ∀ f ∈ collectAllPolys X.formula, (encUPoly (uPolyOf f)).length ≤ N := by
          have hgen : ∀ {n : ℕ} (φ : QFFormula n) (f : SparsePoly n), f ∈ collectAllPolys φ → (encSparsePoly f).length ≤ (encQFFormula φ).length := by
            intro n φ; induction φ with
            | atom a => intro f hf; cases a <;> simp [collectAllPolys] at hf <;> subst hf <;> simp [encQFFormula, encQFAtom] <;> omega
            | const _ => intro f hf; simp [collectAllPolys] at hf
            | not ψ ih => intro f hf; simp [collectAllPolys] at hf; have := ih f hf; simp [encQFFormula]; omega
            | and ψ₁ ψ₂ ih₁ ih₂ =>
              intro f hf; simp [collectAllPolys] at hf
              rcases hf with h1 | h2
              · have := ih₁ f h1; simp [encQFFormula]; omega
              · have := ih₂ f h2; simp [encQFFormula]; omega
            | or ψ₁ ψ₂ ih₁ ih₂ =>
              intro f hf; simp [collectAllPolys] at hf
              rcases hf with h1 | h2
              · have := ih₁ f h1; simp [encQFFormula]; omega
              · have := ih₂ f h2; simp [encQFFormula]; omega
          intro f hf
          rw [encUPoly_uPolyOf]
          have h1 := hgen X.formula f hf
          have h2 : (encQFFormula X.formula).length ≤ N := by
            change _ ≤ (encodePLLETRStd X).length
            unfold encodePLLETRStd; simp only [List.length_append]; omega
          omega
        have hFold_bl : ∀ (l : List UPoly) (init : ℕ),
            (∀ f ∈ l, (encUPoly f).length ≤ N) →
            natBitLen init ≤ (N + 1) * (3 * N + 3) + N + 5 →
            natBitLen (l.foldl (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))) init) ≤
              (N + 1) * (3 * N + 3) + N + 5 := by
          intro l; induction l with
          | nil => intro init _ hinit; simpa using hinit
          | cons f t ih =>
            intro init hall hinit
            simp only [List.foldl_cons]
            apply ih _ (fun g hg => hall g (List.mem_cons_of_mem _ hg))
            have hf := hall f (List.mem_cons_self ..)
            have hdeg : uPolyMaxDeg f ≤ N := le_trans (uPolyMaxDeg_le_encLen f) hf
            have hcoeff : natBitLen (uPolyMaxCoeff f + 1) ≤ N + 3 := by
              have hbl_c : ∀ (ms : UPoly) (i0 : ℕ), natBitLen (ms.foldl (fun acc m => max acc m.1.natAbs) i0) ≤ max (natBitLen i0) (encUPoly ms).length := by
                intro ms; induction ms with
                | nil => intro i0; simp [encUPoly, encList]
                | cons a t ih =>
                  intro i0; simp only [List.foldl_cons]
                  have h1 := ih (max i0 a.1.natAbs)
                  have h2 : natBitLen (max i0 a.1.natAbs) = max (natBitLen i0) (natBitLen a.1.natAbs) := by
                    by_cases hle : i0 ≤ a.1.natAbs
                    · rw [max_eq_right hle, max_eq_right (natBitLen_mono' hle)]
                    · rw [max_eq_left (by omega), max_eq_left (natBitLen_mono' (by omega))]
                  have h3 : natBitLen a.1.natAbs ≤ (encInt a.1).length := by
                    unfold encInt; simp; have := natBitLen_le_encNat_length a.1.natAbs; omega
                  have h4 : (encUPoly (a :: t)).length = 1 + (encInt a.1).length + (encList encUnary a.2).length + (encUPoly t).length := by
                    simp [encUPoly, encList, encUMon]; omega
                  omega
              have h1 : natBitLen (uPolyMaxCoeff f) ≤ max (natBitLen 0) (encUPoly f).length := hbl_c f 0
              have h2 := natBitLen_add_le' (uPolyMaxCoeff f) 1
              have h0 : natBitLen 0 = 1 := rfl
              have h1' : natBitLen 1 = 1 := rfl
              omega
            have hpow : natBitLen ((maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1)) ≤ (N + 1) * (3 * N + 3) + 1 := by
              have h1 := natBitLen_pow_le (maxNormSqProd X + 1) (uPolyMaxDeg f + 1)
              have h2 := Nat.mul_le_mul (by omega : uPolyMaxDeg f + 1 ≤ N + 1) hD_bl
              omega
            have hmul := natBitLen_mul_le' (uPolyMaxCoeff f + 1) ((maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))
            have hmax : natBitLen (max init ((uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))) ≤
                max (natBitLen init) (natBitLen ((uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))) := by
              by_cases hle : init ≤ (uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1)
              · rw [max_eq_right hle]; exact le_max_right _ _
              · rw [max_eq_left (by omega)]; exact le_max_left _ _
            omega
        have hall_take : ∀ f ∈ ((collectAllPolys X.formula).map uPolyOf).take k, (encUPoly f).length ≤ N := by
          intro f hf
          have hmem := List.mem_of_mem_take hf
          rcases List.mem_map.mp hmem with ⟨g, hg, rfl⟩
          exact hPol_le g hg
        have hbl := hFold_bl (((collectAllPolys X.formula).map uPolyOf).take k) 1 hall_take (by
          have : natBitLen 1 = 1 := rfl; omega)
        have hEnc := encNat_length_le ((((collectAllPolys X.formula).map uPolyOf).take k).foldl
          (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))) 1)
        have hB : B.eval N = 20 * N ^ 2 + 20 * N + 20 := by simp [B]
        dsimp only
        change (encNat ((((collectAllPolys X.formula).map uPolyOf).take k).foldl
          (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg f + 1))) 1)).length ≤ B.eval N
        rw [hB]
        have hring : (N + 1) * (3 * N + 3) = 3 * N ^ 2 + 6 * N + 3 := by ring
        omega)
    refine PolyTM.of_eq (fun X => ?_) hFold
    dsimp only
    rw [foldl_max_eq_foldr_max_std, List.foldr_map]
    have hfold_one : ∀ (l : List (SparsePoly X.n)),
        max 1 (l.foldr (fun f acc => max ((uPolyMaxCoeff (uPolyOf f) + 1) * (maxNormSqProd X + 1) ^ (uPolyMaxDeg (uPolyOf f) + 1)) acc) 0) =
        l.foldr (fun f acc => max (polyCoeffBound X f) acc) 1 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldr_cons, ← ih, uPolyMaxCoeff_eq, uPolyMaxDeg_eq]
        unfold polyCoeffBound; omega
    exact hfold_one (collectAllPolys X.formula)
  have hBVal := PolyTM.comp' (g := fun n => n + 4)
    (PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ hMaxLen hMaxC PolyTM.natMul) hMaxD PolyTM.natMul)
      (PolyTM.comp₂ hMaxD hMaxD PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.natAddConst 4)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' (g := fun n => n + 4) (PolyTM.comp' hBVal PolyTM.natLog2) (PolyTM.natAddConst 4))

set_option maxHeartbeats 800000 in
private lemma uToWeakRowSystemMain_polyTM_std :
    PolyTM encodePLLETRStd encUWeakRowSystem uToWeakRowSystemMain := by
  let eX := encodePLLETRStd
  let eEnv := encProd (encProd encUnary encUnary) (encProd encUnary (encList encNat))
  have hmU : PolyTM eX encUnary (fun X => X.m) :=
    PolyTM.natToUnary std_m_polyTM Polynomial.X (fun X => by simpa using std_m_le X)
  have hnU : PolyTM eX encUnary (fun X => X.n) := std_nU_polyTM
  have hWU : PolyTM eX encUnary (fun X => uniformBitWidth X) :=
    PolyTM.natToUnary std_uniformBitWidth_polyTM
      (Polynomial.C 10 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) ^ 2)
      std_uniformBitWidth_le
  have hds : PolyTM eX (encList encNat) (fun X => (List.ofFn X.pairs).map IntVec2.normSq) :=
    PolyTM.comp' std_pairs_polyTM (PolyTM.listMap0 splitEncIntVec2 intVec2_normSq_polyTM)
  have hc0 : PolyTM eX encUCirc (fun X => ((witnessLen X, 0, []) : UCirc)) :=
    PolyTM.pair std_witnessLen_polyTM
      (PolyTM.pair (PolyTM.const eX encNat 0) (PolyTM.const eX (encList encRawGate) []))
  have hr1 : PolyTM eX (encProd encUCirc encNat)
      (fun X => uBuildValidSel X.m X.n (witnessLen X, 0, [])) :=
    PolyTM.comp' (PolyTM.pair hmU (PolyTM.pair hnU hc0)) uBuildValidSel_polyTM
  have hEnv : PolyTM eX eEnv
      (fun X => ((X.m, X.n), uniformBitWidth X, (List.ofFn X.pairs).map IntVec2.normSq)) :=
    PolyTM.pair (PolyTM.pair hmU hnU) (PolyTM.pair hWU hds)
  have hr2 : PolyTM eX (encProd encUCirc encUFItem)
      (fun X => uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq)
        (uBuildValidSel X.m X.n (witnessLen X, 0, [])).1 (uQFToRPN (uQFFormulaOf X.formula))) :=
    PolyTM.comp' (PolyTM.pair hEnv (PolyTM.pair (PolyTM.fst_of hr1) std_rpn_polyTM))
      uBuildFormula_polyTM
  have hr3 : PolyTM eX (encProd encUCirc encNat)
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        uAnd r2.1 r1.2 r2.2.2.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hr2)))))
      uAnd_polyTM
  have hr4 : PolyTM eX (encProd encUCirc encNat)
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        uAnd r3.1 r3.2 r2.2.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.fst_of (PolyTM.snd_of hr2))))
      uAnd_polyTM
  have hr5 : PolyTM eX (encProd encUCirc (encList encNat))
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        uConstNat r4.1 (uniformBitWidth X) 0) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair hWU (PolyTM.const eX encNat 0)))
      uConstNat_polyTM
  have hr6 : PolyTM eX (encProd encUCirc encNat)
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        uConst r5.1 false) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.const eX encBool false)) uConst_polyTM
  have hAlpha0 : PolyTM eX (encList encNat)
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        let r6 := uConst r5.1 false
        List.replicate X.m r6.2) :=
    PolyTM.listReplicate_on std_m_polyTM (PolyTM.snd_of hr6) Polynomial.X (fun X => by simpa using std_m_le X)
  have hZeroTerm : PolyTM eX encURowTerm
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        let r6 := uConst r5.1 false
        (r5.2, List.replicate X.m r6.2)) :=
    PolyTM.concat (PolyTM.snd_of hr5) hAlpha0
  have hZeroRow : PolyTM eX (encList encURowTerm)
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        let r6 := uConst r5.1 false
        [(r5.2, List.replicate X.m r6.2)]) :=
    PolyTM.comp₂ hZeroTerm (PolyTM.const eX (encList encURowTerm) []) (PolyTM.listCons encURowTerm)
  have hZeroRows : PolyTM eX (encList (encList encURowTerm))
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        let r6 := uConst r5.1 false
        [[(r5.2, List.replicate X.m r6.2)]]) :=
    PolyTM.comp₂ hZeroRow (PolyTM.const eX (encList (encList encURowTerm)) []) (PolyTM.listCons (encList encURowTerm))
  have hRawRows : PolyTM eX (encList (encList encURowTerm))
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        r2.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hr2))
  have hRowsEmpty : PolyTM eX encBool
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        r2.2.2.2.length == 0) :=
    PolyTM.comp₂ (PolyTM.comp' hRawRows (PolyTM.listLen (splitEncList splitEncURowTerm))) (PolyTM.const eX encNat 0) PolyTM.natBeq
  have hFinalRows := PolyTM.ite hRowsEmpty hZeroRows hRawRows
  have hFinalK := PolyTM.comp' hFinalRows (PolyTM.listLen (splitEncList splitEncURowTerm))
  have hCircOut : PolyTM eX (encCat encNat (encCat encNat (encList encRawGate)))
      (fun X =>
        let r1 := uBuildValidSel X.m X.n (witnessLen X, 0, [])
        let r2 := uBuildFormula X.m X.n (uniformBitWidth X) ((List.ofFn X.pairs).map IntVec2.normSq) r1.1 (uQFToRPN (uQFFormulaOf X.formula))
        let r3 := uAnd r2.1 r1.2 r2.2.2.1
        let r4 := uAnd r3.1 r3.2 r2.2.1
        let r5 := uConstNat r4.1 (uniformBitWidth X) 0
        let r6 := uConst r5.1 false
        (r6.1.1, r6.1.2.1, r6.1.2.2.reverse)) := by
    have h1 := PolyTM.fst_of (PolyTM.fst_of hr6)
    have h2 := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of hr6))
    have h3 := PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of hr6))) (PolyTM.listReverse splitEncRawGate)
    exact PolyTM.concat h1 (PolyTM.concat h2 h3)
  have hAll := PolyTM.concat std_m_polyTM
    (PolyTM.concat std_pairs_polyTM
      (PolyTM.concat hCircOut
        (PolyTM.concat (PolyTM.snd_of hr4)
          (PolyTM.concat std_uniformBitWidth_polyTM
            (PolyTM.concat hFinalK hFinalRows)))))
  exact PolyTM.of_eq (fun _ => rfl) hAll

/-- Unconditional `toWeakRowSystem` in `PolyTM` under `encodePLLETRStd`. -/
theorem toWeakRowSystem_polyTM_std :
    PolyTM encodePLLETRStd encodeWeakRowSystem toWeakRowSystem := by
  let eX := encodePLLETRStd
  have hMain : PolyTM eX encodeWeakRowSystem (fun X =>
      if h0 : X.n = 0 then trivialWeakRowSystem (evalZeroVarFormula (h0 ▸ X.formula))
      else if hm : 1 ≤ X.m then toWeakRowSystemMain X hm
      else trivialWeakRowSystem false) := by
    have hn0 : PolyTM eX encBool (fun X => X.n == 0) :=
      PolyTM.comp₂ std_n_polyTM (PolyTM.const eX encNat 0) PolyTM.natBeq
    have hm0 : PolyTM eX encBool (fun X => X.m == 0) :=
      PolyTM.comp₂ std_m_polyTM (PolyTM.const eX encNat 0) PolyTM.natBeq
    have hEval0 : PolyTM eX encBool (fun X => uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula))) :=
      PolyTM.comp' std_rpn_polyTM uEvalZeroVar_polyTM
    have hTriv0 : PolyTM eX encUWeakRowSystem
        (fun X => uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula))))) :=
      PolyTM.of_eq (fun X => by cases uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula)) <;> rfl)
        (PolyTM.ite hEval0
          (PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem true)))
          (PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem false))))
    have hTrivFalse : PolyTM eX encUWeakRowSystem
        (fun _ => uWeakRowSystemOf (trivialWeakRowSystem false)) :=
      PolyTM.const eX encUWeakRowSystem (uWeakRowSystemOf (trivialWeakRowSystem false))
    have hNonZero : PolyTM eX encUWeakRowSystem
        (fun X => if (X.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
                  else uToWeakRowSystemMain X) :=
      PolyTM.ite hm0 hTrivFalse uToWeakRowSystemMain_polyTM_std
    have hAll : PolyTM eX encUWeakRowSystem
        (fun X => if (X.n == 0) = true
                  then uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula))))
                  else if (X.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
                  else uToWeakRowSystemMain X) :=
      PolyTM.ite hn0 hTriv0 hNonZero
    obtain ⟨m⟩ := hAll
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun X => ?_⟩⟩
    have hm := m.outputsFun X
    rw [encodeWeakRowSystem_eq_u]
    suffices hEq : uWeakRowSystemOf
        (if h0 : X.n = 0 then trivialWeakRowSystem (evalZeroVarFormula (h0 ▸ X.formula))
         else if hm1 : 1 ≤ X.m then toWeakRowSystemMain X hm1
         else trivialWeakRowSystem false) =
        (if (X.n == 0) = true
         then uWeakRowSystemOf (trivialWeakRowSystem (uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula))))
         else if (X.m == 0) = true then uWeakRowSystemOf (trivialWeakRowSystem false)
         else uToWeakRowSystemMain X) by
      rw [hEq]; exact hm
    by_cases h0 : X.n = 0
    · simp only [h0, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
      rcases X with ⟨m', pairs', n', form'⟩
      dsimp only at h0 ⊢; subst h0; rw [uEvalZeroVar_eq form']
    · have h0b : (X.n == 0) = false := beq_false_of_ne h0
      simp only [h0, h0b, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      by_cases hm1 : 1 ≤ X.m
      · have hm0b : (X.m == 0) = false := beq_false_of_ne (by omega)
        simp only [hm1, hm0b, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        exact (uToWeakRowSystemMain_eq X hm1).symm
      · have hm0b : (X.m == 0) = true := beq_iff_eq.mpr (by omega)
        simp only [hm1, hm0b, ↓reduceDIte, ↓reduceIte]
  exact PolyTM.of_eq (fun _ => rfl) hMain

/-- Unconditional algebraic lower-bound compiler `compileWeakRowSystem ∘ toWeakRowSystem` in
`PolyTM` under `encodePLLETRStd`. -/
theorem plletrToPairedWord_polyTM_std :
    PolyTM encodePLLETRStd encodePairedReturnWord
      (fun X => compileWeakRowSystem (toWeakRowSystem X)) := by
  have h1 : PolyTM encodePLLETRStd (encBoundedWRS Polynomial.X)
      (fun X => ⟨toWeakRowSystem X, by simpa using toWeakRowSystem_numInputs_le X⟩) := by
    obtain ⟨m⟩ := toWeakRowSystem_polyTM_std
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun X => m.outputsFun X⟩⟩
  exact h1.comp (compileWeakRowSystem_polyTM_of_bound Polynomial.X)

end UnconditionalStdPLLETR

end ConnLean







