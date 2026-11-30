import ConnLean.TM2UpperStage4B

/-!
# Stages 5 & 6: `buildInvCheck`, `sMulSgnDelta`, `buildOutputs`

Raw `PolyTM` implementations and exact `ofCB` agreement lemmas for
`PolyWit.buildInvCheck`, `PolyWit.sMulSgnDelta`, and `PolyWit.buildOutputs`.
-/

namespace ConnLean

/-! ## Section 0: Shared Matrix & Circuit Combinator Helpers -/

lemma vec3ToList_col {R C W : ℕ} (M : Fin R → Fin C → Fin W → ℕ) (c : Fin C) :
    (vec3ToList M).map (fun row => row.getD c.1 []) = vec2ToList (fun r => M r c) := by
  unfold vec3ToList vec2ToList
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  exact vec2ToList_getD (M r) c

lemma vec3ToList_getD_getD {R C W : ℕ} (M : Fin R → Fin C → Fin W → ℕ) (r : Fin R) (c : Fin C) :
    ((vec3ToList M).getD r.1 []).getD c.1 [] = vecToList (M r c) := by
  rw [vec3ToList_getD M r, vec2ToList_getD (M r) c]

lemma matCol_polyTM :
    PolyTM (encProd (encList (encList (encList encNat))) encNat) (encList (encList encNat))
      (fun p => p.1.map (fun row => row.getD p.2 [])) := by
  have hget : PolyTM (encProd encNat (encList (encList encNat))) (encList encNat)
      (fun p => p.2.getD p.1 []) :=
    PolyTM.comp₂ PolyTM.snd PolyTM.fst (PolyTM.listGetD (splitEncList splitEncNat) [])
  have hmap := PolyTM.listMap (ea := encNat) (splitEncList (splitEncList splitEncNat))
    (f := fun c row => row.getD c []) hget
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.snd PolyTM.fst) hmap)

lemma matCol_mem_le (M : List (List (List ℕ))) (c : ℕ) {Wlen : ℕ}
    (hM : (encList (encList (encList encNat)) M).length ≤ Wlen) :
    ∀ k, ∀ w ∈ (M.map (fun row => row.getD c [])).getD k [], (encNat w).length ≤ Wlen := by
  intro k w hw
  by_cases hk : k < (M.map (fun row => row.getD c [])).length
  · rw [List.getD_eq_getElem _ _ hk, List.getElem_map] at hw
    have hk' : k < M.length := by simpa using hk
    have hrow : (encList (encList encNat) M[k]).length ≤ Wlen :=
      le_trans (encA_le_encList (encList (encList encNat)) (List.getElem_mem hk')) hM
    exact le_trans (encList_list_getD_mem_le M[k] c hw) hrow
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw

lemma rcbSelectVec_len_le (cb : RawCB) (wRange wIdxRange nRange idx : List ℕ) (vals : List (List ℕ)) :
    (rcbSelectVec cb wRange wIdxRange nRange idx vals).2.length ≤ max (vals.getD 0 []).length wRange.length := by
  let stepF : RawCB × List ℕ → ℕ → RawCB × List ℕ := fun st k =>
    let ck := rcbConstVec st.1 wIdxRange k
    let eqk := rcbEqVec ck.1 wIdxRange idx ck.2
    rcbMuxVec eqk.1 wRange eqk.2 (vals.getD k []) st.2
  have hgen : ∀ (l : List ℕ) (st : RawCB × List ℕ),
      st.2.length ≤ max (vals.getD 0 []).length wRange.length →
      (l.foldl stepF st).2.length ≤ max (vals.getD 0 []).length wRange.length := by
    intro l
    induction l with
    | nil => intro st h; simpa using h
    | cons k t ih =>
      intro st _
      simp only [List.foldl_cons]
      apply ih
      have hm := (rcbMuxVec_extLen (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1
        wRange (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).2
        (vals.getD k []) st.2
        (Wlen := (encNat (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).2).length +
          (encList encNat (vals.getD k [])).length + (encList encNat st.2).length +
          2 * (encNat ((rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.1 +
            (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.2 +
            wRange.length * 7)).length + 10)
        (by omega)
        (fun i _ => by
          by_cases hi : i < (vals.getD k []).length
          · rw [List.getD_eq_getElem _ _ hi]; have := encA_le_encList encNat (List.getElem_mem hi); omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
            have h0 := encNat_length_le 0
            have h1 : natBitLen 0 = 1 := by decide
            omega)
        (fun i _ => by
          by_cases hi : i < st.2.length
          · rw [List.getD_eq_getElem _ _ hi]; have := encA_le_encList encNat (List.getElem_mem hi); omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
            have h0 := encNat_length_le 0
            have h1 : natBitLen 0 = 1 := by decide
            omega)
        (fun j hj => by
          have h1 := encNat_length_le ((rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.1 +
            (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.2 + j)
          have h2 := natBitLen_mono_up (a := (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.1 +
            (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.2 + j)
            (b := (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.1 +
            (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.2 + wRange.length * 7)
            (by omega)
          have h3 := natBitLen_le_encNat_length ((rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.1 +
            (rcbEqVec (rcbConstVec st.1 wIdxRange k).1 wIdxRange idx (rcbConstVec st.1 wIdxRange k).2).1.1.2 + wRange.length * 7)
          omega)).2.1
      dsimp only [stepF]; omega
  exact hgen nRange (cb, vals.getD 0 []) (le_max_left _ _)

lemma rawXWires_mem_le (P : RawParams) (r c : ℕ) {w : ℕ} (hw : w ∈ rawXWires P r c) :
    (encNat w).length ≤ 10 * (encRawParams P).length + 2 * natBitLen r + 2 * natBitLen c + 20 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawSignExtWires_mem_le (rpOffX P + (r * rpD P + c) * (rpBx P + 1)) (rpBx P + 1) (rpWRange P) hw
  have ha := natBitLen_add_le_up (rpOffX P) ((r * rpD P + c) * (rpBx P + 1))
  have hb := natBitLen_mul_le_tri (r * rpD P + c) (rpBx P + 1)
  have hc := natBitLen_add_le_up (r * rpD P) c
  have hd := natBitLen_mul_le_tri r (rpD P)
  have he := natBitLen_add_le_up (rpBx P) 1
  have hf : natBitLen 1 = 1 := by decide
  omega

lemma rawDeltaWires_mem_le (P : RawParams) {w : ℕ} (hw : w ∈ rawDeltaWires P) :
    (encNat w).length ≤ 6 * (encRawParams P).length + 10 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawSignExtWires_mem_le (rpOffDelta P) (rpBx P + 1) (rpWRange P) hw
  have h2 := natBitLen_add_le_up (rpBx P) 1
  have h3 : natBitLen 1 = 1 := by decide
  omega

lemma rawRowWires_mem_le (P : RawParams) (r : ℕ) {w : ℕ} (hw : w ∈ rawRowWires P r) :
    (encNat w).length ≤ 6 * (encRawParams P).length + 2 * natBitLen r + 10 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawSliceWires_mem_le (rpOffRows P + r * rpWK P) (rpWKRange P) hw
  have h2 := natBitLen_add_le_up (rpOffRows P) (r * rpWK P)
  have h3 := natBitLen_mul_le_tri r (rpWK P)
  omega

lemma rawZReWires_mem_le (P : RawParams) (m : ℕ) {w : ℕ} (hw : w ∈ rawZReWires P m) :
    (encNat w).length ≤ 8 * (encRawParams P).length + 2 * natBitLen m + 16 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawSignExtWires_mem_le (rpOffZRe P + m * (rpBz P + 1)) (rpBz P + 1) (rpWRange P) hw
  have h2 := natBitLen_add_le_up (rpOffZRe P) (m * (rpBz P + 1))
  have h3 := natBitLen_mul_le_tri m (rpBz P + 1)
  have h4 := natBitLen_add_le_up (rpBz P) 1
  have h5 : natBitLen 1 = 1 := by decide
  omega

lemma rawZImWires_mem_le (P : RawParams) (m : ℕ) {w : ℕ} (hw : w ∈ rawZImWires P m) :
    (encNat w).length ≤ 8 * (encRawParams P).length + 2 * natBitLen m + 16 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawSignExtWires_mem_le (rpOffZIm P + m * (rpBz P + 1)) (rpBz P + 1) (rpWRange P) hw
  have h2 := natBitLen_add_le_up (rpOffZIm P) (m * (rpBz P + 1))
  have h3 := natBitLen_mul_le_tri m (rpBz P + 1)
  have h4 := natBitLen_add_le_up (rpBz P) 1
  have h5 : natBitLen 1 = 1 := by decide
  omega

lemma rawKappaWires_mem_le (P : RawParams) (falseW m : ℕ) {w : ℕ} (hw : w ∈ rawKappaWires P falseW m) :
    (encNat w).length ≤ 8 * (encRawParams P).length + (encNat falseW).length + 2 * natBitLen m + 16 := by
  have hS := rp_scalars_le P
  have hO := rp_offs_le P
  have hRg := rp_ranges_le P
  have h1 := rawZeroExtWires_mem_le (rpOffKappa P + m * rpBz P) (rpBz P) falseW (rpWRange P) hw
  have h2 := natBitLen_add_le_up (rpOffKappa P) (m * rpBz P)
  have h3 := natBitLen_mul_le_tri m (rpBz P)
  omega

/-! ## Section 1: Stage 5 (`rawBuildInvCheck`) -/

def rawAIStep (t : ((RawParams × List (List (List ℕ))) × ℕ) × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1.1; let aW := t.1.1.2; let r := t.1.2; let c := t.2.1; let col := t.2.2
  rcbSelectVec c (rpWRange P) (rpWKRange P) (rpKRange P) (rawRowWires P r) (aW.map (fun row => row.getD col []))

def rawBuildAI (P : RawParams) (aW : List (List (List ℕ))) (cb : RawCB) : RawCB × List (List (List ℕ)) :=
  rcbBuildIntMat rawAIStep (P, aW) cb (rpDRange P) (rpDRange P)

lemma rawAIStep_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams (encList (encList (encList encNat)))) encNat)
        (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) rawAIStep := by
  let E := encProd (encProd (encProd encRawParams (encList (encList (encList encNat)))) encNat)
    (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have haW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hr : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hcol : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hWKR : PolyTM E (encList encNat) (fun t => rpWKRange t.1.1.1) := PolyTM.comp (g := rpWKRange) hP rpWKRange_polyTM
  have hKR : PolyTM E (encList encNat) (fun t => rpKRange t.1.1.1) := PolyTM.comp (g := rpKRange) hP rpKRange_polyTM
  have hrow := PolyTM.comp₂ hP hr rawRowWires_polyTM
  have hvals := PolyTM.comp₂ haW hcol matCol_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp
      (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hWR (PolyTM.pair hWKR hKR))) (PolyTM.pair hrow hvals))
      rcbSelectVec_polyTM)

lemma rawBuildAI_polyTM :
    PolyTM (encProd (encProd encRawParams (encList (encList (encList encNat)))) encRawCB)
      (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rawBuildAI p.1.1 p.1.2 p.2) := by
  let eCtx := encProd encRawParams (encList (encList (encList encNat)))
  have hmat := rcbBuildIntMat_polyTM (eCtx := eCtx) rawAIStep_polyTM
    (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X)
    Polynomial.X
    (fun ctx r c col Wlen hW hwf => by
      rcases ctx with ⟨P, aW⟩
      set M := (eCtx (P, aW)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams _ (P, aW)
      have haW_le : (encList (encList (encList encNat)) aW).length ≤ M := right_le_encProd_length encRawParams _ (P, aW)
      obtain ⟨_, _, _, _, _, hK', hW', _, _, hWK', _⟩ := rp_range_lens_le P
      have hG : (rpKRange P).length * (10 * (rpWKRange P).length + 7 * (rpWRange P).length + 1) ≤
          (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (rpKRange P).length * (10 * (rpWKRange P).length + 7 * (rpWRange P).length + 1) ≤
            M * (10 * M + 7 * M + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : M * (10 * M + 7 * M + 1) = 17 * (M * M) + M := by ring
        have h3 : 20 * M * M = 20 * (M * M) := by ring
        omega
      have hnr : natBitLen r ≤ (encNat r).length := natBitLen_le_encNat_length r
      have hrow_mem : ∀ w ∈ rawRowWires P r, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawRowWires_mem_le P r hw; omega
      obtain ⟨e, hm⟩ := rcbSelectVec_extLen c (rpWRange P) (rpWKRange P) (rpKRange P)
        (rawRowWires P r) (aW.map (fun row => row.getD col [])) (by omega)
        (fun i _ => encList_getD_le_of_mem hrow_mem (by omega) i)
        (fun k w hw => le_trans (matCol_mem_le aW col haW_le k w hw) (by omega))
        (fun j hj => hwf j (le_trans hj hG))
      have hlen0 : ((aW.map (fun row => row.getD col [])).getD 0 []).length ≤ M := by
        by_cases h0 : 0 < aW.length
        · have h0' : 0 < (aW.map (fun row => row.getD col [])).length := by simpa using h0
          rw [List.getD_eq_getElem _ _ h0', List.getElem_map]
          have hr : (encList (encList encNat) aW[0]).length ≤ M :=
            le_trans (encA_le_encList (encList (encList encNat)) (List.getElem_mem h0)) haW_le
          by_cases hc : col < aW[0].length
          · rw [List.getD_eq_getElem _ _ hc]
            have h1 := encList_length_ge encNat aW[0][col]
            have h2 := encA_le_encList (encList encNat) (List.getElem_mem hc)
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; simp
        · have h0' : (aW.map (fun row => row.getD col [])).length ≤ 0 := by simpa using Nat.le_of_not_lt h0
          rw [List.getD_eq_default _ _ h0']; simp
      have hlen := rcbSelectVec_len_le c (rpWRange P) (rpWKRange P) (rpKRange P)
        (rawRowWires P r) (aW.map (fun row => row.getD col []))
      exact ⟨e.mono hG le_rfl, by unfold rawAIStep; simp only [Polynomial.eval_X]; omega, hm⟩)
  let E0 := encProd eCtx encRawCB
  have hP : PolyTM E0 encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hDR : PolyTM E0 (encList encNat) (fun p => rpDRange p.1.1) :=
    PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair PolyTM.fst hDR) (PolyTM.pair PolyTM.snd hDR)) hmat)

def rawInvDeltaNeZero (P : RawParams) (c1 : RawCB) : RawCB × List ℕ × ℕ :=
  let r2 := rcbIntConst c1 (rpWRange P) 0
  let r3 := rcbEqVec r2.1 (rpWRange P) (rawDeltaWires P) r2.2
  let r4 := rcbNot r3.1 r3.2
  (r4.1, r2.2, r4.2)

lemma rawInvDeltaNeZero_polyTM :
    PolyTM (encProd encRawParams encRawCB) (encProd encRawCB (encProd (encList encNat) encNat))
      (fun p => rawInvDeltaNeZero p.1 p.2) := by
  let E := encProd encRawParams encRawCB
  have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
  have hc1 : PolyTM E encRawCB Prod.snd := PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun p => rpWRange p.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hDel : PolyTM E (encList encNat) (fun p => rawDeltaWires p.1) := PolyTM.comp (g := rawDeltaWires) hP rawDeltaWires_polyTM
  have hr2 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc1 hWR) (PolyTM.const E encInt (0 : ℤ))) rcbIntConst_polyTM
  have hr3 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) hWR) (PolyTM.pair hDel (PolyTM.snd_of hr2))) rcbEqVec_polyTM
  have hr4 := PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.snd_of hr3) rcbNot_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨P, c1⟩; rfl)
    (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr4)))

def rawInvCell (P : RawParams) (aiW : List (List (List ℕ))) (zeroW : List ℕ) (c : RawCB) (r col : ℕ) : RawCB × ℕ :=
  let xCol := (rpDRange P).map (fun k => rawXWires P k col)
  let r1 := rcbIntDot c (rpWRange P) (rpDRange P) (aiW.getD r []) xCol
  let rhsW := if r == col then rawDeltaWires P else zeroW
  rcbEqVec r1.1 (rpWRange P) r1.2 rhsW

abbrev InvCellCtx := ((RawParams × List (List (List ℕ))) × List ℕ) × ℕ
def encInvCellCtx : InvCellCtx → List Bool :=
  encProd (encProd (encProd encRawParams (encList (encList (encList encNat)))) (encList encNat)) encNat

lemma rawInvCell_polyTM :
    PolyTM (encProd encInvCellCtx (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawInvCell t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.2.1 t.1.2 t.2.2) := by
  let E := encProd encInvCellCtx (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have haiW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hzeroW : PolyTM E (encList encNat) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hr : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hcol : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hDR : PolyTM E (encList encNat) (fun t => rpDRange t.1.1.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  have hxStep : PolyTM (encProd (encProd encRawParams encNat) encNat) (encList encNat)
      (fun p => rawXWires p.1.1 p.2 p.1.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair PolyTM.snd (PolyTM.snd_of PolyTM.fst)))
      rawXWires_polyTM
  have hxMap := PolyTM.listMap (ea := encProd encRawParams encNat) (f := fun p k => rawXWires p.1 k p.2) splitEncNat hxStep
  have hxCol : PolyTM E (encList (encList encNat))
      (fun t => (rpDRange t.1.1.1.1).map (fun k => rawXWires t.1.1.1.1 k t.2.2)) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hP hcol) hDR) hxMap
  have haiR := PolyTM.comp₂ haiW hr (PolyTM.listGetD (splitEncList (splitEncList splitEncNat)) [])
  have hr1 : PolyTM E (encProd encRawCB (encList encNat))
      (fun t => rcbIntDot t.2.1 (rpWRange t.1.1.1.1) (rpDRange t.1.1.1.1) (t.1.1.1.2.getD t.1.2 [])
        ((rpDRange t.1.1.1.1).map (fun k => rawXWires t.1.1.1.1 k t.2.2))) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hWR hDR)) (PolyTM.pair haiR hxCol)) rcbIntDot_polyTM
  have hcond := PolyTM.comp₂ hr hcol PolyTM.natBeq
  have hDel : PolyTM E (encList encNat) (fun t => rawDeltaWires t.1.1.1.1) :=
    PolyTM.comp (g := rawDeltaWires) hP rawDeltaWires_polyTM
  have hrhs := PolyTM.ite hcond hDel hzeroW
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hWR) (PolyTM.pair (PolyTM.snd_of hr1) hrhs)) rcbEqVec_polyTM

lemma rawInvCell_extLen (P : RawParams) (aiW : List (List (List ℕ))) (zeroW : List ℕ)
    (c : RawCB) (r col Wlen : ℕ)
    (hW : 12 * (encRawParams P).length + (encList (encList (encList encNat)) aiW).length +
      (encList encNat zeroW).length + 4 * (encNat col).length + 30 ≤ Wlen)
    (hwf : ∀ j ≤ (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
        ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1)) +
        ((rpWRange P).length * 9 + 1),
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    c.ExtLen (rawInvCell P aiW zeroW c r col).1
      ((rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
        ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1)) +
        ((rpWRange P).length * 9 + 1)) (2 * Wlen + 2) ∧
    (encNat (rawInvCell P aiW zeroW c r col).2).length ≤ Wlen := by
  have hRg := rp_ranges_le P
  have hnc : natBitLen col ≤ (encNat col).length := natBitLen_le_encNat_length col
  set xCol := (rpDRange P).map (fun k => rawXWires P k col)
  have hx_mem : ∀ k, ∀ w ∈ xCol.getD k [], (encNat w).length ≤ Wlen := by
    intro k w hw
    by_cases hk : k < xCol.length
    · rw [List.getD_eq_getElem _ _ hk] at hw
      have hk' : k < (rpDRange P).length := by simpa [xCol] using hk
      simp only [xCol, List.getElem_map] at hw
      have h1 := rawXWires_mem_le P (rpDRange P)[k] col hw
      have h2 : natBitLen (rpDRange P)[k] ≤ (encRawParams P).length :=
        le_trans (natBitLen_le_encNat_length _) (le_trans (encA_le_encList encNat (List.getElem_mem hk')) hRg.2.2.2.2.2.1)
      omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
  have hai_mem : ∀ k, ∀ w ∈ (aiW.getD r []).getD k [], (encNat w).length ≤ Wlen := by
    intro k w hw
    have h1 := encList_list_list_getD_mem_le aiW r k hw
    omega
  obtain ⟨e1, _, hm1⟩ := rcbIntDot_extLen c (rpWRange P) (rpDRange P) (aiW.getD r []) xCol (by omega)
    hai_mem hx_mem (fun j hj => hwf j (by omega))
  rcases hr1 : rcbIntDot c (rpWRange P) (rpDRange P) (aiW.getD r []) xCol with ⟨c1, dotW⟩
  rw [hr1] at e1 hm1; dsimp only at e1 hm1
  set rhsW := if r == col then rawDeltaWires P else zeroW
  have hrhs_mem : ∀ w ∈ rhsW, (encNat w).length ≤ Wlen := by
    intro w hw; dsimp only [rhsW] at hw
    split_ifs at hw
    · have := rawDeltaWires_mem_le P hw; omega
    · have := encA_le_encList encNat hw; omega
  obtain ⟨e2, hm2⟩ := rcbEqVec_extLen c1 (rpWRange P) dotW rhsW
    (fun i _ => encList_getD_le_of_mem hm1 (by omega) i)
    (fun i _ => encList_getD_le_of_mem hrhs_mem (by omega) i)
    (e1.fresh_shift (fun j hj => hwf j (by omega)))
  have heq : rawInvCell P aiW zeroW c r col = rcbEqVec c1 (rpWRange P) dotW rhsW := by
    unfold rawInvCell; dsimp only; rw [hr1]
  rw [heq]
  exact ⟨e1.trans e2, hm2⟩

abbrev InvMatCtx := (RawParams × List (List (List ℕ))) × List ℕ
def encInvMatCtx : InvMatCtx → List Bool :=
  encProd (encProd encRawParams (encList (encList (encList encNat)))) (encList encNat)

def rawInvRowAll (ctx : InvMatCtx) (cR : RawCB) (r : ℕ) : RawCB × ℕ :=
  rcbAll (fun t => rawInvCell t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.2.1 t.1.2 t.2.2) (ctx, r) cR (rpDRange ctx.1.1)

lemma rawInvRowAll_polyTM :
    PolyTM (encProd encInvMatCtx (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawInvRowAll t.1 t.2.1 t.2.2) := by
  have hall := rcbAll_polyTM (eCtx := encInvCellCtx) rawInvCell_polyTM
    (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X * Polynomial.X +
      Polynomial.C 15 * Polynomial.X + Polynomial.C 2)
    (fun ctx c col Wlen hW hwf => by
      rcases ctx with ⟨⟨⟨P, aiW⟩, zeroW⟩, r⟩
      set M := (encInvCellCtx (((P, aiW), zeroW), r)).length
      have hP_le : (encRawParams P).length ≤ M :=
        le_trans (left_le_encProd_length encRawParams _ (P, aiW))
          (le_trans (left_le_encProd_length _ _ ((P, aiW), zeroW)) (left_le_encProd_length _ _ (((P, aiW), zeroW), r)))
      have hai_le : (encList (encList (encList encNat)) aiW).length ≤ M :=
        le_trans (right_le_encProd_length encRawParams _ (P, aiW))
          (le_trans (left_le_encProd_length _ _ ((P, aiW), zeroW)) (left_le_encProd_length _ _ (((P, aiW), zeroW), r)))
      have hz_le : (encList encNat zeroW).length ≤ M :=
        le_trans (right_le_encProd_length _ _ ((P, aiW), zeroW)) (left_le_encProd_length _ _ (((P, aiW), zeroW), r))
      obtain ⟨_, _, _, _, hD', _, hW', _, _, _, _⟩ := rp_range_lens_le P
      have hG : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
          ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1)) +
          ((rpWRange P).length * 9 + 1) ≤
          (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X * Polynomial.X +
            Polynomial.C 15 * Polynomial.X + Polynomial.C 2).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) ≤
            M * (M + M * (M * 28 + 2)) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (rpDRange P).length * ((rpWRange P).length * 20 + 1) ≤ M * (M * 20 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M + M * (M * 28 + 2)) = 28 * (M * M * M) + 3 * (M * M) := by ring
        have hb : M * (M * 20 + 1) = 20 * (M * M) + M := by ring
        have hc : 50 * M * M * M = 50 * (M * M * M) := by ring
        have hd : 30 * M * M = 30 * (M * M) := by ring
        omega
      obtain ⟨e, hm⟩ := rawInvCell_extLen P aiW zeroW c r col Wlen (by omega) (fun j hj => hwf j (le_trans hj hG))
      exact ⟨e.mono hG le_rfl, hm⟩)
  let E := encProd encInvMatCtx (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hDR : PolyTM E (encList encNat) (fun t => rpDRange t.1.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp
      (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd)) (PolyTM.pair (PolyTM.fst_of PolyTM.snd) hDR))
      hall)

def rawInvMatAll (P : RawParams) (aiW : List (List (List ℕ))) (zeroW : List ℕ) (c4 : RawCB) : RawCB × ℕ :=
  rcbAll (fun t => rawInvRowAll t.1 t.2.1 t.2.2) ((P, aiW), zeroW) c4 (rpDRange P)

lemma rawInvMatAll_polyTM :
    PolyTM (encProd encInvMatCtx encRawCB) (encProd encRawCB encNat)
      (fun p => rawInvMatAll p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hall := rcbAll_polyTM (eCtx := encInvMatCtx) rawInvRowAll_polyTM
    (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X * Polynomial.X +
      Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X +
      Polynomial.C 16 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 2)
    (fun ctx cR r Wlen hW hwf => by
      rcases ctx with ⟨⟨P, aiW⟩, zeroW⟩
      set M := (encInvMatCtx ((P, aiW), zeroW)).length
      have hP_le : (encRawParams P).length ≤ M :=
        le_trans (left_le_encProd_length encRawParams _ (P, aiW)) (left_le_encProd_length _ _ ((P, aiW), zeroW))
      have hai_le : (encList (encList (encList encNat)) aiW).length ≤ M :=
        le_trans (right_le_encProd_length encRawParams _ (P, aiW)) (left_le_encProd_length _ _ ((P, aiW), zeroW))
      have hz_le : (encList encNat zeroW).length ≤ M :=
        right_le_encProd_length _ _ ((P, aiW), zeroW)
      obtain ⟨_, _, _, _, hD', _, hW', _, _, _, _⟩ := rp_range_lens_le P
      have hRg := rp_ranges_le P
      set per := (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
        ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1)) +
        ((rpWRange P).length * 9 + 1)
      have hG : 1 + (rpDRange P).length * (per + 1) ≤
          (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X * Polynomial.X +
            Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X +
            Polynomial.C 16 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) ≤
            M * (M + M * (M * 28 + 2)) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (rpDRange P).length * ((rpWRange P).length * 20 + 1) ≤ M * (M * 20 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M + M * (M * 28 + 2)) = 28 * (M * M * M) + 3 * (M * M) := by ring
        have hb : M * (M * 20 + 1) = 20 * (M * M) + M := by ring
        have hper : per ≤ 50 * (M * M * M) + 30 * (M * M) + 15 * M + 2 := by dsimp only [per]; omega
        have h4 : (rpDRange P).length * (per + 1) ≤ M * (50 * (M * M * M) + 30 * (M * M) + 15 * M + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hc : M * (50 * (M * M * M) + 30 * (M * M) + 15 * M + 3) =
            50 * (M * M * M * M) + 30 * (M * M * M) + 15 * (M * M) + 3 * M := by ring
        have hd : 50 * M * M * M * M = 50 * (M * M * M * M) := by ring
        have he : 30 * M * M * M = 30 * (M * M * M) := by ring
        have hf : 16 * M * M = 16 * (M * M) := by ring
        omega
      obtain ⟨e, hm⟩ := rcbAll_extLen (step := fun t => rawInvCell t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.2.1 t.1.2 t.2.2)
        (((P, aiW), zeroW), r) cR (rpDRange P) per Wlen
        (fun c' col hcol hwl => by
          have hcol_le : (encNat col).length ≤ M :=
            le_trans (encA_le_encList encNat hcol) (le_trans hRg.2.2.2.2.2.1 hP_le)
          exact rawInvCell_extLen P aiW zeroW c' r col Wlen (by omega) hwl)
        (fun j hj => hwf j (le_trans hj hG))
      exact ⟨e.mono hG le_rfl, hm⟩)
  let E := encProd encInvMatCtx encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hDR : PolyTM E (encList encNat) (fun p => rpDRange p.1.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd hDR)) hall)

def rawBuildInvCheck (P : RawParams) (aW : List (List (List ℕ))) (cb : RawCB) : RawCB × ℕ :=
  let r1 := rawBuildAI P aW cb
  let r4 := rawInvDeltaNeZero P r1.1
  let r5 := rawInvMatAll P r1.2 r4.2.1 r4.1
  rcbAnd r5.1 r4.2.2 r5.2

lemma rawBuildInvCheck_polyTM :
    PolyTM (encProd (encProd encRawParams (encList (encList (encList encNat)))) encRawCB)
      (encProd encRawCB encNat)
      (fun p => rawBuildInvCheck p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawParams (encList (encList (encList encNat)))) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hr1 : PolyTM E (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rawBuildAI p.1.1 p.1.2 p.2) := rawBuildAI_polyTM
  have hr4 := PolyTM.comp (PolyTM.pair hP (PolyTM.fst_of hr1)) rawInvDeltaNeZero_polyTM
  have hr5 := PolyTM.comp
    (PolyTM.pair (PolyTM.pair (PolyTM.pair hP (PolyTM.snd_of hr1)) (PolyTM.fst_of (PolyTM.snd_of hr4))) (PolyTM.fst_of hr4))
    rawInvMatAll_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨⟨P, aW⟩, cb⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hr4)) (PolyTM.snd_of hr5)))
      rcbAnd_polyTM)

lemma rawBuildInvCheck_ofCB (inst : NormalizedConnInstance) {cb0 : CircuitBuilder (PolyWit.witnessLen inst)}
    (ab : PolyWit.ABResult inst cb0) (cb : CircuitBuilder (PolyWit.witnessLen inst))
    (hec : ab.cb'.Extends cb) :
    let r := PolyWit.buildInvCheck inst ab cb hec
    rawBuildInvCheck (buildRawParams (normConnToRaw inst)) (vec3ToList ab.aW) (ofCB cb) =
      (ofCB r.cb', r.wire) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, _, _, _, hDR, hKR, hWR, _, _, hWKR, _⟩ := buildRawParams_ranges_eq inst
  have hDRP : rpDRange P = List.range (PolyWit.dDim inst) := hDR
  have hKRP : rpKRange P = List.range (PolyWit.KRows inst) := hKR
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  have hWKRP : rpWKRange P = List.range (PolyWit.wK inst) := hWKR
  unfold rawBuildInvCheck PolyWit.buildInvCheck
  dsimp (config := { iota := false }) only
  -- 1. AI
  split
  rename_i c1 aiW e1 ltAI corAI sz1 h_ai
  have hAI : rawBuildAI P (vec3ToList ab.aW) (ofCB cb) = (ofCB c1, vec3ToList aiW) := by
    unfold rawBuildAI
    rw [hDRP]
    have h := congrArg (fun x => (ofCB x.cb', vec3ToList x.wires)) h_ai
    dsimp only at h; rw [← h]
    exact rcbBuildIntMat_ofCB rawAIStep (P, vec3ToList ab.aW) cb
      (PolyWit.dDim inst) (PolyWit.dDim inst) (WOf inst) _ _ _
      (fun r col c' hc' => by
        dsimp only [rawAIStep]
        rw [hWRP, hWKRP, hKRP, rawRowWires_eq inst r, vec3ToList_col ab.aW col]
        exact rcbSelectVec_ofCB c' (WOf inst) (PolyWit.wK inst) (PolyWit.KRows inst)
          (by unfold PolyWit.KRows polytopeNumRows; omega)
          (PolyWit.sliceWires (PolyWit.offRows inst + r.1 * PolyWit.wK inst) (PolyWit.wK inst))
          (PolyWit.rowWires_lt inst c' r) (sidx := fun w => PolyWit.decRow inst w r)
          (fun w => PolyWit.eval_sliceWires c' _ _ _ w)
          (le_of_lt (nat_lt_two_pow_natBitLen (PolyWit.KRows inst)))
          (fun ℓ => ab.aW ℓ col) (fun ℓ b => Nat.lt_of_lt_of_le (ab.ltA ℓ col b) (hec.trans hc').1)
          (svals := fun ℓ w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specA inst w ℓ col))
          (fun ℓ w => by rw [CircuitBuilder.eval_vec_ext (hec.trans hc') (ab.aW ℓ col) (ab.ltA ℓ col) w, ab.corA ℓ col w]))
  rw [hAI]; dsimp (config := { iota := false }) only
  -- 2. zeroW, eqZero, neZero
  unfold rawInvDeltaNeZero
  dsimp (config := { iota := false }) only
  split
  rename_i c2 zeroW e2 ltZero corZero sz2 h_z
  have hz : rcbIntConst (ofCB c1) (rpWRange P) 0 = (ofCB c2, vecToList zeroW) := by
    rw [hWRP]
    have h := congrArg (fun x => (ofCB x.cb', vecToList x.wires)) h_z
    dsimp only at h; rw [← h]; exact rcbIntConst_ofCB c1 (WOf inst) 0
  rw [hz]; dsimp (config := { iota := false }) only
  split
  rename_i c3 eqZero e3 ltEqZ corEqZ sz3 h_eqZ
  have heqZ : rcbEqVec (ofCB c2) (rpWRange P) (rawDeltaWires P) (vecToList zeroW) = (ofCB c3, eqZero) := by
    rw [hWRP, rawDeltaWires_eq inst]
    have h0 := rcbEqVec_ofCB c2 (WOf inst) (PolyWit.deltaWires inst) zeroW
      (PolyWit.deltaWires_lt inst c2) ltZero (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decDelta inst w))
      (sb := fun _ => CircuitBuilder.intToTwosNat (WOf inst) 0) (PolyWit.eval_deltaWires inst c2) corZero
    refine h0.trans ?_
    have h := congrArg (fun x => (ofCB x.cb', x.wire)) h_eqZ
    exact h
  rw [heqZ]; dsimp (config := { iota := false }) only
  split
  rename_i c4 neZero e4 ltNeZ corNeZ sz4 h_neZ
  have hneZ : rcbNot (ofCB c3) eqZero = (ofCB c4, neZero) := by
    have h0 := rcbNot_ofCB c3 eqZero ltEqZ (fun w => by rw [corEqZ w])
    refine h0.trans ?_
    exact congrArg (fun x => (ofCB x.cb', x.wire)) h_neZ
  rw [hneZ]; dsimp (config := { iota := false }) only
  -- 3. nested sAll
  split
  rename_i c5 matOk e5 ltMatOk corMatOk sz5 h_mat
  have hmat : rawInvMatAll P (vec3ToList aiW) (vecToList zeroW) (ofCB c4) = (ofCB c5, matOk) := by
    unfold rawInvMatAll
    rw [hDRP]
    have h := congrArg (fun x => (ofCB x.cb', x.wire)) h_mat
    dsimp (config := { iota := false }) only at h
    rw [← h]
    apply rcbAll_ofCB (fun t => rawInvRowAll t.1 t.2.1 t.2.2) ((P, vec3ToList aiW), vecToList zeroW) c4
      (PolyWit.dDim inst)
    intro r cR hcR
    dsimp only [rawInvRowAll]
    rw [hDRP]
    apply rcbAll_ofCB (fun t => rawInvCell t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.2.1 t.1.2 t.2.2)
      (((P, vec3ToList aiW), vecToList zeroW), r.1) cR (PolyWit.dDim inst)
    intro col cC hcC
    dsimp (config := { iota := false }) only [rawInvCell]
    rw [hWRP, hDRP, vec3ToList_getD aiW r]
    have hxCol : (List.range (PolyWit.dDim inst)).map (fun k => rawXWires P k col.1) =
        vec2ToList (fun k : Fin (PolyWit.dDim inst) => PolyWit.xWires inst k col) := by
      unfold vec2ToList
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        exact rawXWires_eq inst ⟨i, hi⟩ col
    rw [hxCol]
    have hdot0 := rcbIntDot_ofCB cC (PolyWit.dDim inst) (WOf inst) (aiW r) (fun k => PolyWit.xWires inst k col)
      (fun k b => Nat.lt_of_lt_of_le (ltAI r k b) ((e2.trans (e3.trans e4)).trans (hcR.trans hcC)).1)
      (fun k b => PolyWit.xWires_lt inst cC k col b)
      (sa := fun k w => PolyWit.specAI inst w r k) (sb := fun k w => PolyWit.decX inst w k col)
      (fun k w => by rw [CircuitBuilder.eval_vec_ext ((e2.trans (e3.trans e4)).trans (hcR.trans hcC)) (aiW r k) (ltAI r k) w, corAI r k w])
      (fun k w => PolyWit.eval_xWires inst cC k col w)
    rcases h_dot : PolyWit.sIntDot cC (PolyWit.dDim inst) (WOf inst) (fun k => aiW r k) (fun k => PolyWit.xWires inst k col)
      (fun k b => Nat.lt_of_lt_of_le (ltAI r k b) ((e2.trans (e3.trans e4)).trans (hcR.trans hcC)).1)
      (fun k b => PolyWit.xWires_lt inst cC k col b)
      (sa := fun k w => PolyWit.specAI inst w r k) (sb := fun k w => PolyWit.decX inst w k col)
      (fun k w => by rw [CircuitBuilder.eval_vec_ext ((e2.trans (e3.trans e4)).trans (hcR.trans hcC)) (aiW r k) (ltAI r k) w, corAI r k w])
      (fun k w => PolyWit.eval_xWires inst cC k col w) with ⟨c5', dotW, e5', ltDot, corDot, sz5'⟩
    dsimp only at hdot0; rw [h_dot] at hdot0; dsimp only at hdot0
    rw [hdot0]; dsimp (config := { iota := false }) only
    have hrhs : (if (r.1 == col.1) = true then rawDeltaWires P else vecToList zeroW) =
        vecToList (if r = col then PolyWit.deltaWires inst else zeroW) := by
      by_cases hrc : r = col
      · subst hrc; simp only [beq_self_eq_true, ↓reduceIte]; exact rawDeltaWires_eq inst
      · have hne : (r.1 == col.1) = false := beq_false_of_ne (fun h => hrc (Fin.ext h))
        simp [hrc, hne]
    rw [hrhs]
    have heqC0 := rcbEqVec_ofCB c5' (WOf inst) dotW (if r = col then PolyWit.deltaWires inst else zeroW)
      ltDot (fun b => by split_ifs; exact PolyWit.deltaWires_lt inst c5' b; exact Nat.lt_of_lt_of_le (ltZero b) (((e3.trans e4).trans (hcR.trans hcC)).trans e5').1)
      (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (∑ k : Fin (PolyWit.dDim inst), PolyWit.specAI inst w r k * PolyWit.decX inst w k col))
      (sb := fun w => CircuitBuilder.intToTwosNat (WOf inst) (if r = col then PolyWit.decDelta inst w else 0))
      corDot (fun w => by split_ifs; exact PolyWit.eval_deltaWires inst c5' w; rw [CircuitBuilder.eval_vec_ext (((e3.trans e4).trans (hcR.trans hcC)).trans e5') zeroW ltZero w, corZero w])
    rcases h_eqC : c5'.mkEqVec (WOf inst) dotW (if r = col then PolyWit.deltaWires inst else zeroW)
      ltDot (fun b => by split_ifs; exact PolyWit.deltaWires_lt inst c5' b; exact Nat.lt_of_lt_of_le (ltZero b) (((e3.trans e4).trans (hcR.trans hcC)).trans e5').1)
      (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (∑ k : Fin (PolyWit.dDim inst), PolyWit.specAI inst w r k * PolyWit.decX inst w k col))
      (sb := fun w => CircuitBuilder.intToTwosNat (WOf inst) (if r = col then PolyWit.decDelta inst w else 0))
      corDot (fun w => by split_ifs; exact PolyWit.eval_deltaWires inst c5' w; rw [CircuitBuilder.eval_vec_ext (((e3.trans e4).trans (hcR.trans hcC)).trans e5') zeroW ltZero w, corZero w]) with
      ⟨c6', eqC, e6', ltEqC, corEqC⟩
    dsimp only at heqC0
    rw [h_eqC] at heqC0
    dsimp only [CircuitBuilder.sEqVec]
    rw [h_eqC]
    exact heqC0
  rw [hmat]; dsimp (config := { iota := false }) only
  -- 4. final sAnd
  split
  rename_i c6 allOk e6 ltAll corAll sz6 h_and
  have h := rcbAnd_ofCB c5 neZero matOk (Nat.lt_of_lt_of_le ltNeZ e5.1) ltMatOk
    (spec₁ := fun w => !decide (CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decDelta inst w) % 2 ^ WOf inst =
      CircuitBuilder.intToTwosNat (WOf inst) 0 % 2 ^ WOf inst))
    (fun w => by rw [e5.2 w neZero ltNeZ, corNeZ w]) corMatOk
  exact h.trans (congrArg (fun x => (ofCB x.cb', x.wire)) h_and)

/-! ## Section 2: `rawMulSgnDelta` -/

def rawMulSgnDelta (P : RawParams) (c : RawCB) (vW : List ℕ) : RawCB × List ℕ :=
  let r1 := rcbIntNeg c (rpWRange P) vW
  rcbMuxVec r1.1 (rpWRange P) ((rawDeltaWires P).getD (rpW P - 1) 0) r1.2 vW

lemma rawMulSgnDelta_polyTM :
    PolyTM (encProd (encProd encRawParams encRawCB) (encList encNat)) (encProd encRawCB (encList encNat))
      (fun p => rawMulSgnDelta p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawParams encRawCB) (encList encNat)
  have hP : PolyTM E encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hv : PolyTM E (encList encNat) Prod.snd := PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun p => rpWRange p.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hW : PolyTM E encNat (fun p => rpW p.1.1) := PolyTM.comp (g := rpW) hP rpW_polyTM
  have hDel : PolyTM E (encList encNat) (fun p => rawDeltaWires p.1.1) :=
    PolyTM.comp (g := rawDeltaWires) hP rawDeltaWires_polyTM
  have hmsb := PolyTM.comp₂ hDel (PolyTM.comp₂ hW (PolyTM.const E encNat 1) PolyTM.natSub)
    (PolyTM.listGetD splitEncNat 0)
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hWR) hv) rcbIntNeg_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨⟨P, c⟩, vW⟩; rfl)
    (PolyTM.comp
      (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hWR) (PolyTM.pair hmsb (PolyTM.pair (PolyTM.snd_of hr1) hv)))
      rcbMuxVec_polyTM)

lemma rawMulSgnDelta_extLen (P : RawParams) (c : RawCB) (vW : List ℕ) {Wlen : ℕ}
    (hP : 6 * (encRawParams P).length + 12 ≤ Wlen)
    (hv : ∀ w ∈ vW, (encNat w).length ≤ Wlen)
    (hwf : ∀ j ≤ (rpWRange P).length * 22 + 1 + (rpWRange P).length * 7,
      (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) :
    c.ExtLen (rawMulSgnDelta P c vW).1 ((rpWRange P).length * 22 + 1 + (rpWRange P).length * 7) (2 * Wlen + 2) ∧
    (rawMulSgnDelta P c vW).2.length = (rpWRange P).length ∧
    ∀ w ∈ (rawMulSgnDelta P c vW).2, (encNat w).length ≤ Wlen := by
  obtain ⟨e1, _, hm1⟩ := rcbIntNeg_extLen c (rpWRange P) vW (by omega)
    (fun i _ => encList_getD_le_of_mem hv (by omega) i) (fun j hj => hwf j (by omega))
  rcases hr1 : rcbIntNeg c (rpWRange P) vW with ⟨c1, nvW⟩
  rw [hr1] at e1 hm1; dsimp only at e1 hm1
  have hmsb : (encNat ((rawDeltaWires P).getD (rpW P - 1) 0)).length ≤ Wlen := by
    by_cases h : rpW P - 1 < (rawDeltaWires P).length
    · rw [List.getD_eq_getElem _ _ h]
      have := rawDeltaWires_mem_le P (List.getElem_mem h); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      have h0 := encNat_length_le 0
      have h1 : natBitLen 0 = 1 := by decide
      omega
  obtain ⟨e2, hl2, hm2⟩ := rcbMuxVec_extLen c1 (rpWRange P) ((rawDeltaWires P).getD (rpW P - 1) 0) nvW vW
    hmsb (fun i _ => encList_getD_le_of_mem hm1 (by omega) i)
    (fun i _ => encList_getD_le_of_mem hv (by omega) i)
    (e1.fresh_shift (fun j hj => hwf j (by omega)))
  have heq : rawMulSgnDelta P c vW = rcbMuxVec c1 (rpWRange P) ((rawDeltaWires P).getD (rpW P - 1) 0) nvW vW := by
    unfold rawMulSgnDelta; dsimp only; rw [hr1]
  rw [heq]
  exact ⟨e1.trans e2, hl2, hm2⟩

lemma rawMulSgnDelta_ofCB (inst : NormalizedConnInstance) (cb : CircuitBuilder (PolyWit.witnessLen inst))
    (vW : Fin (WOf inst) → ℕ) (hvW) {sv} (hsv) :
    let r := PolyWit.sMulSgnDelta inst cb vW hvW (sv := sv) hsv
    rawMulSgnDelta (buildRawParams (normConnToRaw inst)) (ofCB cb) (vecToList vW) =
      (ofCB r.cb', vecToList r.wires) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  have hWP : rpW P = WOf inst := (buildRawParams_eq_dims inst).2.2.2.2.2.2.2.2.1
  have hWpos : 0 < WOf inst := by unfold WOf; omega
  unfold rawMulSgnDelta PolyWit.sMulSgnDelta
  dsimp (config := { iota := false }) only
  rw [hWRP, hWP, rawDeltaWires_eq inst]
  split
  rename_i c1 nvW e1 ltNV corNV sz1 h_neg
  have hneg : rcbIntNeg (ofCB cb) (List.range (WOf inst)) (vecToList vW) = (ofCB c1, vecToList nvW) := by
    have h := congrArg (fun x => (ofCB x.cb', vecToList x.wires)) h_neg
    dsimp only at h; rw [← h]; exact rcbIntNeg_ofCB cb (WOf inst) vW hvW hsv
  rw [hneg]; dsimp (config := { iota := false }) only
  rw [vecToList_getD (PolyWit.deltaWires inst) ⟨WOf inst - 1, by omega⟩]
  split
  rename_i c2 resW e2 ltRes corRes sz2 h_mux
  have h := congrArg (fun x => (ofCB x.cb', vecToList x.wires)) h_mux
  dsimp only at h; rw [← h]
  exact rcbSIntMux_ofCB c1 (WOf inst) (PolyWit.deltaWires inst ⟨WOf inst - 1, by omega⟩) nvW vW

/-! ## Section 3: Stage 6 Helpers (`rawBuildBI`, `rawBuildR`, `rawBuildD`, `rawBuildPK`, `rawBuildWeak`, `rawBuildStrict`) -/

/-! ### 3.1 `rawBuildBI` -/

def rawBIStep (t : ((RawParams × List (List (List ℕ))) × ℕ) × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1.1; let bW := t.1.1.2; let r := t.1.2; let c := t.2.1; let m := t.2.2
  rcbSelectVec c (rpWRange P) (rpWKRange P) (rpKRange P) (rawRowWires P r) (bW.map (fun row => row.getD m []))

def rawBuildBI (P : RawParams) (bW : List (List (List ℕ))) (c : RawCB) : RawCB × List (List (List ℕ)) :=
  rcbBuildIntMat rawBIStep (P, bW) c (rpDRange P) (rpNRange P)

lemma rawBuildBI_polyTM :
    PolyTM (encProd (encProd encRawParams (encList (encList (encList encNat)))) encRawCB)
      (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rawBuildBI p.1.1 p.1.2 p.2) := by
  let eCtx := encProd encRawParams (encList (encList (encList encNat)))
  have hstep : PolyTM (encProd (encProd eCtx encNat) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) rawBIStep := rawAIStep_polyTM
  have hmat := rcbBuildIntMat_polyTM (eCtx := eCtx) hstep
    (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X)
    Polynomial.X
    (fun ctx r c m Wlen hW hwf => by
      rcases ctx with ⟨P, bW⟩
      set M := (eCtx (P, bW)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams _ (P, bW)
      have hbW_le : (encList (encList (encList encNat)) bW).length ≤ M := right_le_encProd_length encRawParams _ (P, bW)
      obtain ⟨_, _, _, _, _, hK', hW', _, _, hWK', _⟩ := rp_range_lens_le P
      have hG : (rpKRange P).length * (10 * (rpWKRange P).length + 7 * (rpWRange P).length + 1) ≤
          (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (rpKRange P).length * (10 * (rpWKRange P).length + 7 * (rpWRange P).length + 1) ≤
            M * (10 * M + 7 * M + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : M * (10 * M + 7 * M + 1) = 17 * (M * M) + M := by ring
        have h3 : 20 * M * M = 20 * (M * M) := by ring
        omega
      have hnr : natBitLen r ≤ (encNat r).length := natBitLen_le_encNat_length r
      have hrow_mem : ∀ w ∈ rawRowWires P r, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawRowWires_mem_le P r hw; omega
      obtain ⟨e, hm⟩ := rcbSelectVec_extLen c (rpWRange P) (rpWKRange P) (rpKRange P)
        (rawRowWires P r) (bW.map (fun row => row.getD m [])) (by omega)
        (fun i _ => encList_getD_le_of_mem hrow_mem (by omega) i)
        (fun k w hw => le_trans (matCol_mem_le bW m hbW_le k w hw) (by omega))
        (fun j hj => hwf j (le_trans hj hG))
      have hlen0 : ((bW.map (fun row => row.getD m [])).getD 0 []).length ≤ M := by
        by_cases h0 : 0 < bW.length
        · have h0' : 0 < (bW.map (fun row => row.getD m [])).length := by simpa using h0
          rw [List.getD_eq_getElem _ _ h0', List.getElem_map]
          have hr : (encList (encList encNat) bW[0]).length ≤ M :=
            le_trans (encA_le_encList (encList (encList encNat)) (List.getElem_mem h0)) hbW_le
          by_cases hc : m < bW[0].length
          · rw [List.getD_eq_getElem _ _ hc]
            have h1 := encList_length_ge encNat bW[0][m]
            have h2 := encA_le_encList (encList encNat) (List.getElem_mem hc)
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; simp
        · have h0' : (bW.map (fun row => row.getD m [])).length ≤ 0 := by simpa using Nat.le_of_not_lt h0
          rw [List.getD_eq_default _ _ h0']; simp
      have hlen := rcbSelectVec_len_le c (rpWRange P) (rpWKRange P) (rpKRange P)
        (rawRowWires P r) (bW.map (fun row => row.getD m []))
      exact ⟨e.mono hG le_rfl, by unfold rawBIStep; simp only [Polynomial.eval_X]; omega, hm⟩)
  let E0 := encProd eCtx encRawCB
  have hP : PolyTM E0 encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hDR : PolyTM E0 (encList encNat) (fun p => rpDRange p.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  have hNR : PolyTM E0 (encList encNat) (fun p => rpNRange p.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair PolyTM.fst hNR) (PolyTM.pair PolyTM.snd hDR)) hmat)

/-! ### 3.2 `rawBuildR` -/

def rawRStep (t : ((RawParams × List (List (List ℕ))) × ℕ) × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1.1; let biW := t.1.1.2; let k := t.1.2; let c := t.2.1; let m := t.2.2
  let xRow := (rpDRange P).map (fun r => rawXWires P k r)
  let biCol := biW.map (fun row => row.getD m [])
  rcbIntDot c (rpWRange P) (rpDRange P) xRow biCol

def rawBuildR (P : RawParams) (biW : List (List (List ℕ))) (c : RawCB) : RawCB × List (List (List ℕ)) :=
  rcbBuildIntMat rawRStep (P, biW) c (rpDRange P) (rpNRange P)

lemma rawRStep_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams (encList (encList (encList encNat)))) encNat)
        (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) rawRStep := by
  let E := encProd (encProd (encProd encRawParams (encList (encList (encList encNat)))) encNat)
    (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hbiW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hk : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hDR : PolyTM E (encList encNat) (fun t => rpDRange t.1.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  have hxStep : PolyTM (encProd (encProd encRawParams encNat) encNat) (encList encNat)
      (fun p => rawXWires p.1.1 p.1.2 p.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd))
      rawXWires_polyTM
  have hxMap := PolyTM.listMap (ea := encProd encRawParams encNat) (f := fun p r => rawXWires p.1 p.2 r) splitEncNat hxStep
  have hxRow : PolyTM E (encList (encList encNat))
      (fun t => (rpDRange t.1.1.1).map (fun r => rawXWires t.1.1.1 t.1.2 r)) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hP hk) hDR) hxMap
  have hbiCol : PolyTM E (encList (encList encNat))
      (fun t => t.1.1.2.map (fun row => row.getD t.2.2 [])) :=
    PolyTM.comp₂ hbiW hm matCol_polyTM
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hWR hDR)) (PolyTM.pair hxRow hbiCol)) rcbIntDot_polyTM

lemma rawBuildR_polyTM :
    PolyTM (encProd (encProd encRawParams (encList (encList (encList encNat)))) encRawCB)
      (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rawBuildR p.1.1 p.1.2 p.2) := by
  let eCtx := encProd encRawParams (encList (encList (encList encNat)))
  have hmat := rcbBuildIntMat_polyTM (eCtx := eCtx) rawRStep_polyTM
    (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X * Polynomial.X +
      Polynomial.C 5 * Polynomial.X)
    Polynomial.X
    (fun ctx k c m Wlen hW hwf => by
      rcases ctx with ⟨P, biW⟩
      set M := (eCtx (P, biW)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams _ (P, biW)
      have hbi_le : (encList (encList (encList encNat)) biW).length ≤ M := right_le_encProd_length encRawParams _ (P, biW)
      obtain ⟨_, _, _, _, hD', _, hW', _, _, _, _⟩ := rp_range_lens_le P
      have hRg := rp_ranges_le P
      have hnk : natBitLen k ≤ (encNat k).length := natBitLen_le_encNat_length k
      have hG : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
          ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1)) ≤
          (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X * Polynomial.X +
            Polynomial.C 5 * Polynomial.X).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) ≤
            M * (M + M * (M * 28 + 2)) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (rpDRange P).length * ((rpWRange P).length * 20 + 1) ≤ M * (M * 20 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M + M * (M * 28 + 2)) = 28 * (M * M * M) + 3 * (M * M) := by ring
        have hb : M * (M * 20 + 1) = 20 * (M * M) + M := by ring
        have hc : 50 * M * M * M = 50 * (M * M * M) := by ring
        have hd : 30 * M * M = 30 * (M * M) := by ring
        omega
      set xRow := (rpDRange P).map (fun r => rawXWires P k r)
      have hx_mem : ∀ r, ∀ w ∈ xRow.getD r [], (encNat w).length ≤ Wlen := by
        intro r w hw
        by_cases hr : r < xRow.length
        · rw [List.getD_eq_getElem _ _ hr] at hw
          have hr' : r < (rpDRange P).length := by simpa [xRow] using hr
          simp only [xRow, List.getElem_map] at hw
          have h1 := rawXWires_mem_le P k (rpDRange P)[r] hw
          have h2 : natBitLen (rpDRange P)[r] ≤ (encRawParams P).length :=
            le_trans (natBitLen_le_encNat_length _) (le_trans (encA_le_encList encNat (List.getElem_mem hr')) hRg.2.2.2.2.2.1)
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)] at hw; cases hw
      obtain ⟨e, hl, hm⟩ := rcbIntDot_extLen c (rpWRange P) (rpDRange P) xRow (biW.map (fun row => row.getD m []))
        (by omega) hx_mem (fun r w hw => le_trans (matCol_mem_le biW m hbi_le r w hw) (by omega))
        (fun j hj => hwf j (le_trans hj hG))
      exact ⟨e.mono hG le_rfl, by unfold rawRStep; dsimp only [xRow] at hl; simp only [Polynomial.eval_X]; omega, hm⟩)
  let E0 := encProd eCtx encRawCB
  have hP : PolyTM E0 encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hDR : PolyTM E0 (encList encNat) (fun p => rpDRange p.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  have hNR : PolyTM E0 (encList encNat) (fun p => rpNRange p.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair PolyTM.fst hNR) (PolyTM.pair PolyTM.snd hDR)) hmat)

/-! ### 3.3 `rawBuildD` -/

def rawDStep (t : RawParams × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1; let c := t.2.1; let m := t.2.2
  let r1 := rcbMulVec c (rpWRange P) (rawZReWires P m) (rawZReWires P m)
  let r2 := rcbMulVec r1.1 (rpWRange P) (rawZImWires P m) (rawZImWires P m)
  rcbAddVec r2.1 (rpWRange P) r1.2 r2.2

def rawBuildD (P : RawParams) (c : RawCB) : RawCB × List (List ℕ) :=
  rcbBuildVecArray rawDStep P c (rpNRange P)

lemma rawDStep_polyTM :
    PolyTM (encProd encRawParams (encProd encRawCB encNat)) (encProd encRawCB (encList encNat)) rawDStep := by
  let E := encProd encRawParams (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hRe := PolyTM.comp₂ hP hm rawZReWires_polyTM
  have hIm := PolyTM.comp₂ hP hm rawZImWires_polyTM
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hWR) (PolyTM.pair hRe hRe)) rcbMulVec_polyTM
  have hr2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hWR) (PolyTM.pair hIm hIm)) rcbMulVec_polyTM
  exact PolyTM.of_eq (fun t => by rcases t with ⟨P, c, m⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) hWR) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)))
      rcbAddVec_polyTM)

lemma rawBuildD_polyTM :
    PolyTM (encProd encRawParams encRawCB) (encProd encRawCB (encList (encList encNat)))
      (fun p => rawBuildD p.1 p.2) := by
  have harr := rcbBuildVecArray_polyTM (eCtx := encRawParams) rawDStep_polyTM
    (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 2)
    Polynomial.X
    (fun P c m Wlen hW hwf => by
      set M := (encRawParams P).length
      obtain ⟨_, _, _, _, _, _, hW', _, _, _, _⟩ := rp_range_lens_le P
      have hnm : natBitLen m ≤ (encNat m).length := natBitLen_le_encNat_length m
      set mulG := (rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)
      set addG := (rpWRange P).length * 20 + 1
      have hG : mulG + mulG + addG ≤
          (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 2).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mulG, addG]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M * 28 + 2) = 28 * (M * M) + 2 * M := by ring
        have hb : 60 * M * M = 60 * (M * M) := by ring
        omega
      have hRe_mem : ∀ w ∈ rawZReWires P m, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawZReWires_mem_le P m hw; omega
      have hIm_mem : ∀ w ∈ rawZImWires P m, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawZImWires_mem_le P m hw; omega
      obtain ⟨e1, _, hm1⟩ := rcbMulVec_extLen c (rpWRange P) (rawZReWires P m) (rawZReWires P m) (by omega)
        hRe_mem (fun i _ => encList_getD_le_of_mem hRe_mem (by omega) i) (fun j hj => hwf j (le_trans (by omega) hG))
      rcases hr1 : rcbMulVec c (rpWRange P) (rawZReWires P m) (rawZReWires P m) with ⟨c1, re2⟩
      rw [hr1] at e1 hm1; dsimp only at e1 hm1
      obtain ⟨e2, _, hm2⟩ := rcbMulVec_extLen c1 (rpWRange P) (rawZImWires P m) (rawZImWires P m) (by omega)
        hIm_mem (fun i _ => encList_getD_le_of_mem hIm_mem (by omega) i)
        (e1.fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      rcases hr2 : rcbMulVec c1 (rpWRange P) (rawZImWires P m) (rawZImWires P m) with ⟨c2, im2⟩
      rw [hr2] at e2 hm2; dsimp only at e2 hm2
      obtain ⟨e3, hl3, hm3⟩ := rcbAddVec_extLen c2 (rpWRange P) re2 im2
        (fun i _ => encList_getD_le_of_mem hm1 (by omega) i)
        (fun i _ => encList_getD_le_of_mem hm2 (by omega) i)
        ((e1.trans e2).fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      have heq : rawDStep (P, c, m) = rcbAddVec c2 (rpWRange P) re2 im2 := by
        unfold rawDStep; dsimp only; rw [hr1, hr2]
      rw [heq]
      exact ⟨((e1.trans e2).trans e3).mono hG le_rfl, by simp only [Polynomial.eval_X]; omega, hm3⟩)
  let E := encProd encRawParams encRawCB
  have hNR : PolyTM E (encList encNat) (fun p => rpNRange p.1) := PolyTM.comp (g := rpNRange) PolyTM.fst rpNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd hNR)) harr)

/-! ### 3.4 `rawBuildPK` -/

abbrev PKCtx := ((RawParams × ℕ) × List (List ℕ)) × List ℕ
def encPKCtx : PKCtx → List Bool :=
  encProd (encProd (encProd encRawParams encNat) (encList (encList encNat))) (encList encNat)

def rawPKStep (t : PKCtx × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1.1.1; let falseW := t.1.1.1.2; let dW := t.1.1.2; let oneW := t.1.2
  let c := t.2.1; let m := t.2.2
  let facW := (rpNRange P).map (fun q => if q == m then oneW else dW.getD q [])
  let r1 := rcbIntProd c (rpWRange P) (rpNRange P) facW
  rcbMulVec r1.1 (rpWRange P) r1.2 (rawKappaWires P falseW m)

def rawBuildPK (P : RawParams) (falseW : ℕ) (dW : List (List ℕ)) (c : RawCB) : RawCB × List (List ℕ) :=
  let r4 := rcbIntConst c (rpWRange P) 1
  rcbBuildVecArray rawPKStep (((P, falseW), dW), r4.2) r4.1 (rpNRange P)

lemma rawPKStep_polyTM :
    PolyTM (encProd encPKCtx (encProd encRawCB encNat)) (encProd encRawCB (encList encNat)) rawPKStep := by
  let E := encProd encPKCtx (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hfW : PolyTM E encNat (fun t => t.1.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hdW : PolyTM E (encList (encList encNat)) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have honeW : PolyTM E (encList encNat) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hNR : PolyTM E (encList encNat) (fun t => rpNRange t.1.1.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  let eFac := encProd (encProd (encList (encList encNat)) (encList encNat)) encNat
  have hFacItem : PolyTM (encProd eFac encNat) (encList encNat)
      (fun p => if p.2 == p.1.2 then p.1.1.2 else p.1.1.1.getD p.2 []) :=
    PolyTM.ite (PolyTM.comp₂ PolyTM.snd (PolyTM.snd_of PolyTM.fst) PolyTM.natBeq)
      (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))
      (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) PolyTM.snd (PolyTM.listGetD (splitEncList splitEncNat) []))
  have hFacMap := PolyTM.listMap (ea := eFac)
    (f := fun p q => if q == p.2 then p.1.2 else p.1.1.getD q []) splitEncNat hFacItem
  have hFac : PolyTM E (encList (encList encNat))
      (fun t => (rpNRange t.1.1.1.1).map (fun q => if q == t.2.2 then t.1.2 else t.1.1.2.getD q [])) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hdW honeW) hm) hNR) hFacMap
  have hr1 : PolyTM E (encProd encRawCB (encList encNat))
      (fun t => rcbIntProd t.2.1 (rpWRange t.1.1.1.1) (rpNRange t.1.1.1.1)
        ((rpNRange t.1.1.1.1).map (fun q => if q == t.2.2 then t.1.2 else t.1.1.2.getD q []))) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hWR hNR)) hFac) rcbIntProd_polyTM
  have hkap : PolyTM E (encList encNat) (fun t => rawKappaWires t.1.1.1.1 t.1.1.1.2 t.2.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hP hfW) hm) rawKappaWires_polyTM
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hWR) (PolyTM.pair (PolyTM.snd_of hr1) hkap)) rcbMulVec_polyTM

lemma rawBuildPK_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams encNat) (encList (encList encNat))) encRawCB)
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rawBuildPK p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have harr := rcbBuildVecArray_polyTM (eCtx := encPKCtx) rawPKStep_polyTM
    (Polynomial.C 40 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X * Polynomial.X +
      Polynomial.C 5 * Polynomial.X)
    Polynomial.X
    (fun ctx c m Wlen hW hwf => by
      rcases ctx with ⟨⟨⟨P, fW⟩, dW⟩, oneW⟩
      set M := (encPKCtx (((P, fW), dW), oneW)).length
      have hP_le : (encRawParams P).length ≤ M :=
        le_trans (left_le_encProd_length encRawParams _ (P, fW))
          (le_trans (left_le_encProd_length _ _ ((P, fW), dW)) (left_le_encProd_length _ _ (((P, fW), dW), oneW)))
      have hfW_le : (encNat fW).length ≤ M :=
        le_trans (right_le_encProd_length encRawParams _ (P, fW))
          (le_trans (left_le_encProd_length _ _ ((P, fW), dW)) (left_le_encProd_length _ _ (((P, fW), dW), oneW)))
      have hdW_le : (encList (encList encNat) dW).length ≤ M :=
        le_trans (right_le_encProd_length _ _ ((P, fW), dW)) (left_le_encProd_length _ _ (((P, fW), dW), oneW))
      have hone_le : (encList encNat oneW).length ≤ M := right_le_encProd_length _ _ (((P, fW), dW), oneW)
      obtain ⟨hN', _, _, _, _, _, hW', _, _, _, _⟩ := rp_range_lens_le P
      have hnm : natBitLen m ≤ (encNat m).length := natBitLen_le_encNat_length m
      set mulG := (rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)
      set prodG := (rpWRange P).length + (rpNRange P).length * mulG
      have hG : prodG + mulG ≤
          (Polynomial.C 40 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X * Polynomial.X +
            Polynomial.C 5 * Polynomial.X).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, prodG, mulG]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (rpNRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) ≤
            M * (M + M * (M * 28 + 2)) := Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M * 28 + 2) = 28 * (M * M) + 2 * M := by ring
        have hb : M * (M + M * (M * 28 + 2)) = 28 * (M * M * M) + 3 * (M * M) := by ring
        have hc : 40 * M * M * M = 40 * (M * M * M) := by ring
        have hd : 40 * M * M = 40 * (M * M) := by ring
        omega
      set facW := (rpNRange P).map (fun q => if q == m then oneW else dW.getD q [])
      have hfac_mem : ∀ k, ∀ w ∈ facW.getD k [], (encNat w).length ≤ Wlen := by
        intro k w hw
        by_cases hk : k < facW.length
        · rw [List.getD_eq_getElem _ _ hk] at hw
          have hk' : k < (rpNRange P).length := by simpa [facW] using hk
          have hget : facW[k] = if (rpNRange P)[k] == m then oneW else dW.getD (rpNRange P)[k] [] := by
            simp only [facW, List.getElem_map]
          rw [hget] at hw
          split_ifs at hw
          · have := encA_le_encList encNat hw; omega
          · have := encList_list_getD_mem_le dW (rpNRange P)[k] hw; omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
      dsimp only [prodG, mulG] at hG
      obtain ⟨e1, _, hm1⟩ := rcbIntProd_extLen c (rpWRange P) (rpNRange P) facW (by omega) hfac_mem
        (fun j hj => hwf j (le_trans (by omega) hG))
      rcases hr1 : rcbIntProd c (rpWRange P) (rpNRange P) facW with ⟨c1, prodW⟩
      rw [hr1] at e1 hm1; dsimp only at e1 hm1
      have hkap_mem : ∀ w ∈ rawKappaWires P fW m, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawKappaWires_mem_le P fW m hw; omega
      obtain ⟨e2, hl2, hm2⟩ := rcbMulVec_extLen c1 (rpWRange P) prodW (rawKappaWires P fW m) (by omega) hm1
        (fun i _ => encList_getD_le_of_mem hkap_mem (by omega) i)
        (e1.fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      have heq : rawPKStep ((((P, fW), dW), oneW), c, m) = rcbMulVec c1 (rpWRange P) prodW (rawKappaWires P fW m) := by
        unfold rawPKStep; dsimp only; rw [hr1]
      rw [heq]
      exact ⟨(e1.trans e2).mono hG le_rfl, by simp only [Polynomial.eval_X]; omega, hm2⟩)
  let E := encProd (encProd (encProd encRawParams encNat) (encList (encList encNat))) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hWR : PolyTM E (encList encNat) (fun p => rpWRange p.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hNR : PolyTM E (encList encNat) (fun p => rpNRange p.1.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  have hr4 := PolyTM.comp (PolyTM.pair (PolyTM.pair PolyTM.snd hWR) (PolyTM.const E encInt (1 : ℤ))) rcbIntConst_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨⟨⟨P, fW⟩, dW⟩, c⟩; rfl)
    (PolyTM.comp
      (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of hr4)) (PolyTM.pair (PolyTM.fst_of hr4) hNR))
      harr)

/-! ### 3.5 `rawBuildWeak` -/

abbrev WeakCtx := ((RawParams × List (List (List ℕ))) × (List (List (List ℕ)) × List (List (List ℕ)))) × List (List ℕ)
def encWeakCtx : WeakCtx → List Bool :=
  encProd
    (encProd (encProd encRawParams (encList (encList (encList encNat))))
      (encProd (encList (encList (encList encNat))) (encList (encList (encList encNat)))))
    (encList (encList encNat))

def rawWeakStepA (t : (WeakCtx × ℕ) × RawCB × ℕ) : RawCB × List ℕ × List ℕ :=
  let P := t.1.1.1.1.1; let aW := t.1.1.1.1.2; let bW := t.1.1.1.2.1; let rW := t.1.1.1.2.2
  let ℓ := t.1.2; let c := t.2.1; let m := t.2.2
  let r1 := rcbMulVec c (rpWRange P) (rawDeltaWires P) ((bW.getD ℓ []).getD m [])
  let r2 := rcbIntDot r1.1 (rpWRange P) (rpDRange P) (aW.getD ℓ []) (rW.map (fun row => row.getD m []))
  (r2.1, r2.2, r1.2)

def rawWeakStepB (P : RawParams) (pkW : List (List ℕ)) (m : ℕ) (c2 : RawCB) (arW dBW : List ℕ) : RawCB × List ℕ :=
  let r3 := rcbIntSub c2 (rpWRange P) arW dBW
  let r4 := rawMulSgnDelta P r3.1 r3.2
  rcbMulVec r4.1 (rpWRange P) r4.2 (pkW.getD m [])

def rawWeakStep (t : (WeakCtx × ℕ) × RawCB × ℕ) : RawCB × List ℕ :=
  let resA := rawWeakStepA t
  rawWeakStepB t.1.1.1.1.1 t.1.1.2 t.2.2 resA.1 resA.2.1 resA.2.2

def rawBuildWeak (P : RawParams) (aW bW rW : List (List (List ℕ))) (pkW : List (List ℕ)) (c : RawCB) :
    RawCB × List (List (List ℕ)) :=
  rcbBuildIntMat rawWeakStep (((P, aW), (bW, rW)), pkW) c (rpKRange P) (rpNRange P)

lemma rawWeakStepA_polyTM :
    PolyTM (encProd (encProd encWeakCtx encNat) (encProd encRawCB encNat))
      (encProd encRawCB (encProd (encList encNat) (encList encNat))) rawWeakStepA := by
  let E := encProd (encProd encWeakCtx encNat) (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
  have haW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.1.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
  have hbW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
  have hrW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
  have hℓ : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hDR : PolyTM E (encList encNat) (fun t => rpDRange t.1.1.1.1.1) := PolyTM.comp (g := rpDRange) hP rpDRange_polyTM
  have hDel : PolyTM E (encList encNat) (fun t => rawDeltaWires t.1.1.1.1.1) :=
    PolyTM.comp (g := rawDeltaWires) hP rawDeltaWires_polyTM
  have hbRow := PolyTM.comp₂ hbW hℓ (PolyTM.listGetD (splitEncList (splitEncList splitEncNat)) [])
  have hbEntry := PolyTM.comp₂ hbRow hm (PolyTM.listGetD (splitEncList splitEncNat) [])
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hWR) (PolyTM.pair hDel hbEntry)) rcbMulVec_polyTM
  have haRow := PolyTM.comp₂ haW hℓ (PolyTM.listGetD (splitEncList (splitEncList splitEncNat)) [])
  have hrCol := PolyTM.comp₂ hrW hm matCol_polyTM
  have hr2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair hWR hDR)) (PolyTM.pair haRow hrCol))
    rcbIntDot_polyTM
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨⟨⟨⟨P, aW⟩, bW, rW⟩, pkW⟩, ℓ⟩, c, m⟩; rfl)
    (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr1)))

lemma rawWeakStepB_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams (encList (encList encNat))) encNat)
        (encProd encRawCB (encProd (encList encNat) (encList encNat))))
      (encProd encRawCB (encList encNat))
      (fun t => rawWeakStepB t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2.1 t.2.2.2) := by
  let E := encProd (encProd (encProd encRawParams (encList (encList encNat))) encNat)
    (encProd encRawCB (encProd (encList encNat) (encList encNat)))
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hpkW : PolyTM E (encList (encList encNat)) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hm : PolyTM E encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc2 : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have harW : PolyTM E (encList encNat) (fun t => t.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hdBW : PolyTM E (encList encNat) (fun t => t.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hr3 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc2 hWR) (PolyTM.pair harW hdBW)) rcbIntSub_polyTM
  have hr4 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.fst_of hr3)) (PolyTM.snd_of hr3)) rawMulSgnDelta_polyTM
  have hpk := PolyTM.comp₂ hpkW hm (PolyTM.listGetD (splitEncList splitEncNat) [])
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨⟨P, pkW⟩, m⟩, c2, arW, dBW⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) hWR) (PolyTM.pair (PolyTM.snd_of hr4) hpk)) rcbMulVec_polyTM)

lemma rawWeakStep_polyTM :
    PolyTM (encProd (encProd encWeakCtx encNat) (encProd encRawCB encNat))
      (encProd encRawCB (encList encNat)) rawWeakStep := by
  let E := encProd (encProd encWeakCtx encNat) (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
  have hpkW : PolyTM E (encList (encList encNat)) (fun t => t.1.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hP hpkW) hm) rawWeakStepA_polyTM) rawWeakStepB_polyTM)

lemma rawBuildWeak_polyTM :
    PolyTM (encProd encWeakCtx encRawCB) (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rawBuildWeak p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
  have hmat := rcbBuildIntMat_polyTM (eCtx := encWeakCtx) rawWeakStep_polyTM
    (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 100 * Polynomial.X * Polynomial.X +
      Polynomial.C 100 * Polynomial.X + Polynomial.C 10)
    Polynomial.X
    (fun ctx ℓ c m Wlen hW hwf => by
      rcases ctx with ⟨⟨⟨P, aW⟩, bW, rW⟩, pkW⟩
      set M := (encWeakCtx (((P, aW), (bW, rW)), pkW)).length
      have hP_le : (encRawParams P).length ≤ M :=
        le_trans (left_le_encProd_length encRawParams _ (P, aW))
          (le_trans (left_le_encProd_length _ _ ((P, aW), (bW, rW)))
            (left_le_encProd_length _ _ (((P, aW), (bW, rW)), pkW)))
      have haW_le : (encList (encList (encList encNat)) aW).length ≤ M :=
        le_trans (right_le_encProd_length encRawParams _ (P, aW))
          (le_trans (left_le_encProd_length _ _ ((P, aW), (bW, rW)))
            (left_le_encProd_length _ _ (((P, aW), (bW, rW)), pkW)))
      have hbW_le : (encList (encList (encList encNat)) bW).length ≤ M :=
        le_trans (left_le_encProd_length _ _ (bW, rW))
          (le_trans (right_le_encProd_length _ _ ((P, aW), (bW, rW)))
            (left_le_encProd_length _ _ (((P, aW), (bW, rW)), pkW)))
      have hrW_le : (encList (encList (encList encNat)) rW).length ≤ M :=
        le_trans (right_le_encProd_length _ _ (bW, rW))
          (le_trans (right_le_encProd_length _ _ ((P, aW), (bW, rW)))
            (left_le_encProd_length _ _ (((P, aW), (bW, rW)), pkW)))
      have hpk_le : (encList (encList encNat) pkW).length ≤ M :=
        right_le_encProd_length _ _ (((P, aW), (bW, rW)), pkW)
      obtain ⟨_, _, _, _, hD', _, hW', _, _, _, _⟩ := rp_range_lens_le P
      set mulG := (rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)
      set dotG := (rpDRange P).length * mulG + ((rpWRange P).length + (rpDRange P).length * ((rpWRange P).length * 20 + 1))
      set subG := (rpWRange P).length * 42 + 2
      set sgnG := (rpWRange P).length * 22 + 1 + (rpWRange P).length * 7
      have hG : mulG + dotG + subG + sgnG + mulG ≤
          (Polynomial.C 50 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 100 * Polynomial.X * Polynomial.X +
            Polynomial.C 100 * Polynomial.X + Polynomial.C 10).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          mulG, dotG, subG, sgnG]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (rpDRange P).length * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) ≤
            M * (M + M * (M * 28 + 2)) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (rpDRange P).length * ((rpWRange P).length * 20 + 1) ≤ M * (M * 20 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M * 28 + 2) = 28 * (M * M) + 2 * M := by ring
        have hb : M * (M + M * (M * 28 + 2)) = 28 * (M * M * M) + 3 * (M * M) := by ring
        have hc : M * (M * 20 + 1) = 20 * (M * M) + M := by ring
        have hd : 50 * M * M * M = 50 * (M * M * M) := by ring
        have he : 100 * M * M = 100 * (M * M) := by ring
        omega
      dsimp only [mulG, dotG, subG, sgnG] at hG
      have hDel_mem : ∀ w ∈ rawDeltaWires P, (encNat w).length ≤ Wlen := fun w hw => by
        have := rawDeltaWires_mem_le P hw; omega
      have hb_mem : ∀ w ∈ (bW.getD ℓ []).getD m [], (encNat w).length ≤ Wlen := fun w hw => by
        have := encList_list_list_getD_mem_le bW ℓ m hw; omega
      obtain ⟨e1, _, hm1⟩ := rcbMulVec_extLen c (rpWRange P) (rawDeltaWires P) ((bW.getD ℓ []).getD m []) (by omega)
        hDel_mem (fun i _ => encList_getD_le_of_mem hb_mem (by omega) i)
        (fun j hj => hwf j (le_trans (by omega) hG))
      rcases hr1 : rcbMulVec c (rpWRange P) (rawDeltaWires P) ((bW.getD ℓ []).getD m []) with ⟨c1, dBW⟩
      rw [hr1] at e1 hm1; dsimp only at e1 hm1
      obtain ⟨e2, _, hm2⟩ := rcbIntDot_extLen c1 (rpWRange P) (rpDRange P) (aW.getD ℓ [])
        (rW.map (fun row => row.getD m [])) (by omega)
        (fun k w hw => by have := encList_list_list_getD_mem_le aW ℓ k hw; omega)
        (fun k w hw => le_trans (matCol_mem_le rW m hrW_le k w hw) (by omega))
        (e1.fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      rcases hr2 : rcbIntDot c1 (rpWRange P) (rpDRange P) (aW.getD ℓ []) (rW.map (fun row => row.getD m [])) with ⟨c2, arW⟩
      rw [hr2] at e2 hm2; dsimp only at e2 hm2
      obtain ⟨e3, _, hm3⟩ := rcbIntSub_extLen c2 (rpWRange P) arW dBW (by omega)
        (fun i _ => encList_getD_le_of_mem hm2 (by omega) i)
        (fun i _ => encList_getD_le_of_mem hm1 (by omega) i)
        ((e1.trans e2).fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      rcases hr3 : rcbIntSub c2 (rpWRange P) arW dBW with ⟨c3, nwW⟩
      rw [hr3] at e3 hm3; dsimp only at e3 hm3
      obtain ⟨e4, _, hm4⟩ := rawMulSgnDelta_extLen P c3 nwW (by omega) hm3
        (((e1.trans e2).trans e3).fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      rcases hr4 : rawMulSgnDelta P c3 nwW with ⟨c4, snwW⟩
      rw [hr4] at e4 hm4; dsimp only at e4 hm4
      have hpk_mem : ∀ w ∈ pkW.getD m [], (encNat w).length ≤ Wlen := fun w hw => by
        have := encList_list_getD_mem_le pkW m hw; omega
      obtain ⟨e5, hl5, hm5⟩ := rcbMulVec_extLen c4 (rpWRange P) snwW (pkW.getD m []) (by omega) hm4
        (fun i _ => encList_getD_le_of_mem hpk_mem (by omega) i)
        ((((e1.trans e2).trans e3).trans e4).fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      have heq : rawWeakStep (((((P, aW), (bW, rW)), pkW), ℓ), c, m) = rcbMulVec c4 (rpWRange P) snwW (pkW.getD m []) := by
        unfold rawWeakStep rawWeakStepA rawWeakStepB; dsimp only; rw [hr1, hr2, hr3, hr4]
      rw [heq]
      exact ⟨((((e1.trans e2).trans e3).trans e4).trans e5).mono hG le_rfl, by simp only [Polynomial.eval_X]; omega, hm5⟩)
  let E := encProd encWeakCtx encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hKR : PolyTM E (encList encNat) (fun p => rpKRange p.1.1.1.1) := PolyTM.comp (g := rpKRange) hP rpKRange_polyTM
  have hNR : PolyTM E (encList encNat) (fun p => rpNRange p.1.1.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair PolyTM.fst hNR) (PolyTM.pair PolyTM.snd hKR)) hmat)

/-! ### 3.6 `rawBuildStrict` -/

abbrev StrictCtx := (RawParams × List (List (List ℕ))) × List (List ℕ)
def encStrictCtx : StrictCtx → List Bool :=
  encProd (encProd encRawParams (encList (encList (encList encNat)))) (encList (encList encNat))

def rawStrictStep (t : StrictCtx × RawCB × ℕ) : RawCB × List ℕ :=
  let P := t.1.1.1; let rW := t.1.1.2; let pkW := t.1.2; let c := t.2.1; let m := t.2.2
  let r1 := rawMulSgnDelta P c ((rW.getD (2 * rpN P - 2) []).getD m [])
  rcbMulVec r1.1 (rpWRange P) r1.2 (pkW.getD m [])

def rawBuildStrict (P : RawParams) (rW : List (List (List ℕ))) (pkW : List (List ℕ)) (c : RawCB) :
    RawCB × List (List ℕ) :=
  rcbBuildVecArray rawStrictStep ((P, rW), pkW) c (rpNRange P)

lemma rawStrictStep_polyTM :
    PolyTM (encProd encStrictCtx (encProd encRawCB encNat)) (encProd encRawCB (encList encNat)) rawStrictStep := by
  let E := encProd encStrictCtx (encProd encRawCB encNat)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hrW : PolyTM E (encList (encList (encList encNat))) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hpkW : PolyTM E (encList (encList encNat)) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hm : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hWR : PolyTM E (encList encNat) (fun t => rpWRange t.1.1.1) := PolyTM.comp (g := rpWRange) hP rpWRange_polyTM
  have hN : PolyTM E encNat (fun t => rpN t.1.1.1) := PolyTM.comp (g := rpN) hP rpN_polyTM
  have hlastK := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const E encNat 2) hN PolyTM.natMul)
    (PolyTM.const E encNat 2) PolyTM.natSub
  have hrRow := PolyTM.comp₂ hrW hlastK (PolyTM.listGetD (splitEncList (splitEncList splitEncNat)) [])
  have hrEntry := PolyTM.comp₂ hrRow hm (PolyTM.listGetD (splitEncList splitEncNat) [])
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hc) hrEntry) rawMulSgnDelta_polyTM
  have hpk := PolyTM.comp₂ hpkW hm (PolyTM.listGetD (splitEncList splitEncNat) [])
  exact PolyTM.of_eq (fun t => by rcases t with ⟨⟨⟨P, rW⟩, pkW⟩, c, m⟩; rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) hWR) (PolyTM.pair (PolyTM.snd_of hr1) hpk)) rcbMulVec_polyTM)

lemma rawBuildStrict_polyTM :
    PolyTM (encProd encStrictCtx encRawCB) (encProd encRawCB (encList (encList encNat)))
      (fun p => rawBuildStrict p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have harr := rcbBuildVecArray_polyTM (eCtx := encStrictCtx) rawStrictStep_polyTM
    (Polynomial.C 35 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 2)
    Polynomial.X
    (fun ctx c m Wlen hW hwf => by
      rcases ctx with ⟨⟨P, rW⟩, pkW⟩
      set M := (encStrictCtx ((P, rW), pkW)).length
      have hP_le : (encRawParams P).length ≤ M :=
        le_trans (left_le_encProd_length encRawParams _ (P, rW)) (left_le_encProd_length _ _ ((P, rW), pkW))
      have hrW_le : (encList (encList (encList encNat)) rW).length ≤ M :=
        le_trans (right_le_encProd_length encRawParams _ (P, rW)) (left_le_encProd_length _ _ ((P, rW), pkW))
      have hpk_le : (encList (encList encNat) pkW).length ≤ M := right_le_encProd_length _ _ ((P, rW), pkW)
      obtain ⟨_, _, _, _, _, _, hW', _, _, _, _⟩ := rp_range_lens_le P
      set sgnG := (rpWRange P).length * 22 + 1 + (rpWRange P).length * 7
      set mulG := (rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)
      have hG : sgnG + mulG ≤
          (Polynomial.C 35 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 2).eval M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sgnG, mulG]
        have h1 : (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ M * (M * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha : M * (M * 28 + 2) = 28 * (M * M) + 2 * M := by ring
        have hb : 35 * M * M = 35 * (M * M) := by ring
        omega
      obtain ⟨e1, _, hm1⟩ := rawMulSgnDelta_extLen P c ((rW.getD (2 * rpN P - 2) []).getD m []) (by omega)
        (fun w hw => by have := encList_list_list_getD_mem_le rW (2 * rpN P - 2) m hw; omega)
        (fun j hj => hwf j (le_trans (by omega) hG))
      rcases hr1 : rawMulSgnDelta P c ((rW.getD (2 * rpN P - 2) []).getD m []) with ⟨c1, srW⟩
      rw [hr1] at e1 hm1; dsimp only at e1 hm1
      have hpk_mem : ∀ w ∈ pkW.getD m [], (encNat w).length ≤ Wlen := fun w hw => by
        have := encList_list_getD_mem_le pkW m hw; omega
      obtain ⟨e2, hl2, hm2⟩ := rcbMulVec_extLen c1 (rpWRange P) srW (pkW.getD m []) (by omega) hm1
        (fun i _ => encList_getD_le_of_mem hpk_mem (by omega) i)
        (e1.fresh_shift (fun j hj => hwf j (le_trans (by omega) hG)))
      have heq : rawStrictStep (((P, rW), pkW), c, m) = rcbMulVec c1 (rpWRange P) srW (pkW.getD m []) := by
        unfold rawStrictStep; dsimp only; rw [hr1]
      rw [heq]
      exact ⟨(e1.trans e2).mono hG le_rfl, by simp only [Polynomial.eval_X]; omega, hm2⟩)
  let E := encProd encStrictCtx encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hNR : PolyTM E (encList encNat) (fun p => rpNRange p.1.1.1) := PolyTM.comp (g := rpNRange) hP rpNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd hNR)) harr)

/-! ## Section 4: `rawBuildOutputs` (`_polyTM`, `_ofCB`) -/

def rawBuildOutputsA (P : RawParams) (falseW : ℕ) (bW : List (List (List ℕ))) (c : RawCB) :
    RawCB × List (List (List ℕ)) × List (List ℕ) :=
  let r1 := rawBuildBI P bW c
  let r2 := rawBuildR P r1.2 r1.1
  let r3 := rawBuildD P r2.1
  let r5 := rawBuildPK P falseW r3.2 r3.1
  (r5.1, r2.2, r5.2)

def rawBuildOutputs (P : RawParams) (falseW : ℕ) (aW bW : List (List (List ℕ))) (c : RawCB) :
    RawCB × List (List (List ℕ)) × List (List ℕ) :=
  let resA := rawBuildOutputsA P falseW bW c
  let r6 := rawBuildWeak P aW bW resA.2.1 resA.2.2 resA.1
  let r7 := rawBuildStrict P resA.2.1 resA.2.2 r6.1
  (r7.1, r6.2, r7.2)

lemma rawBuildOutputsA_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams encNat) (encList (encList (encList encNat)))) encRawCB)
      (encProd encRawCB (encProd (encList (encList (encList encNat))) (encList (encList encNat))))
      (fun p => rawBuildOutputsA p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let E := encProd (encProd (encProd encRawParams encNat) (encList (encList (encList encNat)))) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hfW : PolyTM E encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hbW : PolyTM E (encList (encList (encList encNat))) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB Prod.snd := PolyTM.snd
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hbW) hc) rawBuildBI_polyTM
  have hr2 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.snd_of hr1)) (PolyTM.fst_of hr1)) rawBuildR_polyTM
  have hr3 := PolyTM.comp (PolyTM.pair hP (PolyTM.fst_of hr2)) rawBuildD_polyTM
  have hr5 := PolyTM.comp
    (PolyTM.pair (PolyTM.pair (PolyTM.pair hP hfW) (PolyTM.snd_of hr3)) (PolyTM.fst_of hr3))
    rawBuildPK_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨⟨⟨P, fW⟩, bW⟩, c⟩; rfl)
    (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr5)))

lemma rawBuildOutputs_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams encNat)
        (encProd (encList (encList (encList encNat))) (encList (encList (encList encNat))))) encRawCB)
      (encProd encRawCB (encProd (encList (encList (encList encNat))) (encList (encList encNat))))
      (fun p => rawBuildOutputs p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let E := encProd (encProd (encProd encRawParams encNat)
      (encProd (encList (encList (encList encNat))) (encList (encList (encList encNat))))) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hfW : PolyTM E encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have haW : PolyTM E (encList (encList (encList encNat))) (fun p => p.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hbW : PolyTM E (encList (encList (encList encNat))) (fun p => p.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc : PolyTM E encRawCB Prod.snd := PolyTM.snd
  have hresA := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hP hfW) hbW) hc) rawBuildOutputsA_polyTM
  have hr6 := PolyTM.comp
    (PolyTM.pair
      (PolyTM.pair (PolyTM.pair (PolyTM.pair hP haW) (PolyTM.pair hbW (PolyTM.fst_of (PolyTM.snd_of hresA))))
        (PolyTM.snd_of (PolyTM.snd_of hresA)))
      (PolyTM.fst_of hresA))
    rawBuildWeak_polyTM
  have hr7 := PolyTM.comp
    (PolyTM.pair
      (PolyTM.pair (PolyTM.pair hP (PolyTM.fst_of (PolyTM.snd_of hresA))) (PolyTM.snd_of (PolyTM.snd_of hresA)))
      (PolyTM.fst_of hr6))
    rawBuildStrict_polyTM
  exact PolyTM.of_eq (fun p => by rcases p with ⟨⟨⟨P, fW⟩, aW, bW⟩, c⟩; rfl)
    (PolyTM.pair (PolyTM.fst_of hr7) (PolyTM.pair (PolyTM.snd_of hr6) (PolyTM.snd_of hr7)))

private lemma rawBuildBI_ofCB (inst : NormalizedConnInstance) {cb0 : CircuitBuilder (PolyWit.witnessLen inst)}
    (ab : PolyWit.ABResult inst cb0) (cb : CircuitBuilder (PolyWit.witnessLen inst))
    (hec : ab.cb'.Extends cb)
    (f : (r : Fin (PolyWit.dDim inst)) → (m : Fin inst.n) → (c' : CircuitBuilder (PolyWit.witnessLen inst)) →
      cb.Extends c' → CircuitBuilder.SIntVec c' (WOf inst) (PolyWit.KRows inst * (10 * PolyWit.wK inst + 7 * WOf inst + 1))
        (PolyWit.specBI inst · r m))
    (hf : ∀ r m c' hc',
      let s := c'.sSelectVec (WOf inst) (PolyWit.wK inst) (PolyWit.KRows inst)
        (by unfold PolyWit.KRows polytopeNumRows; omega)
        (PolyWit.sliceWires (PolyWit.offRows inst + r.1 * PolyWit.wK inst) (PolyWit.wK inst))
        (PolyWit.rowWires_lt inst c' r) (sidx := fun w => PolyWit.decRow inst w r)
        (fun w => PolyWit.eval_sliceWires c' _ _ _ w)
        (le_of_lt (nat_lt_two_pow_natBitLen (PolyWit.KRows inst)))
        (fun ℓ => ab.bW ℓ m) (fun ℓ b => Nat.lt_of_lt_of_le (ab.ltB ℓ m b) (hec.trans hc').1)
        (svals := fun ℓ w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specBint inst w ℓ m))
        (fun ℓ w => by rw [CircuitBuilder.eval_vec_ext (hec.trans hc') (ab.bW ℓ m) (ab.ltB ℓ m) w, ab.corB ℓ m w])
      (f r m c' hc').cb' = s.cb' ∧ (f r m c' hc').wires = s.wires) :
    let res := PolyWit.sBuildIntMat cb (PolyWit.dDim inst) inst.n (WOf inst)
      (PolyWit.KRows inst * (10 * PolyWit.wK inst + 7 * WOf inst + 1)) (fun r m w => PolyWit.specBI inst w r m) f
    rawBuildBI (buildRawParams (normConnToRaw inst)) (vec3ToList ab.bW) (ofCB cb) =
      (ofCB res.cb', vec3ToList res.wires) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hNR, _, _, _, hDR, hKR, hWR, _, _, hWKR, _⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildBI
  rw [show rpDRange P = List.range (PolyWit.dDim inst) from hDR, show rpNRange P = List.range inst.n from hNR]
  exact rcbBuildIntMat_ofCB rawBIStep (P, vec3ToList ab.bW) cb
    (PolyWit.dDim inst) inst.n (WOf inst) _ _ f
    (fun r m c' hc' => by
      dsimp only [rawBIStep]
      rw [show rpWRange P = List.range (WOf inst) from hWR,
        show rpWKRange P = List.range (PolyWit.wK inst) from hWKR,
        show rpKRange P = List.range (PolyWit.KRows inst) from hKR,
        rawRowWires_eq inst r, vec3ToList_col ab.bW m]
      obtain ⟨hcb', hws⟩ := hf r m c' hc'
      rw [hcb', hws]
      exact rcbSelectVec_ofCB c' (WOf inst) (PolyWit.wK inst) (PolyWit.KRows inst) _ _ _ _ _ _ _ _)

private lemma rawBuildR_ofCB (inst : NormalizedConnInstance) (c1 : CircuitBuilder (PolyWit.witnessLen inst))
    (biW : Fin (PolyWit.dDim inst) → Fin inst.n → Fin (WOf inst) → ℕ)
    (ltBI : ∀ r m b, biW r m b < c1.numWires)
    (corBI : ∀ r m w, CircuitBuilder.natVal (fun b => c1.eval w (biW r m b) (ltBI r m b)) =
      CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specBI inst w r m) % 2 ^ WOf inst) :
    let res := PolyWit.sBuildIntMat c1 (PolyWit.dDim inst) inst.n (WOf inst) (PolyWit.dotB (PolyWit.dDim inst) (WOf inst))
      (fun k m w => PolyWit.specR inst w k m)
      (fun k m c' hc' =>
        PolyWit.sIntDot c' (PolyWit.dDim inst) (WOf inst) (fun r => PolyWit.xWires inst k r) (fun r => biW r m)
          (fun r b => PolyWit.xWires_lt inst c' k r b)
          (fun r b => Nat.lt_of_lt_of_le (ltBI r m b) hc'.1)
          (sa := fun r w => PolyWit.decX inst w k r) (sb := fun r w => PolyWit.specBI inst w r m)
          (fun r w => PolyWit.eval_xWires inst c' k r w)
          (fun r w => by rw [CircuitBuilder.eval_vec_ext hc' (biW r m) (ltBI r m) w, corBI r m w]))
    rawBuildR (buildRawParams (normConnToRaw inst)) (vec3ToList biW) (ofCB c1) =
      (ofCB res.cb', vec3ToList res.wires) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hNR, _, _, _, hDR, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildR
  rw [show rpDRange P = List.range (PolyWit.dDim inst) from hDR, show rpNRange P = List.range inst.n from hNR]
  exact rcbBuildIntMat_ofCB rawRStep (P, vec3ToList biW) c1
    (PolyWit.dDim inst) inst.n (WOf inst) _ _ _
    (fun k m c' hc' => by
      dsimp only [rawRStep]
      rw [show rpWRange P = List.range (WOf inst) from hWR,
        show rpDRange P = List.range (PolyWit.dDim inst) from hDR, vec3ToList_col biW m]
      have hxRow : (List.range (PolyWit.dDim inst)).map (fun r => rawXWires P k.1 r) =
          vec2ToList (fun r : Fin (PolyWit.dDim inst) => PolyWit.xWires inst k r) := by
        unfold vec2ToList
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.length_map, List.length_range] at hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
          exact rawXWires_eq inst k ⟨i, hi⟩
      rw [hxRow]
      exact rcbIntDot_ofCB c' (PolyWit.dDim inst) (WOf inst) (fun r => PolyWit.xWires inst k r)
        (fun r => biW r m) _ _ _ _)

private lemma rawBuildD_ofCB (inst : NormalizedConnInstance) (c2 : CircuitBuilder (PolyWit.witnessLen inst))
    (f : (m : Fin inst.n) → (c' : CircuitBuilder (PolyWit.witnessLen inst)) → c2.Extends c' →
      CircuitBuilder.SVec c' (WOf inst) (2 * PolyWit.mulB (WOf inst) + PolyWit.addB (WOf inst))
        (fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specD inst w m)))
    (hf : ∀ m c' hc',
      rawDStep (buildRawParams (normConnToRaw inst), ofCB c', m.1) =
        (ofCB (f m c' hc').cb', vecToList (f m c' hc').wires)) :
    let res := c2.sBuildVecArray inst.n (WOf inst) (2 * PolyWit.mulB (WOf inst) + PolyWit.addB (WOf inst))
      (fun m w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specD inst w m)) f
    rawBuildD (buildRawParams (normConnToRaw inst)) (ofCB c2) = (ofCB res.cb', vec2ToList res.wires) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hNR, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildD
  rw [show rpNRange P = List.range inst.n from hNR]
  exact rcbBuildVecArray_ofCB rawDStep P c2 inst.n (WOf inst) _ _ f hf

lemma rawBuildOutputs_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    {cb0 : CircuitBuilder (PolyWit.witnessLen inst)}
    (ab : PolyWit.ABResult inst cb0) (cb : CircuitBuilder (PolyWit.witnessLen inst))
    (hbt : bt.cb.Extends cb) (hec : ab.cb'.Extends cb) :
    let r := PolyWit.buildOutputs inst bt ab cb hbt hec
    rawBuildOutputs (buildRawParams (normConnToRaw inst)) bt.falseW (vec3ToList ab.aW) (vec3ToList ab.bW) (ofCB cb) =
      (ofCB r.cb', vec3ToList r.weakW, vec2ToList r.strictW) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hNR, _, _, _, hDR, hKR, hWR, _, _, hWKR, _⟩ := buildRawParams_ranges_eq inst
  have hNRP : rpNRange P = List.range inst.n := hNR
  have hDRP : rpDRange P = List.range (PolyWit.dDim inst) := hDR
  have hKRP : rpKRange P = List.range (PolyWit.KRows inst) := hKR
  have hWRP : rpWRange P = List.range (WOf inst) := hWR
  have hNP : rpN P = inst.n := (buildRawParams_eq_dims inst).1
  unfold rawBuildOutputs rawBuildOutputsA PolyWit.buildOutputs
  dsimp (config := { iota := false }) only
  -- 1. BI
  split
  rename_i c1 biW e1 ltBI corBI sz1 h_bi
  have hBI : rawBuildBI P (vec3ToList ab.bW) (ofCB cb) = (ofCB c1, vec3ToList biW) := by
    have h := congrArg (fun x => (ofCB x.cb', vec3ToList x.wires)) h_bi
    dsimp only at h; rw [← h]
    exact rawBuildBI_ofCB inst ab cb hec _ (fun r m c' hc' => by
      dsimp (config := { iota := false }) only
      rcases c'.sSelectVec (WOf inst) (PolyWit.wK inst) (PolyWit.KRows inst)
        (by unfold PolyWit.KRows polytopeNumRows; omega)
        (PolyWit.sliceWires (PolyWit.offRows inst + r.1 * PolyWit.wK inst) (PolyWit.wK inst))
        (PolyWit.rowWires_lt inst c' r) (sidx := fun w => PolyWit.decRow inst w r)
        (fun w => PolyWit.eval_sliceWires c' _ _ _ w)
        (le_of_lt (nat_lt_two_pow_natBitLen (PolyWit.KRows inst)))
        (fun ℓ => ab.bW ℓ m) (fun ℓ b => Nat.lt_of_lt_of_le (ab.ltB ℓ m b) (hec.trans hc').1)
        (svals := fun ℓ w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.specBint inst w ℓ m))
        (fun ℓ w => by rw [CircuitBuilder.eval_vec_ext (hec.trans hc') (ab.bW ℓ m) (ab.ltB ℓ m) w, ab.corB ℓ m w]) with
        ⟨_, _, _, _, _, _⟩
      exact ⟨rfl, rfl⟩)
  rw [hBI]; dsimp (config := { iota := false }) only
  -- 2. R
  split
  rename_i c2 rW e2 ltR corR sz2 h_r
  have hR : rawBuildR P (vec3ToList biW) (ofCB c1) = (ofCB c2, vec3ToList rW) := by
    have h := congrArg (fun x => (ofCB x.cb', vec3ToList x.wires)) h_r
    dsimp only at h; rw [← h]
    exact rawBuildR_ofCB inst c1 biW ltBI corBI
  rw [hR]; dsimp (config := { iota := false }) only
  -- 3. D
  split
  rename_i c3 dW e3 ltD corD sz3 h_d
  have hD : rawBuildD P (ofCB c2) = (ofCB c3, vec2ToList dW) := by
    have h := congrArg (fun x => (ofCB x.cb', vec2ToList x.wires)) h_d
    dsimp (config := { iota := false }) only at h
    rw [← h]
    apply rawBuildD_ofCB inst c2
    intro m c' _
    dsimp (config := { iota := false }) only [rawDStep]
    rw [show rpWRange (buildRawParams (normConnToRaw inst)) = List.range (WOf inst) from hWR,
      rawZReWires_eq inst m, rawZImWires_eq inst m]
    split
    rename_i c'1 re2 e'1 ltRe2 corRe2 sz'1 h_re2
    have h1 := rcbSIntMul_ofCB c' (WOf inst) (PolyWit.zReWires inst m) (PolyWit.zReWires inst m)
      (PolyWit.zReWires_lt inst c' m) (PolyWit.zReWires_lt inst c' m)
      (sa := fun w => (PolyWit.decZ inst w m).re) (sb := fun w => (PolyWit.decZ inst w m).re)
      (PolyWit.eval_zReWires inst c' m) (PolyWit.eval_zReWires inst c' m)
    dsimp only at h1; rw [h_re2] at h1; dsimp only at h1
    rw [h1]; dsimp (config := { iota := false }) only
    split
    rename_i c'2 im2 e'2 ltIm2 corIm2 sz'2 h_im2
    have h2 := rcbSIntMul_ofCB c'1 (WOf inst) (PolyWit.zImWires inst m) (PolyWit.zImWires inst m)
      (PolyWit.zImWires_lt inst c'1 m) (PolyWit.zImWires_lt inst c'1 m)
      (sa := fun w => (PolyWit.decZ inst w m).im) (sb := fun w => (PolyWit.decZ inst w m).im)
      (PolyWit.eval_zImWires inst c'1 m) (PolyWit.eval_zImWires inst c'1 m)
    dsimp only at h2; rw [h_im2] at h2; dsimp only at h2
    rw [h2]; dsimp (config := { iota := false }) only
    split
    rename_i c'3 dW_ e'3 ltD_ corD_ sz'3 h_add
    have h3 := rcbSIntAdd_ofCB c'2 (WOf inst) re2 im2
      (fun b => Nat.lt_of_lt_of_le (ltRe2 b) e'2.1) ltIm2
      (sa := fun w => (PolyWit.decZ inst w m).re * (PolyWit.decZ inst w m).re)
      (sb := fun w => (PolyWit.decZ inst w m).im * (PolyWit.decZ inst w m).im)
      (fun w => by rw [CircuitBuilder.eval_vec_ext e'2 re2 ltRe2 w, corRe2 w]) corIm2
    dsimp only at h3; rw [h_add] at h3; exact h3
  rw [hD]; dsimp (config := { iota := false }) only
  -- 4 & 5. oneW & PK
  unfold rawBuildPK
  dsimp (config := { iota := false }) only
  split
  rename_i c4 oneW e4 ltOne corOne sz4 h_one
  have hone : rcbIntConst (ofCB c3) (rpWRange P) 1 = (ofCB c4, vecToList oneW) := by
    rw [hWRP]
    have h := congrArg (fun x => (ofCB x.cb', vecToList x.wires)) h_one
    dsimp only at h; rw [← h]; exact rcbIntConst_ofCB c3 (WOf inst) 1
  rw [hone]; dsimp (config := { iota := false }) only
  split
  rename_i c5 pkW e5 ltPK corPK sz5 h_pk
  have hPK : rcbBuildVecArray rawPKStep (((P, bt.falseW), vec2ToList dW), vecToList oneW) (ofCB c4) (rpNRange P) =
      (ofCB c5, vec2ToList pkW) := by
    rw [hNRP]
    have h := congrArg (fun x => (ofCB x.cb', vec2ToList x.wires)) h_pk
    dsimp (config := { iota := false }) only at h; rw [← h]
    apply rcbBuildVecArray_ofCB rawPKStep (((P, bt.falseW), vec2ToList dW), vecToList oneW) c4 inst.n (WOf inst)
    intro m c' hc'
    dsimp (config := { iota := false }) only [rawPKStep]
    rw [hWRP, hNRP]
    have hfac : (List.range inst.n).map (fun q => if (q == m.1) = true then vecToList oneW else (vec2ToList dW).getD q []) =
        vec2ToList (fun q : Fin inst.n => if q = m then oneW else dW q) := by
      unfold vec2ToList
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        by_cases him : (⟨i, hi⟩ : Fin inst.n) = m
        · have hi' : i = m.1 := congrArg Fin.val him
          simp [hi']
        · have hi' : (i == m.1) = false := beq_false_of_ne (fun h => him (Fin.ext h))
          simp only [Fin.cast_mk, him, hi', ↓reduceIte, Bool.false_eq_true]
          exact vec2ToList_getD dW ⟨i, hi⟩
    rw [hfac]
    split
    rename_i c'1 prodW e'1 ltProd corProd sz'1 h_prod
    have h1 := rcbIntProd_ofCB c' inst.n (WOf inst) (fun q => if q = m then oneW else dW q)
      (fun q b => by split_ifs; exact Nat.lt_of_lt_of_le (ltOne b) hc'.1; exact Nat.lt_of_lt_of_le (ltD q b) (e4.trans hc').1)
      (svals := fun q w => if q = m then (1 : ℤ) else PolyWit.specD inst w q)
      (fun q w => by split_ifs; rw [CircuitBuilder.eval_vec_ext hc' oneW ltOne w, corOne w]; rw [CircuitBuilder.eval_vec_ext (e4.trans hc') (dW q) (ltD q) w, corD q w])
    dsimp only at h1; rw [h_prod] at h1; dsimp only at h1
    rw [h1, rawKappaWires_eq inst bt.falseW m]; dsimp (config := { iota := false }) only
    split
    rename_i c'2 pkW_ e'2 ltPK_ corPK_ sz'2 h_mul
    have h2 := rcbSIntMul_ofCB c'1 (WOf inst) prodW (PolyWit.kappaWires inst bt.falseW m) ltProd
      (PolyWit.kappaWires_lt inst c'1 bt.falseW (Nat.lt_of_lt_of_le bt.ltFalse (hbt.trans (e1.trans (e2.trans (e3.trans (e4.trans (hc'.trans e'1)))))).1) m)
      (sa := fun w => ∏ q : Fin inst.n, if q = m then (1 : ℤ) else PolyWit.specD inst w q)
      (sb := fun w => (PolyWit.decKappa inst w m : ℤ))
      corProd (PolyWit.eval_kappaWires inst c'1 bt.falseW _ (fun w => by rw [(hbt.trans (e1.trans (e2.trans (e3.trans (e4.trans (hc'.trans e'1)))))).2 w bt.falseW bt.ltFalse, bt.corFalse w]) m)
    dsimp only at h2; rw [h_mul] at h2; exact h2
  rw [hPK]; dsimp (config := { iota := false }) only
  -- 6. weakW
  split
  rename_i c6 weakW e6 ltWeak corWeak sz6 h_weak
  have hWeak : rawBuildWeak P (vec3ToList ab.aW) (vec3ToList ab.bW) (vec3ToList rW) (vec2ToList pkW) (ofCB c5) =
      (ofCB c6, vec3ToList weakW) := by
    unfold rawBuildWeak
    rw [hKRP, hNRP]
    have h := congrArg (fun x => (ofCB x.cb', vec3ToList x.wires)) h_weak
    dsimp (config := { iota := false }) only at h; rw [← h]
    apply rcbBuildIntMat_ofCB rawWeakStep (((P, vec3ToList ab.aW), (vec3ToList ab.bW, vec3ToList rW)), vec2ToList pkW)
      c5 (PolyWit.KRows inst) inst.n (WOf inst)
    intro ℓ m c' hc'
    dsimp (config := { iota := false }) only [rawWeakStep, rawWeakStepA, rawWeakStepB]
    rw [hWRP, hDRP, rawDeltaWires_eq inst, vec3ToList_getD_getD ab.bW ℓ m,
      vec3ToList_getD ab.aW ℓ, vec3ToList_col rW m, vec2ToList_getD pkW m]
    split
    rename_i c'1 dBW e'1 ltDB corDB sz'1 h_db
    have h1 := rcbSIntMul_ofCB c' (WOf inst) (PolyWit.deltaWires inst) (ab.bW ℓ m)
      (PolyWit.deltaWires_lt inst c') (fun b => Nat.lt_of_lt_of_le (ab.ltB ℓ m b) ((hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))).trans hc').1)
      (sa := PolyWit.decDelta inst) (sb := fun w => PolyWit.specBint inst w ℓ m)
      (PolyWit.eval_deltaWires inst c')
      (fun w => by rw [CircuitBuilder.eval_vec_ext ((hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))).trans hc') (ab.bW ℓ m) (ab.ltB ℓ m) w, ab.corB ℓ m w])
    dsimp only at h1; rw [h_db] at h1; dsimp only at h1
    rw [h1]; dsimp (config := { iota := false }) only
    split
    rename_i c'2 arW e'2 ltAR corAR sz'2 h_ar
    have h2 := rcbIntDot_ofCB c'1 (PolyWit.dDim inst) (WOf inst) (ab.aW ℓ) (fun k => rW k m)
      (fun k b => Nat.lt_of_lt_of_le (ab.ltA ℓ k b) (((hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))).trans hc').trans e'1).1)
      (fun k b => Nat.lt_of_lt_of_le (ltR k m b) (((e3.trans (e4.trans e5)).trans hc').trans e'1).1)
      (sa := fun k w => PolyWit.specA inst w ℓ k) (sb := fun k w => PolyWit.specR inst w k m)
      (fun k w => by rw [CircuitBuilder.eval_vec_ext (((hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))).trans hc').trans e'1) (ab.aW ℓ k) (ab.ltA ℓ k) w, ab.corA ℓ k w])
      (fun k w => by rw [CircuitBuilder.eval_vec_ext (((e3.trans (e4.trans e5)).trans hc').trans e'1) (rW k m) (ltR k m) w, corR k m w])
    dsimp only at h2; rw [h_ar] at h2; dsimp only at h2
    rw [h2]; dsimp (config := { iota := false }) only
    split
    rename_i c'3 nwW e'3 ltNW corNW sz'3 h_nw
    have h3 := rcbSIntSub_ofCB c'2 (WOf inst) arW dBW (ha := ltAR) (hb := fun b => Nat.lt_of_lt_of_le (ltDB b) e'2.1)
      (sa := fun w => ∑ k : Fin (PolyWit.dDim inst), PolyWit.specA inst w ℓ k * PolyWit.specR inst w k m)
      (sb := fun w => PolyWit.decDelta inst w * PolyWit.specBint inst w ℓ m)
      (hsa := corAR) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext e'2 dBW ltDB w, corDB w])
    dsimp only at h3; rw [h_nw] at h3; dsimp only at h3
    rw [h3]; dsimp (config := { iota := false }) only
    split
    rename_i c'4 snwW e'4 ltSNW corSNW sz'4 h_snw
    have h4 := rawMulSgnDelta_ofCB inst c'3 nwW ltNW (sv := fun w => PolyWit.specNWeak inst w ℓ m) corNW
    dsimp only at h4; rw [h_snw] at h4; dsimp only at h4
    rw [h4]; dsimp (config := { iota := false }) only
    split
    rename_i c'5 wcW e'5 ltWC corWC sz'5 h_wc
    have h5 := rcbSIntMul_ofCB c'4 (WOf inst) snwW (pkW m) ltSNW
      (fun b => Nat.lt_of_lt_of_le (ltPK m b) (hc'.trans (e'1.trans (e'2.trans (e'3.trans e'4)))).1)
      (sa := fun w => PolyWit.specSgnDelta inst w * PolyWit.specNWeak inst w ℓ m)
      (sb := fun w => PolyWit.specPK inst w m)
      corSNW (fun w => by rw [CircuitBuilder.eval_vec_ext (hc'.trans (e'1.trans (e'2.trans (e'3.trans e'4)))) (pkW m) (ltPK m) w, corPK m w])
    dsimp only at h5; rw [h_wc] at h5; exact h5
  rw [hWeak]; dsimp (config := { iota := false }) only
  -- 7. strictW
  split
  rename_i c7 strictW e7 ltStrict corStrict sz7 h_strict
  have hStrict : rawBuildStrict P (vec3ToList rW) (vec2ToList pkW) (ofCB c6) = (ofCB c7, vec2ToList strictW) := by
    unfold rawBuildStrict
    rw [hNRP]
    have h := congrArg (fun x => (ofCB x.cb', vec2ToList x.wires)) h_strict
    dsimp (config := { iota := false }) only at h; rw [← h]
    apply rcbBuildVecArray_ofCB rawStrictStep ((P, vec3ToList rW), vec2ToList pkW) c6 inst.n (WOf inst)
    intro m c' hc'
    dsimp (config := { iota := false }) only [rawStrictStep]
    rw [hWRP, hNP, vec2ToList_getD pkW m]
    let lastK : Fin (PolyWit.dDim inst) := ⟨2 * inst.n - 2, by unfold PolyWit.dDim; have := inst.hn; omega⟩
    have hlastK : ((vec3ToList rW).getD (2 * inst.n - 2) []).getD m.1 [] = vecToList (rW lastK m) :=
      vec3ToList_getD_getD rW lastK m
    rw [hlastK]
    split
    rename_i c'1 srW e'1 ltSR corSR sz'1 h_sr
    have h1 := rawMulSgnDelta_ofCB inst c' (rW lastK m)
      (fun b => Nat.lt_of_lt_of_le (ltR lastK m b) (((e3.trans (e4.trans e5)).trans e6).trans hc').1)
      (sv := fun w => PolyWit.specR inst w lastK m)
      (fun w => by rw [CircuitBuilder.eval_vec_ext (((e3.trans (e4.trans e5)).trans e6).trans hc') (rW lastK m) (ltR lastK m) w, corR lastK m w])
    dsimp only at h1; rw [h_sr] at h1; dsimp only at h1
    rw [h1]; dsimp (config := { iota := false }) only
    split
    rename_i c'2 scW e'2 ltSC corSC sz'2 h_sc
    have h2 := rcbSIntMul_ofCB c'1 (WOf inst) srW (pkW m) ltSR
      (fun b => Nat.lt_of_lt_of_le (ltPK m b) ((e6.trans hc').trans e'1).1)
      (sa := fun w => PolyWit.specSgnDelta inst w * PolyWit.specR inst w lastK m)
      (sb := fun w => PolyWit.specPK inst w m)
      corSR (fun w => by rw [CircuitBuilder.eval_vec_ext ((e6.trans hc').trans e'1) (pkW m) (ltPK m) w, corPK m w])
    dsimp only at h2; rw [h_sc] at h2; exact h2
  rw [hStrict]

end ConnLean
