import ConnLean.Main
import ConnLean.TM2Upper
import ConnLean.TM2LowerAlg
import ConnLean.TM2LowerGeom

/-!
# End-to-End Polynomial-Time Turing-Machine Formalization (`Turing.TM2ComputableInPolyTime`)

This module upgrades the computable many-one equivalence `ConnLean.theorem_1_5`
([`ConnLean.Main`]) to Mathlib's standard polynomial-time Turing-machine reduction
type `Turing.TM2ComputableInPolyTime`:

- `conn_le_plletr_tm : PolyTimeTMReduction encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted`
- `plletr_le_conn_tm : PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONN.Accepted`
- `theorem_1_5_tm : PolyTimeTMEquiv encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted`

Both underlying reduction maps (`conn_le_plletr.map` and `plletr_le_conn.map`) remain
100% computable; `Classical.choice` is used only to extract a `TM2ComputableInPolyTime`
witness from the `PolyTM` (`Nonempty (Turing.TM2ComputableInPolyTime ...)`) proofs.
-/

namespace ConnLean

/-! ## Upper Bound: `PolyTM encodeConn encodePLLETRStd conn_le_plletr.map` -/

private lemma intBitLen_le_encInt_length (z : ℤ) : intBitLen z ≤ (encInt z).length := by
  unfold intBitLen encInt
  simp only [List.length_cons]
  have h := natBitLen_le_encNat_length z.natAbs
  unfold natBitLen at h ⊢
  omega

private lemma ratBitLen_le_encRat_length (q : ℚ) : ratBitLen q ≤ (encRat q).length := by
  unfold ratBitLen encRat
  rw [List.length_append]
  have h1 := intBitLen_le_encInt_length q.num
  have h2 := natBitLen_le_encNat_length q.den
  omega

private lemma encList_sum_le {α : Type*} (ea : α → List Bool) (f : α → ℕ)
    (hf : ∀ a, f a ≤ (ea a).length) (l : List α) :
    l.length + (l.map f).sum ≤ (encList ea l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, encList, List.length_append]
    have ha := hf a
    omega

private lemma ratSimplePolygon_bitSize_le_enc (P : RatSimplePolygon) :
    Sized.bitSize P ≤ (encRatSimplePolygon P).length := by
  change RatSimplePolygon.bitSize P ≤ (encRatSimplePolygon P).length
  unfold RatSimplePolygon.bitSize encRatSimplePolygon
  rw [List.length_append]
  let g : Fin (P.m + 3) → List Bool := fun i =>
    let v := P.verts (i.1 : ZMod (P.m + 3))
    encRat v.1 ++ encRat v.2
  let f : Fin (P.m + 3) → ℕ := fun i =>
    ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).1 +
    ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).2
  have hfg : ∀ i : Fin (P.m + 3), f i ≤ (g i).length := fun i => by
    dsimp only [f, g]
    rw [List.length_append]
    have h1 := ratBitLen_le_encRat_length (P.verts (i.1 : ZMod (P.m + 3))).1
    have h2 := ratBitLen_le_encRat_length (P.verts (i.1 : ZMod (P.m + 3))).2
    omega
  have hlist := encList_sum_le g f hfg (List.finRange (P.m + 3))
  have hlen : (List.finRange (P.m + 3)).length = P.m + 3 := List.length_finRange
  have hsum : ((List.finRange (P.m + 3)).map f).sum = ∑ i : Fin (P.m + 3), f i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [hlen, hsum] at hlist
  dsimp only [f, g] at hlist ⊢
  omega

private lemma connInstance_bitSize_le_encodeConn (inst : ConnInstance) :
    Sized.bitSize inst ≤ (encodeConn inst).length := by
  change inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) ≤ (encodeConn inst).length
  unfold encodeConn encFinFun
  rw [List.length_append]
  have hlist := encList_sum_le encRatSimplePolygon Sized.bitSize ratSimplePolygon_bitSize_le_enc
    (List.ofFn inst.pieces)
  have hlen : (List.ofFn inst.pieces).length = inst.n := List.length_ofFn
  have hsum : ((List.ofFn inst.pieces).map Sized.bitSize).sum =
      ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hlen, hsum] at hlist
  omega

private lemma encodePLLETR_split_raw (X : PLLETRInstance) :
    encodePLLETR X =
      encNat X.m ++ (encList encIntVec2 (List.ofFn X.pairs) ++ (encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula))) := by
  unfold encodePLLETR encFinFun
  rw [← encUQFFormula_uQFFormulaOf, List.append_assoc, List.append_assoc]

private lemma plletr_raw_m_polyTM : PolyTM encodePLLETR encNat (fun X => X.m) := by
  let eRest := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let ePair : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eRest p.2
  have h1 : PolyTM encodePLLETR ePair (fun X => (X.m, X)) := PolyTM.reindex encodePLLETR_split_raw
  have h2 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := eRest))
  exact PolyTM.of_eq (fun _ => rfl) h2

private lemma plletr_raw_pairs_polyTM : PolyTM encodePLLETR (encList encIntVec2) (fun X => List.ofFn X.pairs) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  have h1 : PolyTM encodePLLETR eT1 id := by
    have h0 : PolyTM encodePLLETR eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETR_split_raw
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eP2 (fun X => (List.ofFn X.pairs, X)) := PolyTM.reindex (fun _ => rfl)
  have h3 := PolyTM.comp' (PolyTM.comp' h1 h2) ((splitEncList splitEncIntVec2).fst_concat (eb := eT2))
  exact PolyTM.of_eq (fun _ => rfl) h3

private lemma plletr_raw_n_polyTM : PolyTM encodePLLETR encNat (fun X => X.n) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encNat p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETR eT1 id := by
    have h0 : PolyTM encodePLLETR eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETR_split_raw
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encNat (fun X => X.n) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncNat.fst_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma plletr_raw_uFormula_polyTM : PolyTM encodePLLETR encUQFFormula (fun X => uQFFormulaOf X.formula) := by
  let eT1 := fun X : PLLETRInstance => encList encIntVec2 (List.ofFn X.pairs) ++ (encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encNat X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encNat p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETR eT1 id := by
    have h0 : PolyTM encodePLLETR eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETR_split_raw
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUQFFormula (fun X => uQFFormulaOf X.formula) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncNat.snd_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma polyTM_encodePLLETR_to_std {α : Type} {ea : α → List Bool} {f : α → PLLETRInstance}
    (hf : PolyTM ea encodePLLETR f) (P : Polynomial ℕ)
    (hP : ∀ x, (f x).n ≤ P.eval (ea x).length) :
    PolyTM ea encodePLLETRStd f := by
  have hm : PolyTM ea encNat (fun x => (f x).m) := PolyTM.comp' hf plletr_raw_m_polyTM
  have hpairs : PolyTM ea (encList encIntVec2) (fun x => List.ofFn (f x).pairs) :=
    PolyTM.comp' hf plletr_raw_pairs_polyTM
  have hn : PolyTM ea encNat (fun x => (f x).n) := PolyTM.comp' hf plletr_raw_n_polyTM
  have hform : PolyTM ea encUQFFormula (fun x => uQFFormulaOf (f x).formula) :=
    PolyTM.comp' hf plletr_raw_uFormula_polyTM
  have hnU : PolyTM ea encUnary (fun x => (f x).n) := PolyTM.natToUnary hn P hP
  have hCat := PolyTM.concat hm (PolyTM.concat hpairs (PolyTM.concat hnU hform))
  obtain ⟨m⟩ := hCat
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
  have hm_out := m.outputsFun x
  dsimp only [encCat] at hm_out
  unfold encodePLLETRStd encFinFun
  rw [← encUQFFormula_uQFFormulaOf, List.append_assoc, List.append_assoc]
  exact hm_out

/-- **Upper Bound in `PolyTM` (under `encodePLLETRStd`)**:
`connToPLLETRPoly ∘ normalizeConn` is computable in polynomial time
by a Mathlib `TM2` Turing machine. -/
theorem conn_le_plletr_polyTM_std :
    PolyTM encodeConn encodePLLETRStd (fun inst => connToPLLETRPoly (normalizeConn inst)) := by
  rcases normalizeConn_size_bound with ⟨C₁, d₁, h₁⟩
  rcases normConn_le_plletr.sizeBound with ⟨C₂, d₂, h₂⟩
  let P : Polynomial ℕ := Polynomial.C C₂ * (Polynomial.C C₁ * (Polynomial.X + Polynomial.C 1) ^ d₁ + Polynomial.C 1) ^ d₂
  refine polyTM_encodePLLETR_to_std connToPLLETRPoly_normalize_polyTM P (fun inst => ?_)
  have h1 : (connToPLLETRPoly (normalizeConn inst)).n ≤ Sized.bitSize (connToPLLETRPoly (normalizeConn inst)) := by
    dsimp only [Sized.bitSize]; omega
  have hnorm : Sized.bitSize (normalizeConn inst) ≤ C₁ * (Sized.bitSize inst + 1) ^ d₁ := h₁ inst
  have hpl : Sized.bitSize (connToPLLETRPoly (normalizeConn inst)) ≤
      C₂ * (Sized.bitSize (normalizeConn inst) + 1) ^ d₂ := h₂ (normalizeConn inst)
  have h3 := connInstance_bitSize_le_encodeConn inst
  have heval : P.eval (encodeConn inst).length =
      C₂ * (C₁ * ((encodeConn inst).length + 1) ^ d₁ + 1) ^ d₂ := by
    simp [P]
  rw [heval]
  have hstep1 : Sized.bitSize (normalizeConn inst) + 1 ≤ C₁ * ((encodeConn inst).length + 1) ^ d₁ + 1 := by
    have := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left (Nat.add_le_add_right h3 1) d₁)
    omega
  calc (connToPLLETRPoly (normalizeConn inst)).n
      ≤ Sized.bitSize (connToPLLETRPoly (normalizeConn inst)) := h1
    _ ≤ C₂ * (Sized.bitSize (normalizeConn inst) + 1) ^ d₂ := hpl
    _ ≤ C₂ * (C₁ * ((encodeConn inst).length + 1) ^ d₁ + 1) ^ d₂ :=
        Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hstep1 d₂)

/-! ## Lower Bound: `PolyTM encodePLLETRStd encodeConn plletrToConn` -/

/-- **Lower Bound in `PolyTM` (under `encodePLLETRStd`)**:
`plletrToConn` is computable in polynomial time by a Mathlib `TM2`
Turing machine. -/
theorem plletr_le_conn_polyTM_std :
    PolyTM encodePLLETRStd encodeConn plletrToConn := by
  let encW : { W : PairedReturnWord // PairedDataSetting W } → List Bool :=
    fun W => encodePairedReturnWord W.1
  have hAlg : PolyTM encodePLLETRStd encW
      (fun X => ⟨plletrToPairedWord X, pairedWord_setting (toWeakRowSystem X)⟩) := by
    obtain ⟨m⟩ := plletrToPairedWord_polyTM_std
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun X => m.outputsFun X⟩⟩
  exact PolyTM.of_eq (fun _ => rfl) (hAlg.comp pairedWordToConn_polyTM)

/-! ## Main Theorem 1.5 in `Turing.TM2ComputableInPolyTime` -/

/-- **Theorem 2.12 (`CONN ⪯ₚ PLL-ETR`, `TM2ComputableInPolyTime`)**:
Polynomial-time Turing-machine many-one reduction from `CONN` to `PLL-ETR`. -/
noncomputable def conn_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted where
  map := fun inst => connToPLLETRPoly (normalizeConn inst)
  correct inst := (normalizeConn_accepted_iff inst).symm.trans (connToPLLETRPoly_iff (normalizeConn inst)).symm
  polyTime := Classical.choice conn_le_plletr_polyTM_std

/-- **Sections 4–6 (`PLL-ETR ⪯ₚ CONN`, `TM2ComputableInPolyTime`)**:
Polynomial-time Turing-machine many-one reduction from `PLL-ETR` to `CONN`. -/
noncomputable def plletr_le_conn_tm :
    PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONN.Accepted where
  map := plletrToConn
  correct := plletr_le_conn.correct
  polyTime := Classical.choice plletr_le_conn_polyTM_std

/-- **Theorem 1.5 (`CONN ≡ₚ PLL-ETR`, `TM2ComputableInPolyTime`)**:
`CONN` (connecting rational simple polygons by proper rigid motions) and `PLL-ETR`
(quantifier-free existential theory over listed planar vector lengths) are
polynomial-time Turing-machine many-one equivalent under Mathlib's standard
`Turing.TM2ComputableInPolyTime`. -/
noncomputable def theorem_1_5_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted :=
  ⟨conn_le_plletr_tm, plletr_le_conn_tm⟩

private lemma plletr_bitSize_le_encodePLLETRStd (X : PLLETRInstance) :
    Sized.bitSize X ≤ 3 * (encodePLLETRStd X).length + 2 := by
  have hm : X.m ≤ (encodePLLETRStd X).length := by
    have h1 := encList_length_ge encIntVec2 (List.ofFn X.pairs)
    simp only [List.length_ofFn] at h1
    unfold encodePLLETRStd encFinFun; simp only [List.length_append]; omega
  have hn : X.n ≤ (encodePLLETRStd X).length := by
    unfold encodePLLETRStd; simp only [List.length_append, encUnary, List.length_replicate]; omega
  have hvecs : (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) ≤ (encFinFun encIntVec2 X.pairs).length := by
    unfold encFinFun
    have hlist : ∀ (l : List IntVec2), (l.map intVec2BitLen).sum ≤ (encList encIntVec2 l).length := by
      intro l; induction l with
      | nil => simp [encList]
      | cons v t ih =>
        simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
        have hv : intVec2BitLen v ≤ (encIntVec2 v).length := by
          unfold intVec2BitLen encIntVec2; rw [List.length_append]
          have ha := intBitLen_le_encInt_length v.a
          have hb := intBitLen_le_encInt_length v.b
          omega
        omega
    have hsum : (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) =
        ((List.ofFn X.pairs).map intVec2BitLen).sum := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum]; exact hlist (List.ofFn X.pairs)
  have hform : qfFormulaSize X.formula ≤ (encQFFormula X.formula).length := by
    have hmon : ∀ {n : ℕ} (mon : SparseMonomial n), sparseMonomialSize mon ≤ (encSparseMonomial mon).length := by
      intro n mon
      unfold sparseMonomialSize encSparseMonomial encFinFun
      rw [List.length_append]
      have hc := intBitLen_le_encInt_length mon.coeff
      have hexp : ∀ (l : List ℕ), l.sum + l.length + 1 ≤ (encList encUnary l).length := by
        intro l; induction l with
        | nil => simp [encList]
        | cons a t ih =>
          simp only [encList, encUnary, List.length_cons, List.length_append, List.length_replicate,
            List.sum_cons]; omega
      have hsum : (∑ i : Fin n, mon.exps i) = (List.ofFn mon.exps).sum := by rw [List.sum_ofFn]
      have hlen : (List.ofFn mon.exps).length = n := List.length_ofFn
      have h1 := hexp (List.ofFn mon.exps)
      omega
    have hpoly : ∀ {n : ℕ} (f : SparsePoly n), sparsePolySize f ≤ (encSparsePoly f).length := by
      intro n f; induction f with
      | nil => simp [sparsePolySize, encSparsePoly, encList]
      | cons m t ih =>
        simp only [sparsePolySize, encSparsePoly, encList, List.length_cons, List.length_append,
          List.map_cons, List.sum_cons] at ih ⊢
        have := hmon m; omega
    have hqf : ∀ {n : ℕ} (φ : QFFormula n), qfFormulaSize φ ≤ (encQFFormula φ).length := by
      intro n φ; induction φ with
      | atom a =>
        cases a with
        | eqZero f => simp only [qfFormulaSize, encQFFormula, encQFAtom, List.length_cons]; have := hpoly f; omega
        | geZero f => simp only [qfFormulaSize, encQFFormula, encQFAtom, List.length_cons]; have := hpoly f; omega
      | const b => simp [qfFormulaSize, encQFFormula]
      | not ψ ih => simp only [qfFormulaSize, encQFFormula, List.length_cons]; omega
      | and ψ₁ ψ₂ ih₁ ih₂ => simp only [qfFormulaSize, encQFFormula, List.length_cons, List.length_append]; omega
      | or ψ₁ ψ₂ ih₁ ih₂ => simp only [qfFormulaSize, encQFFormula, List.length_cons, List.length_append]; omega
    exact hqf X.formula
  have hlen : (encodePLLETRStd X).length =
      (encNat X.m).length + (encFinFun encIntVec2 X.pairs).length +
      (encUnary X.n).length + (encQFFormula X.formula).length := by
    unfold encodePLLETRStd; simp only [List.length_append]
  dsimp only [Sized.bitSize]
  omega

/-- **Theorem 3 ("Moreover" — `TM2ComputableInPolyTime` version)**:
The deterministic polynomial-time Turing-machine reduction `plletr_le_conn_tm` outputs
one frame (piece `0`) with `O(P²)` vertices and `P` further polygons of at most `560`
vertices each, with `P` polynomial in the binary input length `(encodePLLETRStd X).length`. -/
theorem theorem_1_5_tm_moreover :
    ∃ C_frame C_P d_P : ℕ, ∀ X : PLLETRInstance,
      let inst := plletr_le_conn_tm.map X
      let P := inst.n - 1
      P ≤ C_P * ((encodePLLETRStd X).length + 1) ^ d_P ∧
      (inst.pieces ⟨0, inst.hn⟩).m + 3 ≤ C_frame * P ^ 2 ∧
      ∀ i : Fin inst.n, i.1 ≠ 0 → (inst.pieces i).m + 3 ≤ 560 := by
  rcases plletrToConn_piece_count_poly with ⟨C, d, hP⟩
  refine ⟨65 * 10 ^ 23, C * 3 ^ d, d, fun X => ?_⟩
  refine ⟨?_, plletrToConn_frame_vertex_count X, plletrToConn_nonframe_vertex_count X⟩
  have h1 : (plletrToConn X).n - 1 ≤ C * (Sized.bitSize X + 1) ^ d := hP X
  have h2 : Sized.bitSize X + 1 ≤ 3 * ((encodePLLETRStd X).length + 1) := by
    have := plletr_bitSize_le_encodePLLETRStd X; omega
  calc (plletrToConn X).n - 1
      ≤ C * (Sized.bitSize X + 1) ^ d := h1
    _ ≤ C * (3 * ((encodePLLETRStd X).length + 1)) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 d)
    _ = C * 3 ^ d * ((encodePLLETRStd X).length + 1) ^ d := by
        rw [mul_pow]; ring

end ConnLean
