import ConnLean.TM2RowToPLLETR
import ConnLean.Consequences
import ConnLean.Section6Encoding

/-!
# Polynomial-time `TM2` computability of the reduction `cnfToPLLETR` (SAT to PLL-ETR)

Proves `cnfToPLLETR_polyTM_bits`: the map sending a CNF formula (encoded by `encodeCNF`) to the
standard encoding of the PLL-ETR instance `cnfToPLLETR φ` is computed by a polynomial-time
Turing machine.

The proof works on an untyped view of a CNF formula (`RawCNF`): the number of variables and the
clauses as lists of `(variable index, polarity)` pairs.  The output bits are produced by a
bit-level function `rawCnfToPLLETRBits`, which is shown to agree with the typed encoding
(`rawCnfToPLLETRBits_eq`) and to be polynomial-time computable (`rawCnfToPLLETRBits_polyTM`).
-/

namespace ConnLean

/-! ## Section 1: `bigOr` on encoded formulas -/

/-- Build `encQFFormula (QFFormula.bigOr fs)` from the list of encoded formula bit-lists. -/
def rawBigOrBits (fs : List (List Bool)) : List Bool :=
  fs.reverse.foldl (fun acc f => true :: true :: (f ++ acc)) [false, true, false]

lemma rawBigOrBits_nil : rawBigOrBits [] = [false, true, false] := rfl

lemma rawBigOrBits_cons (f : List Bool) (fs : List (List Bool)) :
    rawBigOrBits (f :: fs) = true :: true :: (f ++ rawBigOrBits fs) := by
  simp [rawBigOrBits]

lemma rawBigOrBits_polyTM : PolyTM (encList encBits) _root_.id rawBigOrBits := by
  let eU : Unit → List Bool := fun _ => []
  let E := encProd eU (encProd _root_.id encBits)
  let step : Unit × List Bool × List Bool → List Bool := fun t =>
    true :: true :: (t.2.2 ++ t.2.1)
  have hstep : PolyTM E _root_.id step := by
    have hsnd : PolyTM E (encProd _root_.id encBits) Prod.snd := PolyTM.snd
    have hacc : PolyTM E _root_.id (fun t => t.2.1) := PolyTM.fst_of hsnd
    have hf0 := PolyTM.comp (PolyTM.snd_of hsnd) bits_of_encBits
    have hf : PolyTM E _root_.id (fun t => t.2.2) := PolyTM.of_eq (fun _ => rfl) hf0
    exact PolyTM.cons_bits true (PolyTM.cons_bits true (PolyTM.append_bits hf hacc))
  have hfold := PolyTM.listFoldl splitEncBits hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      have hgen : ∀ (xs : List (List Bool)) (acc : List Bool),
          (xs.foldl (fun a f => true :: true :: (f ++ a)) acc).length ≤
            acc.length + 3 * (encList encBits xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp [encList]
        | cons f t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append, encBits_length]
          have h1 := ih (true :: true :: (f ++ acc))
          simp only [List.length_cons, List.length_append] at h1
          omega
      have htake : (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
        have := encList_append_len encBits (l.take k) (l.drop k)
        rw [List.take_append_drop] at this
        have := encList_length_ge encBits (l.drop k)
        omega
      have h1 := hgen (l.take k) s₀
      have hs0 : s₀.length ≤ (encProd eU (encProd _root_.id (encList encBits)) (u, s₀, l)).length :=
        le_trans (left_le_encProd_length _root_.id (encList encBits) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      have hl : (encList encBits l).length ≤
          (encProd eU (encProd _root_.id (encList encBits)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length _root_.id (encList encBits) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      dsimp only [step, _root_.id]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hprep : PolyTM (encList encBits) (encProd eU (encProd _root_.id (encList encBits)))
      (fun fs => ((), ([false, true, false], fs.reverse))) :=
    PolyTM.pair (PolyTM.const _ eU ())
      (PolyTM.pair (PolyTM.const _ _root_.id [false, true, false]) (PolyTM.listReverse splitEncBits))
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) hcomp

/-! ## Section 2: Untyped view of a CNF formula -/

/-- An untyped literal: variable index and polarity. -/
abbrev RawLit := ℕ × Bool

/-- Encoding of an untyped literal (the same bits as `encCNFLiteral`). -/
def encRawLit (l : RawLit) : List Bool := encNat l.1 ++ encBool l.2

lemma splitEncRawLit : HasPolySplitter encRawLit :=
  splitEncNat.append splitEncBool

/-- An untyped CNF formula: number of variables and clauses. -/
abbrev RawCNF := ℕ × List (List RawLit)

/-- Encoding of an untyped CNF formula (the same bits as `encodeCNF`). -/
def encRawCNF (r : RawCNF) : List Bool := encUnary r.1 ++ encList (encList encRawLit) r.2

/-- Forget the bound on the variable indices of a CNF formula. -/
def cnfToRaw (φ : CNF) : RawCNF :=
  (φ.numVars, φ.clauses.map (List.map fun lit => (lit.var.1, lit.pos)))

lemma encodeCNF_eq_raw (φ : CNF) : encodeCNF φ = encRawCNF (cnfToRaw φ) := by
  unfold encodeCNF encRawCNF cnfToRaw
  congr 1
  refine encList_map_eq (encList encCNFLiteral) (encList encRawLit)
    (List.map fun lit : CNFLiteral φ.numVars => (lit.var.1, lit.pos)) (fun c => ?_) φ.clauses
  exact encList_map_eq encCNFLiteral encRawLit
    (fun lit : CNFLiteral φ.numVars => (lit.var.1, lit.pos)) (fun lit => rfl) c

/-! ## Section 3: The output bits, as a function of the untyped formula -/

/-- Encoded formula `x_v - 1 = 0` (positive literal) or `x_v + 1 = 0` (negative literal). -/
def rawLitBits (varRange : List ℕ) (l : RawLit) : List Bool :=
  rawAtomEqZeroBits
    [rawSmLinearR varRange 1 l.1, rawSmConstR varRange (if l.2 then (-1 : ℤ) else 1)]

/-- Encoded disjunction of the literal formulas of a clause. -/
def rawClauseBits (varRange : List ℕ) (c : List RawLit) : List Bool :=
  rawBigOrBits (c.map (rawLitBits varRange))

/-- Encoded conjunction of the clause formulas. -/
def rawCnfFormulaBits (r : RawCNF) : List Bool :=
  rawBigAndBits (r.2.map (rawClauseBits (List.range r.1)))

/-- The constant part of the output: `m = 1` and the single pair `(1, 0)`. -/
def cnfPLLPrefixBits : List Bool :=
  encNat 1 ++ encFinFun encIntVec2 (fun _ : Fin 1 => (⟨1, 0, Or.inl one_ne_zero⟩ : IntVec2))

/-- The standard encoding of `cnfToPLLETR φ`, as a function of the untyped formula. -/
def rawCnfToPLLETRBits (r : RawCNF) : List Bool :=
  cnfPLLPrefixBits ++ encUnary r.1 ++ rawCnfFormulaBits r

/-! ### Agreement with the typed encoding -/

lemma encSparseMonomial_eq_rawMonomial {n : ℕ} (mon : SparseMonomial n) :
    encSparseMonomial mon = encRawMonomial (mon.coeff, (List.finRange n).map mon.exps) := by
  unfold encSparseMonomial encRawMonomial
  rw [encList_ofFn_eq]

lemma encSingleVarMonomial_eq_raw {n : ℕ} (c : ℤ) (v : Fin n) :
    encSparseMonomial (singleVarMonomial c v 1) =
      encRawMonomial (rawSmLinearR (List.range n) c v.1) := by
  have h : (List.finRange n).map (singleVarMonomial c v 1).exps =
      ((List.finRange n).map Fin.val).map (fun i => if i == v.1 then 1 else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [singleVarMonomial, Function.comp_apply, Fin.ext_iff]
    by_cases h : i.1 = v.1 <;> simp [h]
  rw [encSparseMonomial_eq_rawMonomial, h, finRange_map_val]
  rfl

lemma encConstMonomial_eq_raw {n : ℕ} (c : ℤ) :
    encSparseMonomial (constMonomial (n := n) c) =
      encRawMonomial (rawSmConstR (List.range n) c) := by
  have h : (List.finRange n).map (constMonomial (n := n) c).exps =
      ((List.finRange n).map Fin.val).map (fun _ => 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    rfl
  rw [encSparseMonomial_eq_rawMonomial, h, finRange_map_val]
  rfl

lemma encLitFormula_eq_raw {n : ℕ} (lit : CNFLiteral n) :
    encQFFormula (QFFormula.atom (QFAtom.eqZero (litPoly lit))) =
      rawLitBits (List.range n) (lit.var.1, lit.pos) := by
  simp only [encQFFormula, encQFAtom, encSparsePoly, litPoly, rawLitBits, rawAtomEqZeroBits,
    encList, encSingleVarMonomial_eq_raw, encConstMonomial_eq_raw]

lemma encBigOr_eq_raw {n : ℕ} (fs : List (QFFormula n)) :
    encQFFormula (QFFormula.bigOr fs) = rawBigOrBits (fs.map encQFFormula) := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    rw [QFFormula.bigOr, List.map_cons, rawBigOrBits_cons, encQFFormula, ih]

lemma encBigAnd_eq_raw {n : ℕ} (fs : List (QFFormula n)) :
    encQFFormula (QFFormula.bigAnd fs) = rawBigAndBits (fs.map encQFFormula) := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    rw [QFFormula.bigAnd, List.map_cons, rawBigAndBits_cons, encQFFormula, ih]

lemma encCnfFormula_eq_raw (φ : CNF) :
    encQFFormula (cnfToPLLETR φ).formula = rawCnfFormulaBits (cnfToRaw φ) := by
  unfold cnfToPLLETR rawCnfFormulaBits cnfToRaw
  simp only [encBigAnd_eq_raw, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, encBigOr_eq_raw, rawClauseBits, List.map_map]
  congr 1
  apply List.map_congr_left
  intro lit _
  exact encLitFormula_eq_raw lit

lemma rawCnfToPLLETRBits_eq (φ : CNF) :
    encNat (cnfToPLLETR φ).m ++
        encFinFun encIntVec2 (cnfToPLLETR φ).pairs ++
        encUnary (cnfToPLLETR φ).n ++
        encQFFormula (cnfToPLLETR φ).formula =
      rawCnfToPLLETRBits (cnfToRaw φ) := by
  rw [encCnfFormula_eq_raw]
  rfl

/-! ## Section 4: Polynomial-time computability of the untyped map -/

lemma rawLitBits_polyTM :
    PolyTM (encProd (encList encNat) encRawLit) encBits (fun p => rawLitBits p.1 p.2) := by
  let E := encProd (encList encNat) encRawLit
  have hvR : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hlit : PolyTM E encRawLit Prod.snd := PolyTM.snd
  have hv0 := PolyTM.comp hlit (splitEncNat.fst_concat (eb := encBool))
  have hv : PolyTM E encNat (fun p => p.2.1) := PolyTM.of_eq (fun _ => rfl) hv0
  have hpos0 := PolyTM.comp hlit (splitEncNat.snd_concat (eb := encBool))
  have hpos : PolyTM E encBool (fun p => p.2.2) := PolyTM.of_eq (fun _ => rfl) hpos0
  have hm1 := PolyTM.comp (PolyTM.pair hvR (PolyTM.pair (PolyTM.const E encInt 1) hv))
    rawSmLinearR_polyTM
  have hm2 := PolyTM.comp (PolyTM.pair hvR
    (PolyTM.ite hpos (PolyTM.const E encInt (-1)) (PolyTM.const E encInt 1))) rawSmConstR_polyTM
  have h := PolyTM.comp
    (PolyTM.comp₂ hm1
      (PolyTM.comp₂ hm2 (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
      (PolyTM.listCons encRawMonomial))
    rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawClauseBits_polyTM :
    PolyTM (encProd (encList encNat) (encList encRawLit)) encBits
      (fun p => rawClauseBits p.1 p.2) := by
  have hmap := PolyTM.listMap (f := rawLitBits) splitEncRawLit rawLitBits_polyTM
  have h := PolyTM.comp (PolyTM.comp hmap rawBigOrBits_polyTM) encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawCnfFormulaBits_polyTM : PolyTM encRawCNF _root_.id rawCnfFormulaBits := by
  have hnU : PolyTM encRawCNF encUnary Prod.fst :=
    splitEncUnary.fst_concat (eb := encList (encList encRawLit))
  have hcl : PolyTM encRawCNF (encList (encList encRawLit)) Prod.snd :=
    splitEncUnary.snd_concat (eb := encList (encList encRawLit))
  have hn0 := PolyTM.comp hnU PolyTM.unaryToNat
  have hn : PolyTM encRawCNF encNat Prod.fst := PolyTM.of_eq (fun _ => rfl) hn0
  have hrange : PolyTM encRawCNF (encList encNat) (fun r => List.range r.1) :=
    PolyTM.listRange hn Polynomial.X (fun r => by
      simp only [Polynomial.eval_X, encRawCNF, encUnary, List.length_append, List.length_replicate]
      omega)
  have hmap := PolyTM.listMap (f := rawClauseBits) (splitEncList splitEncRawLit)
    rawClauseBits_polyTM
  have h := PolyTM.comp (PolyTM.comp (PolyTM.pair hrange hcl) hmap) rawBigAndBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawCnfToPLLETRBits_polyTM : PolyTM encRawCNF _root_.id rawCnfToPLLETRBits := by
  have hnU : PolyTM encRawCNF encUnary Prod.fst :=
    splitEncUnary.fst_concat (eb := encList (encList encRawLit))
  have hnBits0 := PolyTM.comp hnU
    (PolyTM.reindex (ea := encUnary) (eb := _root_.id) (f := encUnary) (fun _ => rfl))
  have hnBits : PolyTM encRawCNF _root_.id (fun r => encUnary r.1) :=
    PolyTM.of_eq (fun _ => rfl) hnBits0
  have hpre : PolyTM encRawCNF _root_.id (fun _ => cnfPLLPrefixBits) :=
    PolyTM.const encRawCNF _root_.id cnfPLLPrefixBits
  have h := PolyTM.append_bits (PolyTM.append_bits hpre hnBits) rawCnfFormulaBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

/-! ## Section 5: The reduction map -/

/-- The reduction map `cnfToPLLETR` (SAT to PLL-ETR) is computed by a polynomial-time Turing
machine; the output is the standard PLL-ETR encoding (`encodePLLETRStd`, unfolded). -/
theorem cnfToPLLETR_polyTM_bits :
    PolyTM encodeCNF _root_.id
      (fun φ : CNF =>
        encNat (cnfToPLLETR φ).m ++
          encFinFun encIntVec2 (cnfToPLLETR φ).pairs ++
          encUnary (cnfToPLLETR φ).n ++
          encQFFormula (cnfToPLLETR φ).formula) := by
  obtain ⟨m⟩ := rawCnfToPLLETRBits_polyTM
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun φ => ?_⟩⟩
  rw [encodeCNF_eq_raw, rawCnfToPLLETRBits_eq]
  exact m.outputsFun (cnfToRaw φ)

end ConnLean

#print axioms ConnLean.cnfToPLLETR_polyTM_bits
