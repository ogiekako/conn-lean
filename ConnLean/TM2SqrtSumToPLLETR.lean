import ConnLean.TM2RowToPLLETR
import ConnLean.Consequences
import ConnLean.Section6Encoding

/-!
# Polynomial-Time `TM2` Computability of `planarSqrtSumToPLLETR`

Proves `planarSqrtSumToPLLETR_polyTM_bits`: the reduction map `planarSqrtSumToPLLETR`
(`ConnLean/Consequences.lean`) is computed by a polynomial-time Turing machine, from the standard
encoding `encodePlanarSqrtSum` to the standard PLL-ETR encoding with the number of variables in
unary.

The proof follows `ConnLean/TM2RowToPLLETR.lean`:
1. `sqrtSumBits` is an untyped bit-level function on lists of integer triples, built from the raw
   combinators of `TM2RowToPLLETR.lean`;
2. `sqrtSumBits_eq` shows that it produces exactly the encoding of `planarSqrtSumToPLLETR inst`;
3. `sqrtSumBits_polyTM` shows that it is polynomial-time computable;
4. the target theorem transports (3) along (2).
-/

namespace ConnLean

/-! ## Section 1: Raw terms -/

/-- A raw term `(coeff, a, b)` of a `PlanarSqrtSum` instance. -/
abbrev RawSqrtTerm := ℤ × ℤ × ℤ

/-- Encoding of a pair of integers, `encInt a ++ encInt b` (the bits of `encIntVec2`). -/
def encIntPair (p : ℤ × ℤ) : List Bool := encInt p.1 ++ encInt p.2

/-- Encoding of a raw term: the bits of `encPlanarSqrtSumTerm`. -/
def encRawSqrtTerm (t : RawSqrtTerm) : List Bool := encInt t.1 ++ encIntPair t.2

lemma splitEncIntPair : HasPolySplitter encIntPair :=
  splitEncInt.append splitEncInt

lemma splitEncRawSqrtTerm : HasPolySplitter encRawSqrtTerm :=
  splitEncInt.append splitEncIntPair

lemma rawSqrtTerm_coeff_polyTM : PolyTM encRawSqrtTerm encInt (fun t => t.1) :=
  splitEncInt.fst_concat (eb := encIntPair)

lemma rawSqrtTerm_ab_polyTM : PolyTM encRawSqrtTerm encIntPair (fun t => t.2) :=
  splitEncInt.snd_concat (eb := encIntPair)

lemma intPair_fst_polyTM : PolyTM encIntPair encInt (fun p => p.1) :=
  splitEncInt.fst_concat (eb := encInt)

lemma intPair_snd_polyTM : PolyTM encIntPair encInt (fun p => p.2) :=
  splitEncInt.snd_concat (eb := encInt)

/-! ## Section 2: The bit-level reduction -/

/-- Bits of the `i`-th term constraint `x_i ≥ 0 ∧ x_i² − (a_i² + b_i²) = 0`;
`R` is `List.range n`. -/
def sqrtTermFormBits (R : List ℕ) (ts : List RawSqrtTerm) (i : ℕ) : List Bool :=
  true :: false :: true ::
    (rawAtomGeZeroBits [rawSmLinearR R 1 i] ++
      rawAtomEqZeroBits [rawSmSqR R 1 i,
        rawSmConstR R (-((ts.getD i (0, 0, 0)).2.1 * (ts.getD i (0, 0, 0)).2.1 +
          (ts.getD i (0, 0, 0)).2.2 * (ts.getD i (0, 0, 0)).2.2))])

/-- The `i`-th monomial `coeff_i · x_i` of the sum constraint; `R` is `List.range n`. -/
def sqrtLinMon (R : List ℕ) (ts : List RawSqrtTerm) (i : ℕ) : RawMonomial :=
  rawSmLinearR R (ts.getD i (0, 0, 0)).1 i

/-- The bit-string of the PLL-ETR instance produced from the raw terms `ts`. -/
def sqrtSumBits (ts : List RawSqrtTerm) : List Bool :=
  encNat ts.length ++ encList encIntPair (ts.map Prod.snd) ++ encUnary ts.length ++
    (true :: false :: true ::
      (rawBigAndBits ((List.range ts.length).map (sqrtTermFormBits (List.range ts.length) ts)) ++
        rawAtomGeZeroBits ((List.range ts.length).map (sqrtLinMon (List.range ts.length) ts))))

/-! ## Section 3: `sqrtSumBits` is the encoding of `planarSqrtSumToPLLETR` -/

/-- The raw term of a `PlanarSqrtSumTerm`. -/
def toRawSqrtTerm (t : PlanarSqrtSumTerm) : RawSqrtTerm := (t.coeff, t.a, t.b)

lemma encodePlanarSqrtSum_eq_raw (inst : PlanarSqrtSumInstance) :
    encodePlanarSqrtSum inst = encList encRawSqrtTerm (inst.terms.map toRawSqrtTerm) :=
  encList_map_eq encPlanarSqrtSumTerm encRawSqrtTerm toRawSqrtTerm (fun _ => rfl) inst.terms

private lemma getD_toRawSqrtTerm (l : List PlanarSqrtSumTerm) (i : Fin l.length) :
    (l.map toRawSqrtTerm).getD i.1 (0, 0, 0) = toRawSqrtTerm (l.get i) := by
  rw [List.getD_eq_getElem _ _ (by simp [i.2])]
  simp

private lemma map_range_eq_finRange {β : Type} (n : ℕ) (g : ℕ → β) :
    (List.range n).map g = (List.finRange n).map (fun i => g i.1) := by
  rw [← finRange_map_val, List.map_map]
  rfl

private lemma encSparseMonomial_eq_rawMon {n : ℕ} (mon : SparseMonomial n) :
    encSparseMonomial mon = encRawMonomial (mon.coeff, (List.finRange n).map mon.exps) := by
  unfold encSparseMonomial encRawMonomial
  rw [encList_ofFn_eq]

private lemma enc_singleVarMonomial_one {n : ℕ} (c : ℤ) (i : Fin n) :
    encSparseMonomial (singleVarMonomial c i 1) =
      encRawMonomial (rawSmLinearR (List.range n) c i.1) := by
  rw [encSparseMonomial_eq_rawMon, ← finRange_map_val]
  unfold singleVarMonomial rawSmLinearR
  congr 1; congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : j.1 = i.1 <;> simp [h]

private lemma enc_singleVarMonomial_two {n : ℕ} (c : ℤ) (i : Fin n) :
    encSparseMonomial (singleVarMonomial c i 2) =
      encRawMonomial (rawSmSqR (List.range n) c i.1) := by
  rw [encSparseMonomial_eq_rawMon, ← finRange_map_val]
  unfold singleVarMonomial rawSmSqR
  congr 1; congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : j.1 = i.1 <;> simp [h]

private lemma enc_constMonomial {n : ℕ} (c : ℤ) :
    encSparseMonomial (constMonomial (n := n) c) =
      encRawMonomial (rawSmConstR (List.range n) c) := by
  rw [encSparseMonomial_eq_rawMon, ← finRange_map_val]
  simp [constMonomial, rawSmConstR]

private lemma encQFFormula_bigAnd {n : ℕ} (fs : List (QFFormula n)) :
    encQFFormula (QFFormula.bigAnd fs) = rawBigAndBits (fs.map encQFFormula) := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    rw [QFFormula.bigAnd, List.map_cons, rawBigAndBits_cons, encQFFormula, ih]

/-- `sqrtSumBits` on the raw terms of `inst` is the standard encoding of
`planarSqrtSumToPLLETR inst` (number of variables in unary). -/
lemma sqrtSumBits_eq (inst : PlanarSqrtSumInstance) :
    sqrtSumBits (inst.terms.map toRawSqrtTerm) =
      encNat (planarSqrtSumToPLLETR inst).m ++
        encFinFun encIntVec2 (planarSqrtSumToPLLETR inst).pairs ++
        encUnary (planarSqrtSumToPLLETR inst).n ++
        encQFFormula (planarSqrtSumToPLLETR inst).formula := by
  obtain ⟨l⟩ := inst
  -- pairs
  have hpairs : encFinFun encIntVec2
      (fun i : Fin l.length => (⟨(l.get i).a, (l.get i).b, (l.get i).nonzero⟩ : IntVec2)) =
      encList encIntPair ((l.map toRawSqrtTerm).map Prod.snd) := by
    rw [encList_ofFn_eq]
    have hmap : (l.map toRawSqrtTerm).map Prod.snd =
        (List.finRange l.length).map (fun i => ((l.get i).a, (l.get i).b)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [toRawSqrtTerm]
    rw [hmap]
    exact encList_map_congr encIntVec2 encIntPair _ _ (fun _ => rfl) _
  -- term constraints
  have hterms : ((List.finRange l.length).map fun i =>
      QFFormula.and
        (.atom (.geZero (varPoly i)))
        (.atom (.eqZero (varSqSubConst i ((l.get i).a ^ 2 + (l.get i).b ^ 2))))).map
        encQFFormula =
      (List.range l.length).map
        (sqrtTermFormBits (List.range l.length) (l.map toRawSqrtTerm)) := by
    rw [map_range_eq_finRange l.length
      (sqrtTermFormBits (List.range l.length) (l.map toRawSqrtTerm)), List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, sqrtTermFormBits, getD_toRawSqrtTerm, toRawSqrtTerm,
      encQFFormula, encQFAtom, encSparsePoly, encList, varPoly, varSqSubConst,
      enc_singleVarMonomial_one, enc_singleVarMonomial_two, enc_constMonomial,
      rawAtomGeZeroBits, rawAtomEqZeroBits, sq]
  -- sum constraint
  have hsum : encQFFormula (.atom (.geZero (linearCombPoly fun i : Fin l.length => (l.get i).coeff))) =
      rawAtomGeZeroBits ((List.range l.length).map
        (sqrtLinMon (List.range l.length) (l.map toRawSqrtTerm))) := by
    rw [map_range_eq_finRange l.length
      (sqrtLinMon (List.range l.length) (l.map toRawSqrtTerm))]
    simp only [encQFFormula, encQFAtom, encSparsePoly, rawAtomGeZeroBits, linearCombPoly]
    congr 3
    exact encList_map_congr encSparseMonomial encRawMonomial _ _
      (fun i => by
        simp only [sqrtLinMon, getD_toRawSqrtTerm, toRawSqrtTerm, enc_singleVarMonomial_one]) _
  unfold sqrtSumBits planarSqrtSumToPLLETR
  simp only [List.length_map]
  rw [hpairs, ← hterms, ← hsum, ← encQFFormula_bigAnd]
  rfl

/-! ## Section 4: `sqrtSumBits` is polynomial-time computable -/

private abbrev SqrtCtx := List ℕ × List RawSqrtTerm

private abbrev encSqrtCtx : SqrtCtx → List Bool :=
  encProd (encList encNat) (encList encRawSqrtTerm)

private lemma sqrtTermFormBits_polyTM :
    PolyTM (encProd encSqrtCtx encNat) encBits
      (fun p : SqrtCtx × ℕ => sqrtTermFormBits p.1.1 p.1.2 p.2) := by
  let eD := encProd encSqrtCtx encNat
  have hR : PolyTM eD (encList encNat) (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hts : PolyTM eD (encList encRawSqrtTerm) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hi : PolyTM eD encNat (fun p => p.2) := PolyTM.snd
  have ht : PolyTM eD encRawSqrtTerm (fun p => p.1.2.getD p.2 (0, 0, 0)) :=
    PolyTM.comp₂ hts hi (PolyTM.listGetD splitEncRawSqrtTerm (0, 0, 0))
  have hab : PolyTM eD encIntPair (fun p => (p.1.2.getD p.2 (0, 0, 0)).2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp ht rawSqrtTerm_ab_polyTM)
  have ha : PolyTM eD encInt (fun p => (p.1.2.getD p.2 (0, 0, 0)).2.1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hab intPair_fst_polyTM)
  have hb : PolyTM eD encInt (fun p => (p.1.2.getD p.2 (0, 0, 0)).2.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hab intPair_snd_polyTM)
  have hc : PolyTM eD encInt (fun p =>
      -((p.1.2.getD p.2 (0, 0, 0)).2.1 * (p.1.2.getD p.2 (0, 0, 0)).2.1 +
        (p.1.2.getD p.2 (0, 0, 0)).2.2 * (p.1.2.getD p.2 (0, 0, 0)).2.2)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp
      (PolyTM.comp₂ (PolyTM.comp₂ ha ha PolyTM.intMul) (PolyTM.comp₂ hb hb PolyTM.intMul)
        PolyTM.intAdd)
      PolyTM.intNeg)
  have hone : PolyTM eD encInt (fun _ => (1 : ℤ)) := PolyTM.const eD encInt 1
  have hlin : PolyTM eD encRawMonomial (fun p => rawSmLinearR p.1.1 1 p.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun q : List ℕ × ℤ × ℕ => rawSmLinearR q.1 q.2.1 q.2.2)
        (PolyTM.pair hR (PolyTM.pair hone hi)) rawSmLinearR_polyTM)
  have hsq : PolyTM eD encRawMonomial (fun p => rawSmSqR p.1.1 1 p.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun q : List ℕ × ℤ × ℕ => rawSmSqR q.1 q.2.1 q.2.2)
        (PolyTM.pair hR (PolyTM.pair hone hi)) rawSmSqR_polyTM)
  have hconst : PolyTM eD encRawMonomial (fun p => rawSmConstR p.1.1
      (-((p.1.2.getD p.2 (0, 0, 0)).2.1 * (p.1.2.getD p.2 (0, 0, 0)).2.1 +
        (p.1.2.getD p.2 (0, 0, 0)).2.2 * (p.1.2.getD p.2 (0, 0, 0)).2.2))) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hR hc) rawSmConstR_polyTM)
  have hnil : PolyTM eD (encList encRawMonomial) (fun _ => []) :=
    PolyTM.listNil eD encRawMonomial
  have hl1 : PolyTM eD (encList encRawMonomial) (fun p => [rawSmLinearR p.1.1 1 p.2]) :=
    PolyTM.comp₂ hlin hnil (PolyTM.listCons encRawMonomial)
  have hl2 : PolyTM eD (encList encRawMonomial) (fun p => [rawSmSqR p.1.1 1 p.2,
      rawSmConstR p.1.1
        (-((p.1.2.getD p.2 (0, 0, 0)).2.1 * (p.1.2.getD p.2 (0, 0, 0)).2.1 +
          (p.1.2.getD p.2 (0, 0, 0)).2.2 * (p.1.2.getD p.2 (0, 0, 0)).2.2))]) :=
    PolyTM.comp₂ hsq (PolyTM.comp₂ hconst hnil (PolyTM.listCons encRawMonomial))
      (PolyTM.listCons encRawMonomial)
  have hge := PolyTM.comp (PolyTM.comp hl1 rawAtomGeZeroBits_polyTM) bits_of_encBits
  have heq := PolyTM.comp (PolyTM.comp hl2 rawAtomEqZeroBits_polyTM) bits_of_encBits
  have hform := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true
    (PolyTM.append_bits hge heq)))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (g := _root_.id) hform encBits_of_bits)

private lemma sqrtLinMon_polyTM :
    PolyTM (encProd encSqrtCtx encNat) encRawMonomial
      (fun p : SqrtCtx × ℕ => sqrtLinMon p.1.1 p.1.2 p.2) := by
  let eD := encProd encSqrtCtx encNat
  have hR : PolyTM eD (encList encNat) (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hts : PolyTM eD (encList encRawSqrtTerm) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hi : PolyTM eD encNat (fun p => p.2) := PolyTM.snd
  have ht : PolyTM eD encRawSqrtTerm (fun p => p.1.2.getD p.2 (0, 0, 0)) :=
    PolyTM.comp₂ hts hi (PolyTM.listGetD splitEncRawSqrtTerm (0, 0, 0))
  have hcoeff : PolyTM eD encInt (fun p => (p.1.2.getD p.2 (0, 0, 0)).1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp ht rawSqrtTerm_coeff_polyTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair hR (PolyTM.pair hcoeff hi)) rawSmLinearR_polyTM)

/-- `sqrtSumBits` is polynomial-time computable. -/
lemma sqrtSumBits_polyTM : PolyTM (encList encRawSqrtTerm) _root_.id sqrtSumBits := by
  let E := encList encRawSqrtTerm
  let eU : Unit → List Bool := fun _ => []
  have hlen : PolyTM E encNat List.length := PolyTM.listLen splitEncRawSqrtTerm
  have hbound : ∀ ts : List RawSqrtTerm,
      ts.length ≤ (Polynomial.X : Polynomial ℕ).eval (encList encRawSqrtTerm ts).length := by
    intro ts
    have := encList_length_ge encRawSqrtTerm ts
    simp only [Polynomial.eval_X]
    omega
  have hrange : PolyTM E (encList encNat) (fun ts => List.range ts.length) :=
    PolyTM.listRange hlen Polynomial.X hbound
  have hctx : PolyTM E encSqrtCtx (fun ts => (List.range ts.length, ts)) :=
    PolyTM.pair hrange (PolyTM.id E)
  -- term constraints
  have hforms : PolyTM E (encList encBits)
      (fun ts => (List.range ts.length).map (sqrtTermFormBits (List.range ts.length) ts)) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.pair hctx hrange)
        (PolyTM.listMap (f := fun (c : SqrtCtx) (i : ℕ) => sqrtTermFormBits c.1 c.2 i)
          splitEncNat sqrtTermFormBits_polyTM))
  have hbig : PolyTM E _root_.id
      (fun ts => rawBigAndBits
        ((List.range ts.length).map (sqrtTermFormBits (List.range ts.length) ts))) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (g := rawBigAndBits) hforms rawBigAndBits_polyTM)
  -- sum constraint
  have hmons : PolyTM E (encList encRawMonomial)
      (fun ts => (List.range ts.length).map (sqrtLinMon (List.range ts.length) ts)) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.pair hctx hrange)
        (PolyTM.listMap (f := fun (c : SqrtCtx) (i : ℕ) => sqrtLinMon c.1 c.2 i)
          splitEncNat sqrtLinMon_polyTM))
  have hsum : PolyTM E _root_.id
      (fun ts => rawAtomGeZeroBits
        ((List.range ts.length).map (sqrtLinMon (List.range ts.length) ts))) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := _root_.id)
        (PolyTM.comp (g := rawAtomGeZeroBits) hmons rawAtomGeZeroBits_polyTM) bits_of_encBits)
  have hformula := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true
    (PolyTM.append_bits hbig hsum)))
  -- pairs
  have hpairs : PolyTM E (encList encIntPair) (fun ts => ts.map Prod.snd) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun p : Unit × List RawSqrtTerm => p.2.map (fun t => t.2))
        (PolyTM.pair (PolyTM.const E eU ()) (PolyTM.id E))
        (PolyTM.listMap (f := fun (_ : Unit) (t : RawSqrtTerm) => t.2) splitEncRawSqrtTerm
          (PolyTM.comp PolyTM.snd rawSqrtTerm_ab_polyTM)))
  have hpairsBits : PolyTM E _root_.id (fun ts => encList encIntPair (ts.map Prod.snd)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (g := encList encIntPair) hpairs
      (PolyTM.reindex (ea := encList encIntPair) (eb := _root_.id) (f := encList encIntPair)
        (fun _ => rfl)))
  -- the two copies of the length
  have hnatBits : PolyTM E _root_.id (fun ts => encNat ts.length) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := encNat) hlen
        (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))
  have hunaryBits : PolyTM E _root_.id (fun ts => encUnary ts.length) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := encUnary) (PolyTM.natToUnary hlen Polynomial.X hbound)
        (PolyTM.reindex (ea := encUnary) (eb := _root_.id) (f := encUnary) (fun _ => rfl)))
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.append_bits (PolyTM.append_bits (PolyTM.append_bits hnatBits hpairsBits) hunaryBits)
      hformula)

/-! ## Section 5: The reduction map -/

/-- The reduction map `planarSqrtSumToPLLETR` is computed by a polynomial-time Turing machine;
the output is the standard PLL-ETR encoding (`encodePLLETRStd`, unfolded). -/
theorem planarSqrtSumToPLLETR_polyTM_bits :
    PolyTM encodePlanarSqrtSum _root_.id
      (fun inst : PlanarSqrtSumInstance =>
        encNat (planarSqrtSumToPLLETR inst).m ++
          encFinFun encIntVec2 (planarSqrtSumToPLLETR inst).pairs ++
          encUnary (planarSqrtSumToPLLETR inst).n ++
          encQFFormula (planarSqrtSumToPLLETR inst).formula) := by
  obtain ⟨m⟩ := sqrtSumBits_polyTM
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun inst => ?_⟩⟩
  have hin := encodePlanarSqrtSum_eq_raw inst
  have hout := sqrtSumBits_eq inst
  have h := m.outputsFun (inst.terms.map toRawSqrtTerm)
  rw [← hin] at h
  simp only [_root_.id] at h ⊢
  rw [← hout]
  exact h

#print axioms planarSqrtSumToPLLETR_polyTM_bits

end ConnLean
