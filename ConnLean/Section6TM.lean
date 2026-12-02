import ConnLean.TM2Main
import ConnLean.Section6
import ConnLean.NPTM
import ConnLean.NPTMClosure
import ConnLean.Section6Encoding
import ConnLean.TM2SqrtSumToPLLETR
import ConnLean.TM2SatToPLLETR
import ConnLean.TM2WeakRowNP
import ConnLean.TM2SqrtSumToPosSLP
import ConnLean.TM2TranslationsNP

/-!
# Section 6 over Mathlib's polynomial-time Turing machines

The statements of `ConnLean/Section6.lean` use `PolyManyOne`, `InNP` and `InNPOracle`, which bound
only the *sizes* of outputs, witnesses and oracle queries.  This file restates the
root-sign corollary and translations-only `NP` membership with every reduction and every verifier
computed by a Mathlib `Turing.TM2ComputableInPolyTime` machine (`PolyTimeTMReduction`, `InNPTM`,
`InNPOracleTM` of `ConnLean/NPTM.lean`), over the binary encodings `encodeConn`,
`encodePlanarSqrtSum`, `encodeCNF`, `encodeSLP`.

* `planarSqrtSum_le_conn_tm` — `PlanarSqrtSum ⪯ₘ CONN`.
* `conn_in_np_planarSqrtSum_tm` — `CONN ∈ NP^{PlanarSqrtSum}`.
* `conn_in_np_iff_tm` — `CONN ∈ NP ↔ PlanarSqrtSum ∈ NP`.
* `sat_le_conn_tm` — `SAT ⪯ₘ CONN` (`NP`-hardness).
* `conn_in_np_posSLP_tm` — `CONN ∈ NP^{PosSLP}`.
* `translations_in_np_tm` — translations-only `CONN ∈ NP` (defined in `ConnLean.TM2TranslationsNP`).
-/

open private toWeakRowSystem_numInputs_le from ConnLean.TM2LowerAlg

namespace ConnLean

/-- Composition of polynomial-time Turing-machine many-one reductions. -/
noncomputable def PolyTimeTMReduction.trans {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {A : α → Prop} {B : β → Prop} {C : γ → Prop}
    (r₁ : PolyTimeTMReduction ea eb A B) (r₂ : PolyTimeTMReduction eb ec B C) :
    PolyTimeTMReduction ea ec A C where
  map := r₂.map ∘ r₁.map
  correct x := (r₁.correct x).trans (r₂.correct _)
  polyTime := Classical.choice (PolyTM.comp ⟨r₁.polyTime⟩ ⟨r₂.polyTime⟩)

/-- A machine that writes the bit-string `encodePLLETRStd (f x)` computes `f`. -/
private lemma polyTM_plletrStd_of_bits {α : Type} {ea : α → List Bool} {f : α → PLLETRInstance}
    (h : PolyTM ea _root_.id (fun x => encNat (f x).m ++ encFinFun encIntVec2 (f x).pairs ++
      encUnary (f x).n ++ encQFFormula (f x).formula)) :
    PolyTM ea encodePLLETRStd f := by
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => m.outputsFun x⟩⟩

/-! ## `PlanarSqrtSum ⪯ₘ CONN` and `SAT ⪯ₘ CONN` -/

/-- `PlanarSqrtSum ⪯ₘ PLL-ETR` by a polynomial-time Turing machine. -/
noncomputable def planarSqrtSum_le_plletr_tm :
    PolyTimeTMReduction encodePlanarSqrtSum encodePLLETRStd
      PlanarSqrtSum.Accepted PLLETR.Accepted where
  map := planarSqrtSumToPLLETR
  correct inst := (cor_planarSqrtSum_le_PLLETR inst).symm
  polyTime := Classical.choice (polyTM_plletrStd_of_bits planarSqrtSumToPLLETR_polyTM_bits)

/-- **Root-sign corollary (a), Turing-machine form**: `PlanarSqrtSum ⪯ₘ CONN`. -/
noncomputable def planarSqrtSum_le_conn_tm :
    PolyTimeTMReduction encodePlanarSqrtSum encodeConn PlanarSqrtSum.Accepted CONN.Accepted :=
  planarSqrtSum_le_plletr_tm.trans plletr_le_conn_tm

/-- `SAT ⪯ₘ PLL-ETR` by a polynomial-time Turing machine. -/
noncomputable def sat_le_plletr_tm :
    PolyTimeTMReduction encodeCNF encodePLLETRStd CNF.Satisfiable PLLETR.Accepted where
  map := cnfToPLLETR
  correct φ := (cor_sat_le_PLLETR φ).symm
  polyTime := Classical.choice (polyTM_plletrStd_of_bits cnfToPLLETR_polyTM_bits)

/-- **Root-sign corollary (NP-hardness), Turing-machine form**: `SAT ⪯ₘ CONN`. -/
noncomputable def sat_le_conn_tm :
    PolyTimeTMReduction encodeCNF encodeConn CNF.Satisfiable CONN.Accepted :=
  sat_le_plletr_tm.trans plletr_le_conn_tm

/-! ## `CONN ∈ NP^{PlanarSqrtSum}` -/

/-- `PLL-ETR ∈ NP^{PlanarSqrtSum}`: guess the Boolean inputs of the normal-form circuit and ask
the oracle for the sign of each row. -/
theorem plletr_in_np_planarSqrtSum_tm :
    InNPOracleTM encodePLLETRStd encodePlanarSqrtSum PLLETR.Accepted PlanarSqrtSum.Accepted := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly toWeakRowSystem_polyTM_std
  exact inNPOracleTM_of_weakRow toWeakRowSystem toWeakRowSystem_polyTM_std Q
    (fun X => le_trans (toWeakRowSystem_numInputs_le X) (hQ X))
    (fun X => (normalForm_accepted_iff X).symm)

/-- **Root-sign corollary (b), Turing-machine form**: `CONN ∈ NP^{PlanarSqrtSum}`. -/
theorem conn_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONN.Accepted PlanarSqrtSum.Accepted :=
  InNPOracleTM.of_reduction conn_le_plletr_tm plletr_in_np_planarSqrtSum_tm

/-! ## `CONN ∈ NP ↔ PlanarSqrtSum ∈ NP` -/

private lemma splitEncPlanarSqrtSumTerm : HasPolySplitter encPlanarSqrtSumTerm := by
  have h : HasPolySplitter (fun p : ℤ × (ℤ × ℤ) => encInt p.1 ++ (encInt p.2.1 ++ encInt p.2.2)) :=
    splitEncInt.append (splitEncInt.append splitEncInt)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time,
    fun p => m.outputsFun ((p.1.coeff, (p.1.a, p.1.b)), p.2)⟩⟩

/-- The encoding of `PlanarSqrtSum` instances has a polynomial-time splitter. -/
lemma splitEncodePlanarSqrtSum : HasPolySplitter encodePlanarSqrtSum := by
  have h : HasPolySplitter (encList encPlanarSqrtSumTerm) := splitEncList splitEncPlanarSqrtSumTerm
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun (p.1.terms, p.2)⟩⟩

/-- **Root-sign corollary (c), Turing-machine form**: `CONN ∈ NP ↔ PlanarSqrtSum ∈ NP`. -/
theorem conn_in_np_iff_tm :
    InNPTM encodeConn CONN.Accepted ↔ InNPTM encodePlanarSqrtSum PlanarSqrtSum.Accepted :=
  ⟨fun h => InNPTM.of_reduction planarSqrtSum_le_conn_tm h,
   fun h => InNPOracleTM.to_inNP splitEncodePlanarSqrtSum conn_in_np_planarSqrtSum_tm h⟩

/-- **Root-sign corollary (`∃ℝ` barrier), Turing-machine form**: every problem that reduces to
`CONN` lies in `NP^{PlanarSqrtSum}`. -/
theorem in_np_planarSqrtSum_of_le_conn_tm {γ : Type} {ec : γ → List Bool} (E : γ → Prop)
    (hred : PolyTimeTMReduction ec encodeConn E CONN.Accepted) :
    InNPOracleTM ec encodePlanarSqrtSum E PlanarSqrtSum.Accepted :=
  InNPOracleTM.of_reduction hred conn_in_np_planarSqrtSum_tm

/-! ## `CONN ∈ NP^{PosSLP}` -/

/-- **Root-sign corollary, Turing-machine form**: `CONN ∈ NP^{PosSLP}`. -/
theorem conn_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONN.Accepted PosSLP.Accepted :=
  InNPOracleTM.map_oracle splitEncodePlanarSqrtSum conn_in_np_planarSqrtSum_tm
    planarSqrtSum_le_posSLP_tm

/-- **Root-sign corollary (`∃ℝ` barrier), `PosSLP` form**: every problem that reduces to `CONN`
lies in `NP^{PosSLP}`. -/
theorem in_np_posSLP_of_le_conn_tm {γ : Type} {ec : γ → List Bool} (E : γ → Prop)
    (hred : PolyTimeTMReduction ec encodeConn E CONN.Accepted) :
    InNPOracleTM ec encodeSLP E PosSLP.Accepted :=
  InNPOracleTM.of_reduction hred conn_in_np_posSLP_tm

end ConnLean

#print axioms ConnLean.planarSqrtSum_le_conn_tm
#print axioms ConnLean.sat_le_conn_tm
#print axioms ConnLean.conn_in_np_planarSqrtSum_tm
#print axioms ConnLean.conn_in_np_iff_tm
#print axioms ConnLean.conn_in_np_posSLP_tm
#print axioms ConnLean.translations_in_np_tm
