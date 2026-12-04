import ConnLean.Variants.VariantUpperTM2AlignA
import ConnLean.Variants.VariantUpperTM2AlignB
import ConnLean.TM2Triangulate

/-!
# End-to-End Polynomial-Time `TM2` Computability of `variantNormToPLLETR` & `variantToPLLETR`

Combines `VariantUpperTM2Base`, `VariantUpperTM2FormA`, `VariantUpperTM2FormB`,
`VariantUpperTM2Align`, `VariantUpperTM2AlignA`, and `VariantUpperTM2AlignB` to establish:
- `variantNormToPLLETR_polyTM_std`
- `variantToPLLETR_polyTM_std`
-/

namespace ConnLean

/-- Full raw formula bit-list for `variantNormFormula allowRefl reqSimple N` on `P : RawVFParams`. -/
def rawVariantNormFormulaBits (allowRefl reqSimple : Bool) (P : RawVFParams) : List Bool :=
  rawAndBits (rawBigAndBits (rawBoolSignFs P))
  (rawAndBits (rawBigAndBits (rawReflFs allowRefl P))
  (rawAndBits (rawBigAndBits (rawOneHotFs P))
  (rawAndBits (rawBigAndBits (rawTreeFs P))
  (rawAndBits (rawBigAndBits (rawZFs P))
  (rawAndBits (rawBigAndBits (rawMatrixRowsFs P))
  (rawAndBits (rawBigAndBits (rawCertLinearFs P))
  (rawAndBits (rawBigAndBits (rawYTreeFs P))
  (rawAndBits (rawBigAndBits (rawIneqFs P))
              (rawBigAndBits (rawCycleFs reqSimple P))))))))))

lemma rawVariantNormFormulaBits_polyTM (allowRefl reqSimple : Bool) :
    PolyTM encRawVFParams _root_.id (rawVariantNormFormulaBits allowRefl reqSimple) := by
  let andE {f g : RawVFParams → List Bool}
      (hf : PolyTM encRawVFParams encBits f) (hg : PolyTM encRawVFParams encBits g) :
      PolyTM encRawVFParams encBits (fun P => rawAndBits (f P) (g P)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf hg rawAndBits_polyTM)
  have f0 := PolyTM.comp rawBoolSignFs_polyTM rawBigAndBitsE_polyTM
  have f1 := PolyTM.comp (rawReflFs_polyTM allowRefl) rawBigAndBitsE_polyTM
  have f2 := PolyTM.comp rawOneHotFs_polyTM rawBigAndBitsE_polyTM
  have f3 := PolyTM.comp rawTreeFs_polyTM rawBigAndBitsE_polyTM
  have f4 := PolyTM.comp rawZFs_polyTM rawBigAndBitsE_polyTM
  have f5 := PolyTM.comp rawMatrixRowsFs_polyTM rawBigAndBitsE_polyTM
  have f6 := PolyTM.comp rawCertLinearFs_polyTM rawBigAndBitsE_polyTM
  have f7 := PolyTM.comp rawYTreeFs_polyTM rawBigAndBitsE_polyTM
  have f8 := PolyTM.comp rawIneqFs_polyTM rawBigAndBitsE_polyTM
  have f9 := PolyTM.comp (rawCycleFs_polyTM reqSimple) rawBigAndBitsE_polyTM
  have hall : PolyTM encRawVFParams encBits (rawVariantNormFormulaBits allowRefl reqSimple) :=
    PolyTM.of_eq (fun _ => rfl)
      (andE f0 (andE f1 (andE f2 (andE f3 (andE f4 (andE f5 (andE f6 (andE f7 (andE f8 f9)))))))))
  exact PolyTM.of_eq (fun _ => rfl)
    (@PolyTM.comp _ _ _ encRawVFParams encBits _root_.id
      (rawVariantNormFormulaBits allowRefl reqSimple) _root_.id hall bits_of_encBits)

theorem enc_variantNormFormula_eq_raw (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) :
    encQFFormula (variantNormFormula allowRefl reqSimple N) =
      rawVariantNormFormulaBits allowRefl reqSimple (rawParamsOf N) := by
  unfold variantNormFormula rawVariantNormFormulaBits
  simp only [encQFFormula, rawAndBits, rawBigAndBits_eq_vfBigAnd,
    enc_boolSignFs_eq_raw, enc_reflFs_eq_raw, enc_oneHotFs_eq_raw,
    enc_treeFs_eq_raw, enc_zFs_eq_raw, enc_matrixRowsFs_eq_raw,
    enc_certLinearFs_eq_raw, enc_yTreeFs_eq_raw, enc_ineqFs_eq_raw,
    enc_cycleFs_eq_raw]

/-- Full `encodePLLETRStd` bit-list built from `P : RawVFParams`. -/
def rawVariantNormPLLETRStdBits (allowRefl reqSimple : Bool) (P : RawVFParams) : List Bool :=
  encNat (1 + vfM P) ++
  encList encGaussianInt ((⟨1, 0⟩ : GaussianInt) :: (vfAllEdges P).map rawEdgeVec) ++
  encUnary (vfVarRange P).length ++
  rawVariantNormFormulaBits allowRefl reqSimple P

lemma rawVariantNormPLLETRStdBits_polyTM (allowRefl reqSimple : Bool) :
    PolyTM encRawVFParams _root_.id (rawVariantNormPLLETRStdBits allowRefl reqSimple) := by
  let eU : Unit → List Bool := fun _ => []
  have hm : PolyTM encRawVFParams encNat (fun P => 1 + vfM P) :=
    PolyTM.comp₂ (PolyTM.const _ encNat 1) vfM_polyTM PolyTM.natAdd
  have heVecs : PolyTM encRawVFParams (encList encGaussianInt)
      (fun P => (vfAllEdges P).map rawEdgeVec) := by
    have hstep : PolyTM (encProd eU encRawIntEdge) encGaussianInt (fun q => rawEdgeVec q.2) :=
      PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawIntEdge)) rawEdgeVec_polyTM
    have hm1 := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) vfAllEdges_polyTM)
      (PolyTM.listMap splitEncRawIntEdge (f := fun (_ : Unit) e => rawEdgeVec e) hstep)
    exact PolyTM.of_eq (fun _ => rfl) hm1
  have hpairs : PolyTM encRawVFParams (encList encGaussianInt)
      (fun P => (⟨1, 0⟩ : GaussianInt) :: (vfAllEdges P).map rawEdgeVec) :=
    PolyTM.comp₂ (PolyTM.const _ encGaussianInt ⟨1, 0⟩) heVecs (PolyTM.listCons encGaussianInt)
  have hvarLen : PolyTM encRawVFParams encNat (fun P => (vfVarRange P).length) :=
    PolyTM.comp vfVarRange_polyTM (PolyTM.listLen splitEncNat)
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly vfVarRange_polyTM
  have hnU : PolyTM encRawVFParams encUnary (fun P => (vfVarRange P).length) :=
    PolyTM.natToUnary hvarLen Q (fun P => by
      have h1 := encList_length_ge encNat (vfVarRange P)
      have h2 := hQ P
      omega)
  have hmBits : PolyTM encRawVFParams _root_.id (fun P => encNat (1 + vfM P)) :=
    PolyTM.comp hm (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
  have hpairsBits : PolyTM encRawVFParams _root_.id
      (fun P => encList encGaussianInt ((⟨1, 0⟩ : GaussianInt) :: (vfAllEdges P).map rawEdgeVec)) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp' hpairs (PolyTM.reindex (ea := encList encGaussianInt) (eb := _root_.id)
        (f := encList encGaussianInt) (fun _ => rfl)))
  have hnBits : PolyTM encRawVFParams _root_.id (fun P => encUnary (vfVarRange P).length) :=
    PolyTM.comp hnU (PolyTM.reindex (ea := encUnary) (eb := _root_.id) (f := encUnary) (fun _ => rfl))
  have hfBits := rawVariantNormFormulaBits_polyTM allowRefl reqSimple
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.append_bits
      (PolyTM.append_bits (PolyTM.append_bits hmBits hpairsBits) hnBits)
      hfBits)

theorem encodePLLETRStd_variantNormToPLLETR_eq_raw (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) :
    encodePLLETRStd (variantNormToPLLETR allowRefl reqSimple N) =
      rawVariantNormPLLETRStdBits allowRefl reqSimple (rawParamsOf N) := by
  unfold encodePLLETRStd rawVariantNormPLLETRStdBits
  have hm : encNat (variantNormToPLLETR allowRefl reqSimple N).m =
      encNat (1 + vfM (rawParamsOf N)) := by
    rw [vfM_eq]; rfl
  have hn : encUnary (variantNormToPLLETR allowRefl reqSimple N).n =
      encUnary (vfVarRange (rawParamsOf N)).length := by
    rw [vfVarRange_eq, List.length_range]; rfl
  have hf : encQFFormula (variantNormToPLLETR allowRefl reqSimple N).formula =
      rawVariantNormFormulaBits allowRefl reqSimple (rawParamsOf N) :=
    enc_variantNormFormula_eq_raw allowRefl reqSimple N
  exact congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) hm (enc_variantNormPairs_eq_raw allowRefl reqSimple N))
      hn)
    hf

/-- **`variantNormToPLLETR` in `PolyTM` (under `encodePLLETRStd`)**:
For every `(allowRefl, reqSimple) : Bool × Bool`, `variantNormToPLLETR allowRefl reqSimple`
is computable in polynomial time by a Mathlib `TM2` Turing machine. -/
theorem variantNormToPLLETR_polyTM_std (allowRefl reqSimple : Bool) :
    PolyTM encodeNormalizedConn encodePLLETRStd (variantNormToPLLETR allowRefl reqSimple) := by
  have hraw := PolyTM.comp buildRawVFParams_polyTM
    (rawVariantNormPLLETRStdBits_polyTM allowRefl reqSimple)
  obtain ⟨m⟩ := hraw
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun N => ?_⟩⟩
  rw [encodeNormalizedConn_eq_vfRaw N, encodePLLETRStd_variantNormToPLLETR_eq_raw allowRefl reqSimple N]
  exact m.outputsFun (vfNormConnToRaw N)

/-- **`variantToPLLETR` in `PolyTM` (under `encodePLLETRStd`)**:
For every `(allowRefl, reqSimple) : Bool × Bool`, `variantToPLLETR allowRefl reqSimple`
is computable in polynomial time by a Mathlib `TM2` Turing machine. -/
theorem variantToPLLETR_polyTM_std (allowRefl reqSimple : Bool) :
    PolyTM encodeConn encodePLLETRStd (variantToPLLETR allowRefl reqSimple) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp normalizeConn_polyTM (variantNormToPLLETR_polyTM_std allowRefl reqSimple))

end ConnLean
