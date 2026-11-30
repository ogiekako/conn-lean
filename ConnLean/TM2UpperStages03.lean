import ConnLean.TM2UpperComb

/-!
# Stages 0–3 of `connToRowSystemPoly` in `PolyTM`

Implements raw `PolyTM` versions of:
- Stage 0: `buildBaseTables`
- Stage 1: `buildTreeCheck`
- Stage 2: `buildStdZCheck`
- Stage 3: `buildKappaAlphaCheck`
and proves exact `ofCB` agreement with `PolyWit`.
-/

namespace ConnLean

/-! ## Section 1: Witness-Wire & `RawParams` Length Bounds -/

lemma encNat_add_bitLen_le (a b : ℕ) : (encNat (a + b)).length ≤ 2 * (natBitLen a + natBitLen b) + 5 := by
  have h1 := encNat_length_le (a + b)
  have h2 := natBitLen_add_le_up a b
  omega

lemma encNat_add_mul_le (a b c d : ℕ) :
    (encNat (a + b * c + d)).length ≤ 2 * (natBitLen a + natBitLen b + natBitLen c + natBitLen d) + 11 := by
  have h1 := encNat_length_le (a + b * c + d)
  have h2 := natBitLen_add_le_up (a + b * c) d
  have h3 := natBitLen_add_le_up a (b * c)
  have h4 := natBitLen_mul_le_tri b c
  omega

lemma rawSliceWires_mem_le (off : ℕ) (wRange : List ℕ) {w : ℕ} (hw : w ∈ rawSliceWires off wRange) :
    (encNat w).length ≤ 2 * (natBitLen off + (encList encNat wRange).length) + 5 := by
  rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
  have h1 := encNat_add_bitLen_le off i
  have h2 := le_trans (natBitLen_le_encNat_length i) (encA_le_encList encNat hi)
  omega

lemma rawSignExtWires_mem_le (off w0 : ℕ) (wRange : List ℕ) {w : ℕ}
    (hw : w ∈ rawSignExtWires off w0 wRange) :
    (encNat w).length ≤ 2 * (natBitLen off + natBitLen w0 + (encList encNat wRange).length) + 5 := by
  rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
  split_ifs
  · have h1 := encNat_add_bitLen_le off i
    have h2 := le_trans (natBitLen_le_encNat_length i) (encA_le_encList encNat hi)
    omega
  · have h1 := encNat_add_bitLen_le off (w0 - 1)
    have h2 : natBitLen (w0 - 1) ≤ natBitLen w0 := natBitLen_mono_up (by omega)
    omega

lemma rawZeroExtWires_mem_le (off w0 zW : ℕ) (wRange : List ℕ) {w : ℕ}
    (hw : w ∈ rawZeroExtWires off w0 zW wRange) :
    (encNat w).length ≤ max (encNat zW).length (2 * (natBitLen off + (encList encNat wRange).length) + 5) := by
  rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
  split_ifs
  · have h1 := encNat_add_bitLen_le off i
    have h2 := le_trans (natBitLen_le_encNat_length i) (encA_le_encList encNat hi)
    omega
  · exact le_max_left _ _

-- Uniform length bounds for `RawParams` fields against `(encRawParams P).length`:
lemma rp_enc_le_left {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (ea p.1).length ≤ (encProd ea eb p).length := left_le_encProd_length ea eb p
lemma rp_enc_le_right {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (eb p.2).length ≤ (encProd ea eb p).length := right_le_encProd_length ea eb p

lemma rp_scalars_le (P : RawParams) :
    natBitLen (rpN P) ≤ (encRawParams P).length ∧
    natBitLen (rpM P) ≤ (encRawParams P).length ∧
    natBitLen (rpP P) ≤ (encRawParams P).length ∧
    natBitLen (rpK P) ≤ (encRawParams P).length ∧
    natBitLen (rpD P) ≤ (encRawParams P).length ∧
    natBitLen (rpBz P) ≤ (encRawParams P).length ∧
    natBitLen (rpBx P) ≤ (encRawParams P).length ∧
    natBitLen (rpW P) ≤ (encRawParams P).length ∧
    natBitLen (rpWN P) ≤ (encRawParams P).length ∧
    natBitLen (rpWM P) ≤ (encRawParams P).length ∧
    natBitLen (rpWK P) ≤ (encRawParams P).length := by
  have h1 : (encRawScalars P.1).length ≤ (encRawParams P).length := left_le_encProd_length _ _ P
  have h11 : (encProd encRawDims encRawWidths P.1.1).length ≤ (encRawParams P).length :=
    le_trans (left_le_encProd_length _ _ P.1) h1
  have hD : (encRawDims P.1.1.1).length ≤ (encRawParams P).length :=
    le_trans (left_le_encProd_length _ _ P.1.1) h11
  have hW : (encRawWidths P.1.1.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.1.1) h11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hD))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hD))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hD)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hD)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hD)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hW))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hW))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hW)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hW)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hW)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hW)))

lemma rp_offs_le (P : RawParams) :
    natBitLen (rpOffDepth P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffPEdge P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffCEdge P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffZRe P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffZIm P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffKappa P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffAlpha P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffOwner P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffSide P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffRows P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffDelta P) ≤ (encRawParams P).length ∧
    natBitLen (rpOffX P) ≤ (encRawParams P).length := by
  have h1 : (encRawScalars P.1).length ≤ (encRawParams P).length := left_le_encProd_length _ _ P
  have h12 : (encProd encRawOffs1 encRawOffs2 P.1.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.1) h1
  have hO1 : (encRawOffs1 P.1.2.1).length ≤ (encRawParams P).length :=
    le_trans (left_le_encProd_length _ _ P.1.2) h12
  have hO2 : (encRawOffs2 P.1.2.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.1.2) h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hO1))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hO1))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO1)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO1)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO1)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO1)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hO2))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hO2))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO2)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO2)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO2)))
  · exact le_trans (natBitLen_le_encNat_length _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hO2)))

lemma rp_ranges_le (P : RawParams) :
    (encList encNat (rpNRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpN1Range P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpMRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpPRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpKRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpDRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpWRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpWNRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpWMRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpWKRange P)).length ≤ (encRawParams P).length ∧
    (encList encNat (rpW2Range P)).length ≤ (encRawParams P).length := by
  have hR : (encRawRanges P.2.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.2) (right_le_encProd_length _ _ P)
  have hR1 : (encRawRng1 P.2.2.1).length ≤ (encRawParams P).length :=
    le_trans (left_le_encProd_length _ _ P.2.2) hR
  have hR23 : (encProd encRawRng2 encRawRng3 P.2.2.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.2.2) hR
  have hR2 : (encRawRng2 P.2.2.2.1).length ≤ (encRawParams P).length :=
    le_trans (left_le_encProd_length _ _ P.2.2.2) hR23
  have hR3 : (encRawRng3 P.2.2.2.2).length ≤ (encRawParams P).length :=
    le_trans (right_le_encProd_length _ _ P.2.2.2) hR23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR1)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR1)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hR1)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hR1)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR2)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR2)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hR2)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ _) hR2)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR3)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ _) hR3)
  · exact le_trans (right_le_encProd_length _ _ _) hR3

lemma rp_range_lens_le (P : RawParams) :
    (rpNRange P).length ≤ (encRawParams P).length ∧
    (rpN1Range P).length ≤ (encRawParams P).length ∧
    (rpMRange P).length ≤ (encRawParams P).length ∧
    (rpPRange P).length ≤ (encRawParams P).length ∧
    (rpKRange P).length ≤ (encRawParams P).length ∧
    (rpDRange P).length ≤ (encRawParams P).length ∧
    (rpWRange P).length ≤ (encRawParams P).length ∧
    (rpWNRange P).length ≤ (encRawParams P).length ∧
    (rpWMRange P).length ≤ (encRawParams P).length ∧
    (rpWKRange P).length ≤ (encRawParams P).length ∧
    (rpW2Range P).length ≤ (encRawParams P).length := by
  have h := rp_ranges_le P
  exact ⟨Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.2.2.2.2.1),
    Nat.le_of_succ_le (le_trans (encList_length_ge encNat _) h.2.2.2.2.2.2.2.2.2.2)⟩

/-! ## Section 2: Stage 0 (`rawBuildBaseTables`) -/

abbrev RawBT1 := (ℕ × List (List ℕ)) × (List (List ℕ) × List (List ℕ))
abbrev RawBT2 := (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List ℕ))
abbrev RawBT3 := List (List ℕ) × List (List ℕ)
abbrev RawBaseTables := RawCB × (RawBT1 × (RawBT2 × RawBT3))

def encRawBT1 : RawBT1 → List Bool :=
  encProd (encProd encNat (encList (encList encNat))) (encProd (encList (encList encNat)) (encList (encList encNat)))
def encRawBT2 : RawBT2 → List Bool :=
  encProd (encProd (encList (encList encNat)) (encList (encList encNat)))
          (encProd (encList (encList encNat)) (encList (encList encNat)))
def encRawBT3 : RawBT3 → List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))
def encRawBaseTables : RawBaseTables → List Bool :=
  encProd encRawCB (encProd encRawBT1 (encProd encRawBT2 encRawBT3))

abbrev btCB (bt : RawBaseTables) : RawCB := bt.1
abbrev btFalseW (bt : RawBaseTables) : ℕ := bt.2.1.1.1
abbrev btEdgeOffW (bt : RawBaseTables) : List (List ℕ) := bt.2.1.1.2
abbrev btEdgeEndW (bt : RawBaseTables) : List (List ℕ) := bt.2.1.2.1
abbrev btEAReW (bt : RawBaseTables) : List (List ℕ) := bt.2.1.2.2
abbrev btEAImW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.1.1.1
abbrev btEBReW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.1.1.2
abbrev btEBImW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.1.2.1
abbrev btEVReW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.1.2.2
abbrev btEVImW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.2.1
abbrev btENSqW (bt : RawBaseTables) : List (List ℕ) := bt.2.2.2.2

lemma btCB_polyTM : PolyTM encRawBaseTables encRawCB btCB := PolyTM.fst
lemma btFalseW_polyTM : PolyTM encRawBaseTables encNat btFalseW :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
lemma btEdgeOffW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEdgeOffW :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
lemma btEdgeEndW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEdgeEndW :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
lemma btEAReW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEAReW :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
lemma btEAImW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEAImW :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma btEBReW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEBReW :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma btEBImW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEBImW :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma btEVReW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEVReW :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma btEVImW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btEVImW :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
lemma btENSqW_polyTM : PolyTM encRawBaseTables (encList (encList encNat)) btENSqW :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))

lemma bt_fields_le (bt : RawBaseTables) :
    (encNat (btFalseW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEdgeOffW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEdgeEndW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEAReW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEAImW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEBReW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEBImW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEVReW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btEVImW bt)).length ≤ (encRawBaseTables bt).length ∧
    (encList (encList encNat) (btENSqW bt)).length ≤ (encRawBaseTables bt).length := by
  have hS : (encProd encRawBT1 (encProd encRawBT2 encRawBT3) bt.2).length ≤ (encRawBaseTables bt).length :=
    right_le_encProd_length _ _ bt
  have h1 : (encRawBT1 bt.2.1).length ≤ (encRawBaseTables bt).length :=
    le_trans (left_le_encProd_length _ _ bt.2) hS
  have h23 : (encProd encRawBT2 encRawBT3 bt.2.2).length ≤ (encRawBaseTables bt).length :=
    le_trans (right_le_encProd_length _ _ bt.2) hS
  have h2 : (encRawBT2 bt.2.2.1).length ≤ (encRawBaseTables bt).length :=
    le_trans (left_le_encProd_length _ _ bt.2.2) h23
  have h3 : (encRawBT3 bt.2.2.2).length ≤ (encRawBaseTables bt).length :=
    le_trans (right_le_encProd_length _ _ bt.2.2) h23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ bt.2.1) h1)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ bt.2.1) h1)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ bt.2.1) h1)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ bt.2.1) h1)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ bt.2.2.1) h2)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (left_le_encProd_length _ _ bt.2.2.1) h2)
  · exact le_trans (left_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ bt.2.2.1) h2)
  · exact le_trans (right_le_encProd_length _ _ _) (le_trans (right_le_encProd_length _ _ bt.2.2.1) h2)
  · exact le_trans (left_le_encProd_length _ _ bt.2.2.2) h3
  · exact le_trans (right_le_encProd_length _ _ bt.2.2.2) h3

def rawBuildBaseTables (P : RawParams) : RawBaseTables :=
  let cb0 : RawCB := ((rpWit P, 0), [])
  let rF := rcbConst cb0 false
  let rOff := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbConstVec t.2.1 (rpWMRange t.1) ((rpEdgeOffs t.1).getD t.2.2 0)) P rF.1 (rpNRange P)
  let rEnd := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbConstVec t.2.1 (rpWMRange t.1) ((rpEdgeEnds t.1).getD t.2.2 0)) P rOff.1 (rpNRange P)
  let rARe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).1.re) P rEnd.1 (rpMRange P)
  let rAIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).1.im) P rARe.1 (rpMRange P)
  let rBRe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).2.re) P rAIm.1 (rpMRange P)
  let rBIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).2.im) P rBRe.1 (rpMRange P)
  let rVRe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    let e := (rpAllEdges t.1).getD t.2.2 (0, 0)
    rcbIntConst t.2.1 (rpWRange t.1) (e.2.re - e.1.re)) P rBIm.1 (rpMRange P)
  let rVIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    let e := (rpAllEdges t.1).getD t.2.2 (0, 0)
    rcbIntConst t.2.1 (rpWRange t.1) (e.2.im - e.1.im)) P rVRe.1 (rpMRange P)
  let rNSq := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
    let e := (rpAllEdges t.1).getD t.2.2 (0, 0)
    let dx := e.2.re - e.1.re
    let dy := e.2.im - e.1.im
    rcbIntConst t.2.1 (rpWRange t.1) (dx * dx + dy * dy)) P rVIm.1 (rpMRange P)
  (rNSq.1, (((rF.2, rOff.2), (rEnd.2, rARe.2)), (((rAIm.2, rBRe.2), (rBIm.2, rVRe.2)), (rVIm.2, rNSq.2))))

/-- Helper for `PolyTM` of constant-vector array builders in Stage 0. -/
private lemma rcbBuildIntConstArray_polyTM (f : RawParams × ℕ → ℤ)
    (hf : PolyTM (encProd encRawParams encNat) encInt f) :
    PolyTM (encProd encRawParams (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
        rcbIntConst t.2.1 (rpWRange t.1) (f (t.1, t.2.2))) p.1 p.2.1 p.2.2) := by
  let E := encProd encRawParams (encProd encRawCB encNat)
  have hstep : PolyTM E (encProd encRawCB (encList encNat))
      (fun t => rcbIntConst t.2.1 (rpWRange t.1) (f (t.1, t.2.2))) := by
    have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hres := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb (PolyTM.comp hP rpWRange_polyTM))
      (PolyTM.comp (PolyTM.pair hP hi) hf)) rcbIntConst_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hres
  exact rcbBuildVecArray_polyTM hstep Polynomial.X Polynomial.X (fun P c i Wlen _ hwf => by
    have hW := (rp_range_lens_le P).2.2.2.2.2.2.1
    simp only [Polynomial.eval_X] at hwf ⊢
    obtain ⟨e, hl, hm⟩ := rcbIntConst_extLen c (rpWRange P) (f (P, i)) (fun j hj => hwf j (by omega))
    exact ⟨e.mono hW le_rfl, by omega, hm⟩)

lemma rawBuildBaseTables_polyTM : PolyTM encRawParams encRawBaseTables rawBuildBaseTables := by
  have hcb0 : PolyTM encRawParams encRawCB (fun P => ((rpWit P, 0), [])) :=
    PolyTM.pair (PolyTM.pair rpWit_polyTM (PolyTM.const _ encNat 0)) (PolyTM.listNil _ encUpRawGate)
  have hrF := PolyTM.comp₂ hcb0 (PolyTM.const _ encBool false) rcbConst_polyTM
  -- Edge offset & end arrays
  let mkNatArr (getL : RawParams → List ℕ) (hgetL : PolyTM encRawParams (encList encNat) getL) :
      PolyTM (encProd encRawParams (encProd encRawCB (encList encNat)))
        (encProd encRawCB (encList (encList encNat)))
        (fun p => rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
          rcbConstVec t.2.1 (rpWMRange t.1) ((getL t.1).getD t.2.2 0)) p.1 p.2.1 p.2.2) := by
    let E := encProd encRawParams (encProd encRawCB encNat)
    have hstep : PolyTM E (encProd encRawCB (encList encNat))
        (fun t => rcbConstVec t.2.1 (rpWMRange t.1) ((getL t.1).getD t.2.2 0)) := by
      have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
      have hcb : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
      have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
      have hres := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb (PolyTM.comp hP rpWMRange_polyTM))
        (PolyTM.comp₂ (PolyTM.comp hP hgetL) hi (PolyTM.listGetD splitEncNat 0))) rcbConstVec_polyTM
      exact PolyTM.of_eq (fun _ => rfl) hres
    exact rcbBuildVecArray_polyTM hstep Polynomial.X Polynomial.X (fun P c i Wlen _ hwf => by
      have hWM := (rp_range_lens_le P).2.2.2.2.2.2.2.2.1
      simp only [Polynomial.eval_X] at hwf ⊢
      obtain ⟨e, hl, hm⟩ := rcbConstVec_extLen c (rpWMRange P) ((getL P).getD i 0) (fun j hj => hwf j (by omega))
      exact ⟨e.mono hWM le_rfl, by omega, hm⟩)
  have hrOff := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrF) rpNRange_polyTM))
    (mkNatArr rpEdgeOffs rpEdgeOffs_polyTM)
  have hrEnd := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrOff) rpNRange_polyTM))
    (mkNatArr rpEdgeEnds rpEdgeEnds_polyTM)
  -- Edge coordinate extractors on `encProd encRawParams encNat`
  let EPN := encProd encRawParams encNat
  have hEdge : PolyTM EPN encRawIntEdge (fun p => (rpAllEdges p.1).getD p.2 (0, 0)) :=
    PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpAllEdges_polyTM) PolyTM.snd (PolyTM.listGetD splitEncRawIntEdge (0, 0))
  have hEA : PolyTM EPN encGaussianInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).1) :=
    PolyTM.comp hEdge (splitEncGaussianInt.fst_concat (eb := encGaussianInt))
  have hEB : PolyTM EPN encGaussianInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).2) :=
    PolyTM.comp hEdge (splitEncGaussianInt.snd_concat (eb := encGaussianInt))
  have hAReF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).1.re) := PolyTM.comp hEA gIntRe_polyTM
  have hAImF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).1.im) := PolyTM.comp hEA gIntIm_polyTM
  have hBReF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).2.re) := PolyTM.comp hEB gIntRe_polyTM
  have hBImF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).2.im) := PolyTM.comp hEB gIntIm_polyTM
  have hVReF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).2.re - ((rpAllEdges p.1).getD p.2 (0, 0)).1.re) :=
    PolyTM.comp₂ hBReF hAReF PolyTM.intSub
  have hVImF : PolyTM EPN encInt (fun p => ((rpAllEdges p.1).getD p.2 (0, 0)).2.im - ((rpAllEdges p.1).getD p.2 (0, 0)).1.im) :=
    PolyTM.comp₂ hBImF hAImF PolyTM.intSub
  have hNSqF : PolyTM EPN encInt (fun p =>
      let e := (rpAllEdges p.1).getD p.2 (0, 0)
      let dx := e.2.re - e.1.re; let dy := e.2.im - e.1.im; dx * dx + dy * dy) :=
    PolyTM.comp₂ (PolyTM.comp₂ hVReF hVReF PolyTM.intMul) (PolyTM.comp₂ hVImF hVImF PolyTM.intMul) PolyTM.intAdd
  have hrARe := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrEnd) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hAReF)
  have hrAIm := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrARe) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hAImF)
  have hrBRe := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrAIm) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hBReF)
  have hrBIm := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrBRe) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hBImF)
  have hrVRe := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrBIm) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hVReF)
  have hrVIm := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrVRe) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hVImF)
  have hrNSq := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) (PolyTM.pair (PolyTM.fst_of hrVIm) rpMRange_polyTM))
    (rcbBuildIntConstArray_polyTM _ hNSqF)
  have hres := PolyTM.pair (PolyTM.fst_of hrNSq)
    (PolyTM.pair
      (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hrF) (PolyTM.snd_of hrOff)) (PolyTM.pair (PolyTM.snd_of hrEnd) (PolyTM.snd_of hrARe)))
      (PolyTM.pair
        (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hrAIm) (PolyTM.snd_of hrBRe)) (PolyTM.pair (PolyTM.snd_of hrBIm) (PolyTM.snd_of hrVRe)))
        (PolyTM.pair (PolyTM.snd_of hrVIm) (PolyTM.snd_of hrNSq))))
  exact PolyTM.of_eq (fun _ => rfl) hres

def baseTablesToRaw {inst : NormalizedConnInstance} (bt : PolyWit.BaseTables inst) : RawBaseTables :=
  (ofCB bt.cb,
    (((bt.falseW, vec2ToList bt.edgeOffW), (vec2ToList bt.edgeEndW, vec2ToList bt.eAReW)),
     (((vec2ToList bt.eAImW, vec2ToList bt.eBReW), (vec2ToList bt.eBImW, vec2ToList bt.eVReW)),
      (vec2ToList bt.eVImW, vec2ToList bt.eNSqW))))

private lemma edgeVec_normSq_eq (inst : NormalizedConnInstance) (e : Fin inst.numEdges) :
    ((inst.allEdges.get e).b.re - (inst.allEdges.get e).a.re) *
      ((inst.allEdges.get e).b.re - (inst.allEdges.get e).a.re) +
    ((inst.allEdges.get e).b.im - (inst.allEdges.get e).a.im) *
      ((inst.allEdges.get e).b.im - (inst.allEdges.get e).a.im) =
    ((inst.edgeVec e).normSq : ℤ) := by
  simp only [NormalizedConnInstance.edgeVec, IntEdge.toIntVec2, IntVec2.normSq,
    GaussianInt.toIntVec2, IntEdge.vec, GaussianInt.sub_re, GaussianInt.sub_im,
    Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
  ring

lemma rawBuildBaseTables_ofCB (inst : NormalizedConnInstance) :
    rawBuildBaseTables (buildRawParams (normConnToRaw inst)) = baseTablesToRaw (PolyWit.buildBaseTables inst) := by
  set P := buildRawParams (normConnToRaw inst)
  have hd := buildRawParams_eq_dims inst
  have hN : rpN P = inst.n := hd.1
  have hM : rpM P = inst.numEdges := hd.2.1
  have hW : rpW P = WOf inst := hd.2.2.2.2.2.2.2.2.1
  have hWM : rpWM P = PolyWit.wM inst := hd.2.2.2.2.2.2.2.2.2.2.1
  have hWit : rpWit P = PolyWit.witnessLen inst := hd.2.2.2.2.2.1
  have hNR : rpNRange P = List.range inst.n := by dsimp [P, buildRawParams, rpNRange]; rw [show (normConnToRaw inst).2.length = inst.n from by simp [normConnToRaw]]
  have hMR : rpMRange P = List.range inst.numEdges := by dsimp [P, buildRawParams, rpMRange]; rw [rawAllEdges_eq]; simp [NormalizedConnInstance.numEdges]
  have hWR : rpWRange P = List.range (WOf inst) := by dsimp [P, buildRawParams, rpWRange]; rw [← hW]; rfl
  have hWMR : rpWMRange P = List.range (PolyWit.wM inst) := by dsimp [P, buildRawParams, rpWMRange]; rw [← hWM]; rfl
  have hOffGet : ∀ i : Fin inst.n, (rpEdgeOffs P).getD i.1 0 = edgeOffset inst i := fun i => by
    dsimp [P, buildRawParams, rpEdgeOffs]; rw [rawEdgeOffsets_eq]
    rw [List.getD_eq_getElem _ _ (by simp [i.2])]; simp
  have hEndGet : ∀ i : Fin inst.n, (rpEdgeEnds P).getD i.1 0 = edgeOffset inst i + (inst.pieces i).edges.length := fun i => by
    dsimp [P, buildRawParams, rpEdgeEnds]; rw [rawEdgeEnds_eq]
    rw [List.getD_eq_getElem _ _ (by simp [i.2])]; simp
  have hEdgeGet : ∀ e : Fin inst.numEdges, (rpAllEdges P).getD e.1 (0, 0) = intEdgeToRaw (inst.allEdges.get e) := fun e => by
    dsimp [P, buildRawParams, rpAllEdges]; rw [rawAllEdges_eq]
    rw [List.getD_eq_getElem _ _ (by simp [NormalizedConnInstance.numEdges] at e ⊢)]
    simp
  let cb0 := CircuitBuilder.empty (PolyWit.witnessLen inst)
  let sF := cb0.sConst false
  let sOff := sF.cb'.sBuildVecArray inst.n (PolyWit.wM inst) (PolyWit.wM inst) (fun i _ => edgeOffset inst i)
    (fun i c _ => c.sConstVec (PolyWit.wM inst) (edgeOffset inst i))
  let sEnd := sOff.cb'.sBuildVecArray inst.n (PolyWit.wM inst) (PolyWit.wM inst)
    (fun i _ => edgeOffset inst i + (inst.pieces i).edges.length)
    (fun i c _ => c.sConstVec (PolyWit.wM inst) (edgeOffset inst i + (inst.pieces i).edges.length))
  let sARe := sEnd.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).a.re)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).a.re)
  let sAIm := sARe.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).a.im)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).a.im)
  let sBRe := sAIm.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).b.re)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).b.re)
  let sBIm := sBRe.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).b.im)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).b.im)
  let sVRe := sBIm.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).vec.re)
  let sVIm := sVRe.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)
    (fun e c _ => c.sIntConst (WOf inst) (inst.allEdges.get e).vec.im)
  let sNSq := sVIm.cb'.sBuildVecArray inst.numEdges (WOf inst) (WOf inst)
    (fun e _ => CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ))
    (fun e c _ => c.sIntConst (WOf inst) ((inst.edgeVec e).normSq : ℤ))
  let rcb0 : RawCB := ((rpWit P, 0), [])
  let rF := rcbConst rcb0 false
  let rOff := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbConstVec t.2.1 (rpWMRange t.1) ((rpEdgeOffs t.1).getD t.2.2 0)) P rF.1 (rpNRange P)
  let rEnd := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbConstVec t.2.1 (rpWMRange t.1) ((rpEdgeEnds t.1).getD t.2.2 0)) P rOff.1 (rpNRange P)
  let rARe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).1.re) P rEnd.1 (rpMRange P)
  let rAIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).1.im) P rARe.1 (rpMRange P)
  let rBRe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).2.re) P rAIm.1 (rpMRange P)
  let rBIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) => rcbIntConst t.2.1 (rpWRange t.1) ((rpAllEdges t.1).getD t.2.2 (0, 0)).2.im) P rBRe.1 (rpMRange P)
  let rVRe := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
      let e := (rpAllEdges t.1).getD t.2.2 (0, 0); rcbIntConst t.2.1 (rpWRange t.1) (e.2.re - e.1.re)) P rBIm.1 (rpMRange P)
  let rVIm := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
      let e := (rpAllEdges t.1).getD t.2.2 (0, 0); rcbIntConst t.2.1 (rpWRange t.1) (e.2.im - e.1.im)) P rVRe.1 (rpMRange P)
  let rNSq := rcbBuildVecArray (fun (t : RawParams × RawCB × ℕ) =>
      let e := (rpAllEdges t.1).getD t.2.2 (0, 0); let dx := e.2.re - e.1.re; let dy := e.2.im - e.1.im
      rcbIntConst t.2.1 (rpWRange t.1) (dx * dx + dy * dy)) P rVIm.1 (rpMRange P)
  have hF : rF = (ofCB sF.cb', sF.wire) := by
    dsimp only [rF, rcb0]; rw [hWit]; exact rcbConst_ofCB cb0 false
  have hOff : rOff = (ofCB sOff.cb', vec2ToList sOff.wires) := by
    dsimp only [rOff]; rw [hF, hNR]
    exact rcbBuildVecArray_ofCB _ P sF.cb' inst.n (PolyWit.wM inst) (PolyWit.wM inst) _ _
      (fun i c _ => by dsimp only; rw [hWMR, hOffGet i]; exact rcbConstVec_ofCB c (PolyWit.wM inst) _)
  have hEnd : rEnd = (ofCB sEnd.cb', vec2ToList sEnd.wires) := by
    dsimp only [rEnd]; rw [hOff, hNR]
    exact rcbBuildVecArray_ofCB _ P sOff.cb' inst.n (PolyWit.wM inst) (PolyWit.wM inst) _ _
      (fun i c _ => by dsimp only; rw [hWMR, hEndGet i]; exact rcbConstVec_ofCB c (PolyWit.wM inst) _)
  have hARe : rARe = (ofCB sARe.cb', vec2ToList sARe.wires) := by
    dsimp only [rARe]; rw [hEnd, hMR]
    exact rcbBuildVecArray_ofCB _ P sEnd.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hAIm : rAIm = (ofCB sAIm.cb', vec2ToList sAIm.wires) := by
    dsimp only [rAIm]; rw [hARe, hMR]
    exact rcbBuildVecArray_ofCB _ P sARe.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hBRe : rBRe = (ofCB sBRe.cb', vec2ToList sBRe.wires) := by
    dsimp only [rBRe]; rw [hAIm, hMR]
    exact rcbBuildVecArray_ofCB _ P sAIm.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hBIm : rBIm = (ofCB sBIm.cb', vec2ToList sBIm.wires) := by
    dsimp only [rBIm]; rw [hBRe, hMR]
    exact rcbBuildVecArray_ofCB _ P sBRe.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hVRe : rVRe = (ofCB sVRe.cb', vec2ToList sVRe.wires) := by
    dsimp only [rVRe]; rw [hBIm, hMR]
    exact rcbBuildVecArray_ofCB _ P sBIm.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hVIm : rVIm = (ofCB sVIm.cb', vec2ToList sVIm.wires) := by
    dsimp only [rVIm]; rw [hVRe, hMR]
    exact rcbBuildVecArray_ofCB _ P sVRe.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; exact rcbIntConst_ofCB c (WOf inst) _)
  have hNSq : rNSq = (ofCB sNSq.cb', vec2ToList sNSq.wires) := by
    dsimp only [rNSq]; rw [hVIm, hMR]
    exact rcbBuildVecArray_ofCB _ P sVIm.cb' inst.numEdges (WOf inst) (WOf inst) _ _
      (fun e c _ => by dsimp only; rw [hWR, hEdgeGet e]; dsimp only [intEdgeToRaw]; rw [edgeVec_normSq_eq inst e]; exact rcbIntConst_ofCB c (WOf inst) _)
  show (rNSq.1, ((rF.2, rOff.2), rEnd.2, rARe.2),
      ((rAIm.2, rBRe.2), rBIm.2, rVRe.2), rVIm.2, rNSq.2) =
    (ofCB sNSq.cb', ((sF.wire, vec2ToList sOff.wires), vec2ToList sEnd.wires, vec2ToList sARe.wires),
      ((vec2ToList sAIm.wires, vec2ToList sBRe.wires), vec2ToList sBIm.wires, vec2ToList sVRe.wires),
      vec2ToList sVIm.wires, vec2ToList sNSq.wires)
  rw [hF, hOff, hEnd, hARe, hAIm, hBRe, hBIm, hVRe, hVIm, hNSq]

/-! ## Section 3: Witness-Wire Tables (Shared Across Stages 1–6) -/

def rawParentWires (P : RawParams) (j : ℕ) : List ℕ := rawSliceWires (j * rpWN P) (rpWNRange P)
def rawDepthWires (P : RawParams) (j : ℕ) : List ℕ := rawSliceWires (rpOffDepth P + j * rpWN P) (rpWNRange P)
def rawPEdgeWires (P : RawParams) (j : ℕ) : List ℕ := rawSliceWires (rpOffPEdge P + j * rpWM P) (rpWMRange P)
def rawCEdgeWires (P : RawParams) (j : ℕ) : List ℕ := rawSliceWires (rpOffCEdge P + j * rpWM P) (rpWMRange P)
def rawSideWires (P : RawParams) (p : ℕ) : List ℕ := rawSliceWires (rpOffSide P + p * 2) (rpW2Range P)
def rawRowWires (P : RawParams) (r : ℕ) : List ℕ := rawSliceWires (rpOffRows P + r * rpWK P) (rpWKRange P)
def rawZReWires (P : RawParams) (j : ℕ) : List ℕ := rawSignExtWires (rpOffZRe P + j * (rpBz P + 1)) (rpBz P + 1) (rpWRange P)
def rawZImWires (P : RawParams) (j : ℕ) : List ℕ := rawSignExtWires (rpOffZIm P + j * (rpBz P + 1)) (rpBz P + 1) (rpWRange P)
def rawKappaWires (P : RawParams) (falseW j : ℕ) : List ℕ :=
  rawZeroExtWires (rpOffKappa P + j * rpBz P) (rpBz P) falseW (rpWRange P)
def rawDeltaWires (P : RawParams) : List ℕ := rawSignExtWires (rpOffDelta P) (rpBx P + 1) (rpWRange P)
def rawXWires (P : RawParams) (r c : ℕ) : List ℕ :=
  rawSignExtWires (rpOffX P + (r * rpD P + c) * (rpBx P + 1)) (rpBx P + 1) (rpWRange P)
def rawAlphaWireIdx (P : RawParams) (j e : ℕ) : ℕ := rpOffAlpha P + j * rpM P + e

def rawDepthTable (P : RawParams) : List (List ℕ) := (rpNRange P).map (rawDepthWires P)
def rawZReTable (P : RawParams) : List (List ℕ) := (rpNRange P).map (rawZReWires P)
def rawZImTable (P : RawParams) : List (List ℕ) := (rpNRange P).map (rawZImWires P)
def rawKappaTable (P : RawParams) (falseW : ℕ) : List (List ℕ) := (rpNRange P).map (rawKappaWires P falseW)

lemma rawParentWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawParentWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst rpWN_polyTM) PolyTM.natMul)
    (PolyTM.comp PolyTM.fst rpWNRange_polyTM)) rawSliceWires_polyTM

lemma rawDepthWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawDepthWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffDepth_polyTM)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst rpWN_polyTM) PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.comp PolyTM.fst rpWNRange_polyTM)) rawSliceWires_polyTM

lemma rawPEdgeWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawPEdgeWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffPEdge_polyTM)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst rpWM_polyTM) PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.comp PolyTM.fst rpWMRange_polyTM)) rawSliceWires_polyTM

lemma rawCEdgeWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawCEdgeWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffCEdge_polyTM)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst rpWM_polyTM) PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.comp PolyTM.fst rpWMRange_polyTM)) rawSliceWires_polyTM

lemma rawSideWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawSideWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffSide_polyTM)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 2) PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.comp PolyTM.fst rpW2Range_polyTM)) rawSliceWires_polyTM

lemma rawRowWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawRowWires p.1 p.2) :=
  PolyTM.comp (PolyTM.pair (PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffRows_polyTM)
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst rpWK_polyTM) PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.comp PolyTM.fst rpWKRange_polyTM)) rawSliceWires_polyTM

lemma rawZReWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawZReWires p.1 p.2) := by
  have hbz1 := PolyTM.comp (PolyTM.comp (PolyTM.fst (eb := encRawParams) (ec := encNat)) rpBz_polyTM) PolyTM.natSucc
  have hoff := PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffZRe_polyTM) (PolyTM.comp₂ PolyTM.snd hbz1 PolyTM.natMul) PolyTM.natAdd
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair hoff hbz1) (PolyTM.comp PolyTM.fst rpWRange_polyTM)) rawSignExtWires_polyTM

lemma rawZImWires_polyTM : PolyTM (encProd encRawParams encNat) (encList encNat) (fun p => rawZImWires p.1 p.2) := by
  have hbz1 := PolyTM.comp (PolyTM.comp (PolyTM.fst (eb := encRawParams) (ec := encNat)) rpBz_polyTM) PolyTM.natSucc
  have hoff := PolyTM.comp₂ (PolyTM.comp PolyTM.fst rpOffZIm_polyTM) (PolyTM.comp₂ PolyTM.snd hbz1 PolyTM.natMul) PolyTM.natAdd
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair hoff hbz1) (PolyTM.comp PolyTM.fst rpWRange_polyTM)) rawSignExtWires_polyTM

lemma rawKappaWires_polyTM :
    PolyTM (encProd (encProd encRawParams encNat) encNat) (encList encNat) (fun p => rawKappaWires p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawParams encNat) encNat
  have hP : PolyTM E encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hF : PolyTM E encNat (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hj : PolyTM E encNat Prod.snd := PolyTM.snd
  have hbz := PolyTM.comp hP rpBz_polyTM
  have hoff := PolyTM.comp₂ (PolyTM.comp hP rpOffKappa_polyTM) (PolyTM.comp₂ hj hbz PolyTM.natMul) PolyTM.natAdd
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hoff hbz) hF) (PolyTM.comp hP rpWRange_polyTM)) rawZeroExtWires_polyTM

lemma rawDeltaWires_polyTM : PolyTM encRawParams (encList encNat) rawDeltaWires :=
  PolyTM.comp (PolyTM.pair (PolyTM.pair rpOffDelta_polyTM (PolyTM.comp rpBx_polyTM PolyTM.natSucc)) rpWRange_polyTM)
    rawSignExtWires_polyTM

lemma rawXWires_polyTM :
    PolyTM (encProd encRawParams (encProd encNat encNat)) (encList encNat) (fun p => rawXWires p.1 p.2.1 p.2.2) := by
  let E := encProd encRawParams (encProd encNat encNat)
  have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
  have hr : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hc : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hbx1 := PolyTM.comp (PolyTM.comp hP rpBx_polyTM) PolyTM.natSucc
  have hidx := PolyTM.comp₂ (PolyTM.comp₂ hr (PolyTM.comp hP rpD_polyTM) PolyTM.natMul) hc PolyTM.natAdd
  have hoff := PolyTM.comp₂ (PolyTM.comp hP rpOffX_polyTM) (PolyTM.comp₂ hidx hbx1 PolyTM.natMul) PolyTM.natAdd
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair hoff hbx1) (PolyTM.comp hP rpWRange_polyTM)) rawSignExtWires_polyTM

lemma rawAlphaWireIdx_polyTM :
    PolyTM (encProd encRawParams (encProd encNat encNat)) encNat (fun p => rawAlphaWireIdx p.1 p.2.1 p.2.2) := by
  let E := encProd encRawParams (encProd encNat encNat)
  have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
  have hj : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have he : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  exact PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp hP rpOffAlpha_polyTM) (PolyTM.comp₂ hj (PolyTM.comp hP rpM_polyTM) PolyTM.natMul) PolyTM.natAdd)
    he PolyTM.natAdd

lemma rawDepthTable_polyTM : PolyTM encRawParams (encList (encList encNat)) rawDepthTable := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) rpNRange_polyTM) (PolyTM.listMap splitEncNat rawDepthWires_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawZReTable_polyTM : PolyTM encRawParams (encList (encList encNat)) rawZReTable := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) rpNRange_polyTM) (PolyTM.listMap splitEncNat rawZReWires_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawZImTable_polyTM : PolyTM encRawParams (encList (encList encNat)) rawZImTable := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id encRawParams) rpNRange_polyTM) (PolyTM.listMap splitEncNat rawZImWires_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawKappaTable_polyTM :
    PolyTM (encProd encRawParams encNat) (encList (encList encNat)) (fun p => rawKappaTable p.1 p.2) := by
  have h := PolyTM.comp (PolyTM.pair (PolyTM.id (encProd encRawParams encNat)) (PolyTM.comp PolyTM.fst rpNRange_polyTM))
    (PolyTM.listMap splitEncNat (f := fun c j => rawKappaWires c.1 c.2 j) rawKappaWires_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) h

/-! ## Section 4: Stage 1 (`rawBuildTreeCheck`) -/

def rawBuildTreeEdgeCheck (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j : ℕ) : RawCB × ℕ :=
  let wnR := rpWNRange P; let wmR := rpWMRange P; let nR := rpNRange P
  let pjW := rawParentWires P j
  let djW := rawDepthWires P j
  let peW := rawPEdgeWires P j
  let ceW := rawCEdgeWires P j
  let rA1 := rcbConstVec c wnR (rpN P)
  let rA := rcbLtVec rA1.1 wnR pjW rA1.2
  let rB1 := rcbSelectVec rA.1 wnR wnR nR pjW (rawDepthTable P)
  let rB2 := rcbLtVec rB1.1 wnR rB1.2 djW
  let rAB := rcbAnd rB2.1 rA.2 rB2.2
  let rC1 := rcbSelectVec rAB.1 wmR wnR nR pjW (btEdgeOffW bt)
  let rC2 := rcbLeVec rC1.1 wmR rC1.2 peW
  let rABC := rcbAnd rC2.1 rAB.2 rC2.2
  let rD1 := rcbSelectVec rABC.1 wmR wnR nR pjW (btEdgeEndW bt)
  let rD2 := rcbLtVec rD1.1 wmR peW rD1.2
  let rABCD := rcbAnd rD2.1 rABC.2 rD2.2
  let rE1 := rcbLeVec rABCD.1 wmR ((btEdgeOffW bt).getD j []) ceW
  let rABCDE := rcbAnd rE1.1 rABCD.2 rE1.2
  let rF1 := rcbLtVec rABCDE.1 wmR ceW ((btEdgeEndW bt).getD j [])
  rcbAnd rF1.1 rABCDE.2 rF1.2

def rawBuildTreeCheck (P : RawParams) (bt : RawBaseTables) : RawCB × ℕ :=
  let wnR := rpWNRange P
  let r1a := rcbConstVec (btCB bt) wnR 0
  let r1 := rcbEqVec r1a.1 wnR (rawDepthWires P 0) r1a.2
  let r2 := rcbAll (fun (t : RawParams × RawCB × ℕ) =>
    let r := rcbConstVec t.2.1 (rpWNRange t.1) (rpN t.1)
    rcbLtVec r.1 (rpWNRange t.1) (rawDepthWires t.1 t.2.2) r.2) P r1.1 (rpNRange P)
  let r12 := rcbAnd r2.1 r1.2 r2.2
  let r3 := rcbAll (fun (t : (RawParams × RawBaseTables) × RawCB × ℕ) =>
    rawBuildTreeEdgeCheck t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, bt) r12.1 (rpN1Range P)
  let r123 := rcbAnd r3.1 r12.2 r3.2
  let r4 := rcbAll (fun (t : RawParams × RawCB × ℕ) =>
    let r := rcbConstVec t.2.1 (rpW2Range t.1) 3
    rcbLtVec r.1 (rpW2Range t.1) (rawSideWires t.1 t.2.2) r.2) P r123.1 (rpPRange P)
  let r1234 := rcbAnd r4.1 r123.2 r4.2
  let r5 := rcbAll (fun (t : RawParams × RawCB × ℕ) =>
    let r := rcbConstVec t.2.1 (rpWKRange t.1) (rpK t.1)
    rcbLtVec r.1 (rpWKRange t.1) (rawRowWires t.1 t.2.2) r.2) P r1234.1 (rpDRange P)
  rcbAnd r5.1 r1234.2 r5.2

lemma rawBuildTreeEdgeCheck_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildTreeEdgeCheck t.1.1 t.1.2 t.2.1 t.2.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)
  let T := (RawParams × RawBaseTables) × (RawCB × ℕ)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hj : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hwmR := PolyTM.comp hP rpWMRange_polyTM
  have hnR := PolyTM.comp hP rpNRange_polyTM
  have hPj := PolyTM.comp (PolyTM.pair hP hj) rawParentWires_polyTM
  have hDj := PolyTM.comp (PolyTM.pair hP hj) rawDepthWires_polyTM
  have hPE := PolyTM.comp (PolyTM.pair hP hj) rawPEdgeWires_polyTM
  have hCE := PolyTM.comp (PolyTM.pair hP hj) rawCEdgeWires_polyTM
  have hDepthT := PolyTM.comp hP rawDepthTable_polyTM
  have hOffW := PolyTM.comp hbt btEdgeOffW_polyTM
  have hEndW := PolyTM.comp hbt btEdgeEndW_polyTM
  let fA : T → RawCB × ℕ := fun t =>
    let rA1 := rcbConstVec t.2.1 (rpWNRange t.1.1) (rpN t.1.1)
    rcbLtVec rA1.1 (rpWNRange t.1.1) (rawParentWires t.1.1 t.2.2) rA1.2
  have hrA : PolyTM E (encProd encRawCB encNat) fA := by
    have hrA1 := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwnR) (PolyTM.comp hP rpN_polyTM)) rcbConstVec_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrA1) hwnR) (PolyTM.pair hPj (PolyTM.snd_of hrA1))) rcbLtVec_polyTM)
  let fAB : T → RawCB × ℕ := fun t =>
    let rA := fA t
    let rB1 := rcbSelectVec rA.1 (rpWNRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (rawDepthTable t.1.1)
    let rB2 := rcbLtVec rB1.1 (rpWNRange t.1.1) rB1.2 (rawDepthWires t.1.1 t.2.2)
    rcbAnd rB2.1 rA.2 rB2.2
  have hrAB : PolyTM E (encProd encRawCB encNat) fAB := by
    have hrB1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrA) (PolyTM.pair hwnR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hDepthT)) rcbSelectVec_polyTM
    have hrB2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrB1) hwnR) (PolyTM.pair (PolyTM.snd_of hrB1) hDj)) rcbLtVec_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrB2) (PolyTM.pair (PolyTM.snd_of hrA) (PolyTM.snd_of hrB2)) rcbAnd_polyTM)
  let fABC : T → RawCB × ℕ := fun t =>
    let rAB := fAB t
    let rC1 := rcbSelectVec rAB.1 (rpWMRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (btEdgeOffW t.1.2)
    let rC2 := rcbLeVec rC1.1 (rpWMRange t.1.1) rC1.2 (rawPEdgeWires t.1.1 t.2.2)
    rcbAnd rC2.1 rAB.2 rC2.2
  have hrABC : PolyTM E (encProd encRawCB encNat) fABC := by
    have hrC1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrAB) (PolyTM.pair hwmR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hOffW)) rcbSelectVec_polyTM
    have hrC2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrC1) hwmR) (PolyTM.pair (PolyTM.snd_of hrC1) hPE)) rcbLeVec_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrC2) (PolyTM.pair (PolyTM.snd_of hrAB) (PolyTM.snd_of hrC2)) rcbAnd_polyTM)
  let fABCD : T → RawCB × ℕ := fun t =>
    let rABC := fABC t
    let rD1 := rcbSelectVec rABC.1 (rpWMRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (btEdgeEndW t.1.2)
    let rD2 := rcbLtVec rD1.1 (rpWMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2) rD1.2
    rcbAnd rD2.1 rABC.2 rD2.2
  have hrABCD : PolyTM E (encProd encRawCB encNat) fABCD := by
    have hrD1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrABC) (PolyTM.pair hwmR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hEndW)) rcbSelectVec_polyTM
    have hrD2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrD1) hwmR) (PolyTM.pair hPE (PolyTM.snd_of hrD1))) rcbLtVec_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrD2) (PolyTM.pair (PolyTM.snd_of hrABC) (PolyTM.snd_of hrD2)) rcbAnd_polyTM)
  let fABCDE : T → RawCB × ℕ := fun t =>
    let rABCD := fABCD t
    let rE1 := rcbLeVec rABCD.1 (rpWMRange t.1.1) ((btEdgeOffW t.1.2).getD t.2.2 []) (rawCEdgeWires t.1.1 t.2.2)
    rcbAnd rE1.1 rABCD.2 rE1.2
  have hrABCDE : PolyTM E (encProd encRawCB encNat) fABCDE := by
    have hOffJ := PolyTM.comp₂ hOffW hj (PolyTM.listGetD (splitEncList splitEncNat) [])
    have hrE1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrABCD) hwmR) (PolyTM.pair hOffJ hCE)) rcbLeVec_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrE1) (PolyTM.pair (PolyTM.snd_of hrABCD) (PolyTM.snd_of hrE1)) rcbAnd_polyTM)
  have hEndJ := PolyTM.comp₂ hEndW hj (PolyTM.listGetD (splitEncList splitEncNat) [])
  have hrF1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrABCDE) hwmR) (PolyTM.pair hCE hEndJ)) rcbLtVec_polyTM
  have hres := PolyTM.comp₂ (PolyTM.fst_of hrF1) (PolyTM.pair (PolyTM.snd_of hrABCDE) (PolyTM.snd_of hrF1)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawBuildTreeEdgeCheck_extLen (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j Wlen : ℕ)
    (hW : 10 * (encProd encRawParams encRawBaseTables (P, bt)).length + 10 * natBitLen j + 20 ≤ Wlen)
    (hwf : ∀ k ≤ (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X + Polynomial.C 30).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    c.ExtLen (rawBuildTreeEdgeCheck P bt c j).1
      ((Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X + Polynomial.C 30).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length) (2 * Wlen + 2) ∧
    (encNat (rawBuildTreeEdgeCheck P bt c j).2).length ≤ Wlen := by
  set M := (encProd encRawParams encRawBaseTables (P, bt)).length
  have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length _ _ (P, bt)
  have hbt_le : (encRawBaseTables bt).length ≤ M := right_le_encProd_length _ _ (P, bt)
  have hSc := rp_scalars_le P
  have hOf := rp_offs_le P
  have hRg := rp_ranges_le P
  have hRL := rp_range_lens_le P
  have hbtF := bt_fields_le bt
  have hOff_enc : (encList (encList encNat) (btEdgeOffW bt)).length ≤ M := le_trans hbtF.2.1 hbt_le
  have hEnd_enc : (encList (encList encNat) (btEdgeEndW bt)).length ≤ M := le_trans hbtF.2.2.1 hbt_le
  have hPj_mem : ∀ w ∈ rawParentWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw
    have h2 := natBitLen_mul_le_tri j (rpWN P)
    omega
  have hDj_mem : ∀ k, ∀ w ∈ rawDepthWires P k, (encNat k).length ≤ M → (encNat w).length ≤ Wlen := fun k w hw hk => by
    have h1 := rawSliceWires_mem_le _ _ hw
    have h2 := natBitLen_add_le_up (rpOffDepth P) (k * rpWN P)
    have h3 := natBitLen_mul_le_tri k (rpWN P)
    have h4 := natBitLen_le_encNat_length k
    omega
  have hDj_j : ∀ w ∈ rawDepthWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw
    have h2 := natBitLen_add_le_up (rpOffDepth P) (j * rpWN P)
    have h3 := natBitLen_mul_le_tri j (rpWN P)
    omega
  have hPE_mem : ∀ w ∈ rawPEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw
    have h2 := natBitLen_add_le_up (rpOffPEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P)
    omega
  have hCE_mem : ∀ w ∈ rawCEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw
    have h2 := natBitLen_add_le_up (rpOffCEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P)
    omega
  have hDT_mem : ∀ k, ∀ w ∈ (rawDepthTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawDepthTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw
      simp only [rawDepthTable, List.getElem_map] at hw
      exact hDj_mem _ w hw (le_trans (encA_le_encList encNat (List.getElem_mem (by simpa [rawDepthTable] using hk))) (le_trans hRg.1 hP_le))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
  have hOff_mem : ∀ k, ∀ w ∈ (btEdgeOffW bt).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    have := encList_list_getD_mem_le (btEdgeOffW bt) k hw; omega
  have hEnd_mem : ∀ k, ∀ w ∈ (btEdgeEndW bt).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    have := encList_list_getD_mem_le (btEdgeEndW bt) k hw; omega
  -- Gate budget bound:
  set M2 := M * M
  have hG : (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X + Polynomial.C 30).eval M =
      60 * M2 + 200 * M + 30 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, M2]; ring
  rw [hG] at hwf ⊢
  have hB_g : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWNRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (show 10 * (rpWNRange P).length + 7 * (rpWNRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hC_g : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWMRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (show 10 * (rpWNRange P).length + 7 * (rpWMRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  -- Step through the 15 operations:
  have h0 : 2 ≤ Wlen := by omega
  obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWNRange P) (rpN P) (fun k hk => hwf k (by omega))
  obtain ⟨e2, wA⟩ := rcbLtVec_extLen _ (rpWNRange P) (rawParentWires P j) _ h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i)
    (fun i _ => encList_getD_le_of_mem hm1 h0 i) (e1.fresh_shift (fun k hk => hwf k (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, hm3⟩ := rcbSelectVec_extLen _ (rpWNRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawDepthTable P) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hDT_mem (e12.fresh_shift (fun k hk => hwf k (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, wB2⟩ := rcbLtVec_extLen _ (rpWNRange P) _ (rawDepthWires P j) h0
    (fun i _ => encList_getD_le_of_mem hm3 h0 i)
    (fun i _ => encList_getD_le_of_mem hDj_j h0 i) (e13.fresh_shift (fun k hk => hwf k (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, wAB⟩ := rcbAnd_extLen _ _ _ wA wB2 (e14.fresh_shift (fun k hk => hwf k (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, hm6⟩ := rcbSelectVec_extLen _ (rpWMRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (btEdgeOffW bt) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hOff_mem (e15.fresh_shift (fun k hk => hwf k (by omega)))
  have e16 := e15.trans e6
  obtain ⟨e7, wC2⟩ := rcbLeVec_extLen _ (rpWMRange P) _ (rawPEdgeWires P j) h0
    (fun i _ => encList_getD_le_of_mem hm6 h0 i)
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i) (e16.fresh_shift (fun k hk => hwf k (by omega)))
  have e17 := e16.trans e7
  obtain ⟨e8, wABC⟩ := rcbAnd_extLen _ _ _ wAB wC2 (e17.fresh_shift (fun k hk => hwf k (by omega)))
  have e18 := e17.trans e8
  obtain ⟨e9, hm9⟩ := rcbSelectVec_extLen _ (rpWMRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (btEdgeEndW bt) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hEnd_mem (e18.fresh_shift (fun k hk => hwf k (by omega)))
  have e19 := e18.trans e9
  obtain ⟨e10, wD2⟩ := rcbLtVec_extLen _ (rpWMRange P) (rawPEdgeWires P j) _ h0
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i)
    (fun i _ => encList_getD_le_of_mem hm9 h0 i) (e19.fresh_shift (fun k hk => hwf k (by omega)))
  have e110 := e19.trans e10
  obtain ⟨e11, wABCD⟩ := rcbAnd_extLen _ _ _ wABC wD2 (e110.fresh_shift (fun k hk => hwf k (by omega)))
  have e111 := e110.trans e11
  obtain ⟨e12', wE1⟩ := rcbLeVec_extLen _ (rpWMRange P) ((btEdgeOffW bt).getD j []) (rawCEdgeWires P j) h0
    (fun i _ => encList_getD_le_of_mem (hOff_mem j) h0 i)
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i) (e111.fresh_shift (fun k hk => hwf k (by omega)))
  have e112 := e111.trans e12'
  obtain ⟨e13', wABCDE⟩ := rcbAnd_extLen _ _ _ wABCD wE1 (e112.fresh_shift (fun k hk => hwf k (by omega)))
  have e113 := e112.trans e13'
  obtain ⟨e14', wF1⟩ := rcbLtVec_extLen _ (rpWMRange P) (rawCEdgeWires P j) ((btEdgeEndW bt).getD j []) h0
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i)
    (fun i _ => encList_getD_le_of_mem (hEnd_mem j) h0 i) (e113.fresh_shift (fun k hk => hwf k (by omega)))
  have e114 := e113.trans e14'
  obtain ⟨e15', wRes⟩ := rcbAnd_extLen _ _ _ wABCDE wF1 (e114.fresh_shift (fun k hk => hwf k (by omega)))
  exact ⟨(e114.trans e15').mono (by omega) le_rfl, wRes⟩

lemma rawBuildTreeCheck_polyTM :
    PolyTM (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)
      (fun p => rawBuildTreeCheck p.1 p.2) := by
  let E := encProd encRawParams encRawBaseTables
  have hP : PolyTM E encRawParams Prod.fst := PolyTM.fst
  have hbt : PolyTM E encRawBaseTables Prod.snd := PolyTM.snd
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hcb0 : PolyTM E encRawCB (fun p => btCB p.2) := PolyTM.fst_of hbt
  -- r1a, r1
  have hr1a := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb0 hwnR) (PolyTM.const E encNat 0)) rcbConstVec_polyTM
  have hD0 := PolyTM.comp (PolyTM.pair hP (PolyTM.const E encNat 0)) rawDepthWires_polyTM
  have hr1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1a) hwnR) (PolyTM.pair hD0 (PolyTM.snd_of hr1a))) rcbEqVec_polyTM
  -- r2: rcbAll over rpNRange
  have hstep2 : PolyTM (encProd encRawParams (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => let r := rcbConstVec t.2.1 (rpWNRange t.1) (rpN t.1); rcbLtVec r.1 (rpWNRange t.1) (rawDepthWires t.1 t.2.2) r.2) := by
    let E2 := encProd encRawParams (encProd encRawCB encNat)
    have hp : PolyTM E2 encRawParams Prod.fst := PolyTM.fst
    have hc : PolyTM E2 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hj : PolyTM E2 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hwR := PolyTM.comp hp rpWNRange_polyTM
    have hr := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.comp hp rpN_polyTM)) rcbConstVec_polyTM
    have hDj := PolyTM.comp (PolyTM.pair hp hj) rawDepthWires_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr) hwR) (PolyTM.pair hDj (PolyTM.snd_of hr))) rcbLtVec_polyTM)
  have hAll2 := rcbAll_polyTM hstep2 (Polynomial.C 25 * Polynomial.X + Polynomial.C 5) (fun P c j Wlen hW hwf => by
    have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
    have h0 : 2 ≤ Wlen := by omega
    have hj_nb := natBitLen_le_encNat_length j
    have hDj : ∀ w ∈ rawDepthWires P j, (encNat w).length ≤ Wlen := fun w hw => by
      have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffDepth P) (j * rpWN P)
      have h3 := natBitLen_mul_le_tri j (rpWN P); omega
    have hG : (Polynomial.C 25 * Polynomial.X + Polynomial.C 5).eval (encRawParams P).length = 25 * (encRawParams P).length + 5 := by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWNRange P) (rpN P) (fun k hk => hwf k (by omega))
    obtain ⟨e2, w2⟩ := rcbLtVec_extLen _ (rpWNRange P) (rawDepthWires P j) _ h0
      (fun i _ => encList_getD_le_of_mem hDj h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
      (e1.fresh_shift (fun k hk => hwf k (by omega)))
    exact ⟨(e1.trans e2).mono (by omega) le_rfl, w2⟩)
  have hr2 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.comp hP rpNRange_polyTM))) hAll2
  have hr12 := PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) rcbAnd_polyTM
  -- r3: rcbAll over rpN1Range
  have hstep3 : PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildTreeEdgeCheck t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) := by
    have h := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.natSucc)))
      rawBuildTreeEdgeCheck_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hAll3 := rcbAll_polyTM hstep3 (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X + Polynomial.C 30)
    (fun ctx c idx Wlen hW hwf => by
      rcases ctx with ⟨P, bt⟩
      have h1 := natBitLen_add_le_up idx 1
      have h2 := natBitLen_le_encNat_length idx
      have h3 : natBitLen 1 = 1 := by decide
      exact rawBuildTreeEdgeCheck_extLen P bt c (idx + 1) Wlen (by omega) hwf)
  have hr3 := PolyTM.comp (PolyTM.pair (PolyTM.id E) (PolyTM.pair (PolyTM.fst_of hr12) (PolyTM.comp hP rpN1Range_polyTM))) hAll3
  have hr123 := PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr12) (PolyTM.snd_of hr3)) rcbAnd_polyTM
  -- r4: rcbAll over rpPRange
  have hstep4 : PolyTM (encProd encRawParams (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => let r := rcbConstVec t.2.1 (rpW2Range t.1) 3; rcbLtVec r.1 (rpW2Range t.1) (rawSideWires t.1 t.2.2) r.2) := by
    let E4 := encProd encRawParams (encProd encRawCB encNat)
    have hp : PolyTM E4 encRawParams Prod.fst := PolyTM.fst
    have hc : PolyTM E4 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hj : PolyTM E4 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hwR := PolyTM.comp hp rpW2Range_polyTM
    have hr := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.const E4 encNat 3)) rcbConstVec_polyTM
    have hSj := PolyTM.comp (PolyTM.pair hp hj) rawSideWires_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr) hwR) (PolyTM.pair hSj (PolyTM.snd_of hr))) rcbLtVec_polyTM)
  have hAll4 := rcbAll_polyTM hstep4 (Polynomial.C 25 * Polynomial.X + Polynomial.C 5) (fun P c p Wlen hW hwf => by
    have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
    have h0 : 2 ≤ Wlen := by omega
    have hp_nb := natBitLen_le_encNat_length p
    have hSp : ∀ w ∈ rawSideWires P p, (encNat w).length ≤ Wlen := fun w hw => by
      have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffSide P) (p * 2)
      have h3 := natBitLen_mul_le_tri p 2; have h4 : natBitLen 2 = 2 := by decide
      omega
    have hG : (Polynomial.C 25 * Polynomial.X + Polynomial.C 5).eval (encRawParams P).length = 25 * (encRawParams P).length + 5 := by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpW2Range P) 3 (fun k hk => hwf k (by omega))
    obtain ⟨e2, w2⟩ := rcbLtVec_extLen _ (rpW2Range P) (rawSideWires P p) _ h0
      (fun i _ => encList_getD_le_of_mem hSp h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
      (e1.fresh_shift (fun k hk => hwf k (by omega)))
    exact ⟨(e1.trans e2).mono (by omega) le_rfl, w2⟩)
  have hr4 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.fst_of hr123) (PolyTM.comp hP rpPRange_polyTM))) hAll4
  have hr1234 := PolyTM.comp₂ (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr123) (PolyTM.snd_of hr4)) rcbAnd_polyTM
  -- r5: rcbAll over rpDRange
  have hstep5 : PolyTM (encProd encRawParams (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => let r := rcbConstVec t.2.1 (rpWKRange t.1) (rpK t.1); rcbLtVec r.1 (rpWKRange t.1) (rawRowWires t.1 t.2.2) r.2) := by
    let E5 := encProd encRawParams (encProd encRawCB encNat)
    have hp : PolyTM E5 encRawParams Prod.fst := PolyTM.fst
    have hc : PolyTM E5 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hj : PolyTM E5 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hwR := PolyTM.comp hp rpWKRange_polyTM
    have hr := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.comp hp rpK_polyTM)) rcbConstVec_polyTM
    have hRj := PolyTM.comp (PolyTM.pair hp hj) rawRowWires_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr) hwR) (PolyTM.pair hRj (PolyTM.snd_of hr))) rcbLtVec_polyTM)
  have hAll5 := rcbAll_polyTM hstep5 (Polynomial.C 25 * Polynomial.X + Polynomial.C 5) (fun P c r Wlen hW hwf => by
    have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
    have h0 : 2 ≤ Wlen := by omega
    have hr_nb := natBitLen_le_encNat_length r
    have hRr : ∀ w ∈ rawRowWires P r, (encNat w).length ≤ Wlen := fun w hw => by
      have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffRows P) (r * rpWK P)
      have h3 := natBitLen_mul_le_tri r (rpWK P); omega
    have hG : (Polynomial.C 25 * Polynomial.X + Polynomial.C 5).eval (encRawParams P).length = 25 * (encRawParams P).length + 5 := by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWKRange P) (rpK P) (fun k hk => hwf k (by omega))
    obtain ⟨e2, w2⟩ := rcbLtVec_extLen _ (rpWKRange P) (rawRowWires P r) _ h0
      (fun i _ => encList_getD_le_of_mem hRr h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
      (e1.fresh_shift (fun k hk => hwf k (by omega)))
    exact ⟨(e1.trans e2).mono (by omega) le_rfl, w2⟩)
  have hr5 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.fst_of hr1234) (PolyTM.comp hP rpDRange_polyTM))) hAll5
  have hres := PolyTM.comp₂ (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr1234) (PolyTM.snd_of hr5)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

/-! ### Shared `_ofCB` helpers for Stages 1–6 -/

lemma rcbSAnd_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) {hs₁ hs₂} {spec₁ spec₂} {h₁ h₂} :
    let r := cb.sAnd s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂
    rcbAnd (ofCB cb) s₁ s₂ = (ofCB r.cb', r.wire) := rcbAnd_ofCB cb s₁ s₂ hs₁ hs₂ h₁ h₂

lemma rcbSNot_ofCB {n : ℕ} (cb : CircuitBuilder n) (s : ℕ) {hs} {spec} {hspec} :
    let r := cb.sNot s hs (spec := spec) hspec
    rcbNot (ofCB cb) s = (ofCB r.cb', r.wire) := rcbNot_ofCB cb s hs hspec

lemma rcbSXor_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) {hs₁ hs₂} {spec₁ spec₂} {h₁ h₂} :
    let r := cb.sXor s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂
    rcbXor (ofCB cb) s₁ s₂ = (ofCB r.cb', r.wire) := rcbXor_ofCB cb s₁ s₂ hs₁ hs₂ h₁ h₂

lemma rcbSIff_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) {hs₁ hs₂} {spec₁ spec₂} {h₁ h₂} :
    let r := cb.sIff s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂
    rcbIff (ofCB cb) s₁ s₂ = (ofCB r.cb', r.wire) := rcbIff_ofCB cb s₁ s₂ hs₁ hs₂ h₁ h₂

lemma rcbSConstVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W v : ℕ) :
    let r := cb.sConstVec W v
    rcbConstVec (ofCB cb) (List.range W) v = (ofCB r.cb', vecToList r.wires) := rcbConstVec_ofCB cb W v

lemma rcbSEqVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sEqVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbEqVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) :=
  rcbEqVec_ofCB cb W a b ha hb hsa hsb

lemma rcbSLeVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sLeVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbLeVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) :=
  rcbLeVec_ofCB cb W a b ha hb hsa hsb

lemma rcbSLtVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sLtVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbLtVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) :=
  rcbLtVec_ofCB cb W a b ha hb hsa hsb

lemma rcbSIntNeg_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) {ha} {sa} {hsa} :
    let r := cb.sIntNeg W a ha (sa := sa) hsa
    rcbIntNeg (ofCB cb) (List.range W) (vecToList a) = (ofCB r.cb', vecToList r.wires) :=
  rcbIntNeg_ofCB cb W a ha hsa

lemma rcbSIntMux_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (c : ℕ) {hc} {sc} {hsc}
    (a b : Fin W → ℕ) {ha hb} {sa sb} {hsa hsb} :
    let r := cb.sIntMux W c hc (sc := sc) hsc a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbMuxVec (ofCB cb) (List.range W) c (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) :=
  rcbMuxVec_ofCB cb W c hc hsc a b ha hb hsa hsb

lemma rcbSSelectVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W wIdx N : ℕ) {hN : 1 ≤ N}
    (idx : Fin wIdx → ℕ) {hidx} {sidx} {hsidx} {hNlt : N ≤ 2 ^ wIdx}
    (vals : Fin N → Fin W → ℕ) {hvals} {svals} {hsvals} :
    let r := cb.sSelectVec W wIdx N hN idx hidx (sidx := sidx) hsidx hNlt vals hvals (svals := svals) hsvals
    rcbSelectVec (ofCB cb) (List.range W) (List.range wIdx) (List.range N) (vecToList idx) (vec2ToList vals) =
      (ofCB r.cb', vecToList r.wires) :=
  rcbSelectVec_ofCB cb W wIdx N hN idx hidx hsidx hNlt vals hvals hsvals

lemma rcbSSelectWire_ofCB {n : ℕ} (cb : CircuitBuilder n) (wIdx N : ℕ) {hN : 1 ≤ N}
    (idx : Fin wIdx → ℕ) {hidx} {sidx} {hsidx} {hNlt : N ≤ 2 ^ wIdx}
    (vals : Fin N → ℕ) {hvals} {svals} {hsvals} :
    let r := cb.sSelectWire wIdx N hN idx hidx (sidx := sidx) hsidx hNlt vals hvals (svals := svals) hsvals
    rcbSelectWire (ofCB cb) (List.range wIdx) (List.range N) (vecToList idx) (vecToList vals) =
      (ofCB r.cb', r.wire) :=
  rcbSelectWire_ofCB cb wIdx N hN idx hidx hsidx hNlt vals hvals hsvals

lemma sAndThen_ofCB {numInputs b1 b2 : ℕ} {cb : CircuitBuilder numInputs}
    {s1 s2 : (Fin numInputs → Bool) → Bool}
    (r1 : CircuitBuilder.SWire cb b1 s1)
    (mk2 : (c : CircuitBuilder numInputs) → cb.Extends c → CircuitBuilder.SWire c b2 s2)
    {p1 : RawCB × ℕ} {f2 : RawCB → RawCB × ℕ}
    (h1 : p1 = (ofCB r1.cb', r1.wire))
    (h2 : ∀ (c1 : CircuitBuilder numInputs) (e1 : cb.Extends c1),
      f2 (ofCB c1) = (ofCB (mk2 c1 e1).cb', (mk2 c1 e1).wire)) :
    let p2 := f2 p1.1
    rcbAnd p2.1 p1.2 p2.2 = (ofCB (PolyWit.sAndThen r1 mk2).cb', (PolyWit.sAndThen r1 mk2).wire) := by
  rcases r1 with ⟨cb1, w1, e1, lt1, cor1, sz1⟩
  dsimp only at h1 ⊢
  rw [h1]; dsimp only
  rw [h2 cb1 e1]; dsimp only [PolyWit.sAndThen]
  exact rcbSAnd_ofCB (mk2 cb1 e1).cb' w1 (mk2 cb1 e1).wire

lemma buildRawParams_ranges_eq (inst : NormalizedConnInstance) :
    let P := buildRawParams (normConnToRaw inst)
    rpNRange P = List.range inst.n ∧
    rpN1Range P = List.range (inst.n - 1) ∧
    rpMRange P = List.range inst.numEdges ∧
    rpPRange P = List.range (PolyWit.PCount inst) ∧
    rpDRange P = List.range (PolyWit.dDim inst) ∧
    rpKRange P = List.range (PolyWit.KRows inst) ∧
    rpWRange P = List.range (WOf inst) ∧
    rpWNRange P = List.range (PolyWit.wN inst) ∧
    rpWMRange P = List.range (PolyWit.wM inst) ∧
    rpWKRange P = List.range (PolyWit.wK inst) ∧
    rpW2Range P = List.range 2 := by
  obtain ⟨hn, hm, hP, hK, hd, _, _, _, hW, hwn, hwm, hwk⟩ := buildRawParams_eq_dims inst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    (dsimp only [buildRawParams, rpNRange, rpN1Range, rpMRange, rpPRange, rpDRange, rpKRange,
      rpWRange, rpWNRange, rpWMRange, rpWKRange]; congr 1)
  all_goals first | exact hn | exact hm | exact hP | exact hd | exact hK | exact hW | exact hwn | exact hwm | exact hwk | simp [normConnToRaw]

lemma rawParentWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawParentWires (buildRawParams (normConnToRaw inst)) j.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offParent inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwn, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, _, _, hwnR, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawParentWires PolyWit.offParent; rw [hwn, hwnR]; simp only [Nat.zero_add]
  exact rawSliceWires_eq _ _

lemma rawDepthWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawDepthWires (buildRawParams (normConnToRaw inst)) j.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offDepth inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwn, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hD, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, _, hwnR, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawDepthWires; rw [hD, hwn, hwnR]; exact rawSliceWires_eq _ _

lemma rawPEdgeWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawPEdgeWires (buildRawParams (normConnToRaw inst)) j.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offPEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hwm, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, hPE, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, _, _, hwmR, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawPEdgeWires; rw [hPE, hwm, hwmR]; exact rawSliceWires_eq _ _

lemma rawCEdgeWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawCEdgeWires (buildRawParams (normConnToRaw inst)) j.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offCEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hwm, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, hCE, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, _, _, hwmR, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawCEdgeWires; rw [hCE, hwm, hwmR]; exact rawSliceWires_eq _ _

lemma rawSideWires_eq (inst : NormalizedConnInstance) (p : Fin (PolyWit.PCount inst)) :
    rawSideWires (buildRawParams (normConnToRaw inst)) p.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offSide inst + p.1 * 2) 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, hSide, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw2R⟩ := buildRawParams_ranges_eq inst
  unfold rawSideWires; rw [hSide, hw2R]; exact rawSliceWires_eq _ _

lemma rawRowWires_eq (inst : NormalizedConnInstance) (r : Fin (PolyWit.dDim inst)) :
    rawRowWires (buildRawParams (normConnToRaw inst)) r.1 =
      vecToList (PolyWit.sliceWires (PolyWit.offRows inst + r.1 * PolyWit.wK inst) (PolyWit.wK inst)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwk⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, _, _, _, _, hRows, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, _, _, _, hwkR, _⟩ := buildRawParams_ranges_eq inst
  unfold rawRowWires; rw [hRows, hwk, hwkR]; exact rawSliceWires_eq _ _

lemma rawZReWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawZReWires (buildRawParams (normConnToRaw inst)) j.1 = vecToList (PolyWit.zReWires inst j) := by
  obtain ⟨_, _, _, _, _, _, hBz, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, hZRe, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawZReWires PolyWit.zReWires; rw [hZRe, hBz, hWR]; exact rawSignExtWires_eq _ _ _

lemma rawZImWires_eq (inst : NormalizedConnInstance) (j : Fin inst.n) :
    rawZImWires (buildRawParams (normConnToRaw inst)) j.1 = vecToList (PolyWit.zImWires inst j) := by
  obtain ⟨_, _, _, _, _, _, hBz, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, hZIm, _, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawZImWires PolyWit.zImWires; rw [hZIm, hBz, hWR]; exact rawSignExtWires_eq _ _ _

lemma rawKappaWires_eq (inst : NormalizedConnInstance) (falseW : ℕ) (j : Fin inst.n) :
    rawKappaWires (buildRawParams (normConnToRaw inst)) falseW j.1 = vecToList (PolyWit.kappaWires inst falseW j) := by
  obtain ⟨_, _, _, _, _, _, hBz, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, hKap, _, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawKappaWires PolyWit.kappaWires; rw [hKap, hBz, hWR]; exact rawZeroExtWires_eq _ _ _ _

lemma rawDeltaWires_eq (inst : NormalizedConnInstance) :
    rawDeltaWires (buildRawParams (normConnToRaw inst)) = vecToList (PolyWit.deltaWires inst) := by
  obtain ⟨_, _, _, _, _, _, _, hBx, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hDel, _⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawDeltaWires PolyWit.deltaWires; rw [hDel, hBx, hWR]; exact rawSignExtWires_eq _ _ _

lemma rawXWires_eq (inst : NormalizedConnInstance) (r c : Fin (PolyWit.dDim inst)) :
    rawXWires (buildRawParams (normConnToRaw inst)) r.1 c.1 = vecToList (PolyWit.xWires inst r c) := by
  obtain ⟨_, _, _, _, hd, _, _, hBx, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hX⟩ := buildRawParams_eq_offs inst
  obtain ⟨_, _, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawXWires PolyWit.xWires; rw [hX, hd, hBx, hWR]; exact rawSignExtWires_eq _ _ _

lemma rawAlphaWireIdx_eq (inst : NormalizedConnInstance) (j : Fin inst.n) (e : Fin inst.numEdges) :
    rawAlphaWireIdx (buildRawParams (normConnToRaw inst)) j.1 e.1 = PolyWit.alphaWireIdx inst j e := by
  obtain ⟨_, hm, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨_, _, _, _, _, _, hAlp, _, _, _, _, _⟩ := buildRawParams_eq_offs inst
  unfold rawAlphaWireIdx PolyWit.alphaWireIdx; rw [hAlp, hm]

lemma rawDepthTable_eq (inst : NormalizedConnInstance) :
    rawDepthTable (buildRawParams (normConnToRaw inst)) =
      vec2ToList (fun k : Fin inst.n => PolyWit.sliceWires (PolyWit.offDepth inst + k.1 * PolyWit.wN inst) (PolyWit.wN inst)) := by
  have hR := buildRawParams_ranges_eq inst; dsimp only at hR
  unfold rawDepthTable vec2ToList; rw [hR.1]
  apply List.ext_getElem (by simp)
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  simpa using rawDepthWires_eq inst ⟨i, by simpa using hi⟩

lemma rawZReTable_eq (inst : NormalizedConnInstance) :
    rawZReTable (buildRawParams (normConnToRaw inst)) = vec2ToList (PolyWit.zReWires inst) := by
  have hR := buildRawParams_ranges_eq inst; dsimp only at hR
  unfold rawZReTable vec2ToList; rw [hR.1]
  apply List.ext_getElem (by simp)
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  simpa using rawZReWires_eq inst ⟨i, by simpa using hi⟩

lemma rawZImTable_eq (inst : NormalizedConnInstance) :
    rawZImTable (buildRawParams (normConnToRaw inst)) = vec2ToList (PolyWit.zImWires inst) := by
  have hR := buildRawParams_ranges_eq inst; dsimp only at hR
  unfold rawZImTable vec2ToList; rw [hR.1]
  apply List.ext_getElem (by simp)
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  simpa using rawZImWires_eq inst ⟨i, by simpa using hi⟩

lemma rawKappaTable_eq (inst : NormalizedConnInstance) (falseW : ℕ) :
    rawKappaTable (buildRawParams (normConnToRaw inst)) falseW = vec2ToList (PolyWit.kappaWires inst falseW) := by
  have hR := buildRawParams_ranges_eq inst; dsimp only at hR
  unfold rawKappaTable vec2ToList; rw [hR.1]
  apply List.ext_getElem (by simp)
  intro i hi _; simp only [List.getElem_map, List.getElem_range]
  simpa using rawKappaWires_eq inst falseW ⟨i, by simpa using hi⟩

lemma rawBuildTreeEdgeCheck_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) (j : Fin inst.n) :
    rawBuildTreeEdgeCheck (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) j.1 =
      (ofCB (PolyWit.buildTreeEdgeCheck inst bt c hec j).cb', (PolyWit.buildTreeEdgeCheck inst bt c hec j).wire) := by
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, _, _, _, _, _, _, hWNR, hWMR, _, _⟩ := buildRawParams_ranges_eq inst
  have hOffJ : (btEdgeOffW (baseTablesToRaw bt)).getD j.1 [] = vecToList (bt.edgeOffW j) := by
    simp only [btEdgeOffW, baseTablesToRaw, vec2ToList]
    rw [List.getD_eq_getElem _ _ (by simp [j.2])]; simp
  have hEndJ : (btEdgeEndW (baseTablesToRaw bt)).getD j.1 [] = vecToList (bt.edgeEndW j) := by
    simp only [btEdgeEndW, baseTablesToRaw, vec2ToList]
    rw [List.getD_eq_getElem _ _ (by simp [j.2])]; simp
  have hDj_lt : ∀ (c' : CircuitBuilder (PolyWit.witnessLen inst)) (k : Fin inst.n) i,
      PolyWit.sliceWires (PolyWit.offDepth inst + k.1 * PolyWit.wN inst) (PolyWit.wN inst) i < c'.numWires := fun c' k i => by
    have := PolyWit.fin_mul_add_le (b := PolyWit.wN inst) k; have := i.2
    unfold PolyWit.sliceWires CircuitBuilder.numWires PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows PolyWit.offSide PolyWit.offOwner PolyWit.offAlpha PolyWit.offKappa PolyWit.offZIm PolyWit.offZRe PolyWit.offCEdge PolyWit.offPEdge PolyWit.offDepth
    omega
  unfold rawBuildTreeEdgeCheck
  rw [hNR, hWNR, hWMR, hn,
      rawParentWires_eq inst j, rawDepthWires_eq inst j, rawPEdgeWires_eq inst j, rawCEdgeWires_eq inst j,
      rawDepthTable_eq inst, hOffJ, hEndJ]
  simp only [btEdgeOffW, btEdgeEndW, baseTablesToRaw]
  unfold PolyWit.buildTreeEdgeCheck
  apply sAndThen_ofCB _ _ (f2 := fun c' => rcbLtVec c' (List.range (PolyWit.wM inst)) (vecToList (PolyWit.sliceWires (PolyWit.offCEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst))) (vecToList (bt.edgeEndW j)))
  · apply sAndThen_ofCB _ _ (f2 := fun c' => rcbLeVec c' (List.range (PolyWit.wM inst)) (vecToList (bt.edgeOffW j)) (vecToList (PolyWit.sliceWires (PolyWit.offCEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst))))
    · apply sAndThen_ofCB _ _ (f2 := fun c' => let r := rcbSelectVec c' (List.range (PolyWit.wM inst)) (List.range (PolyWit.wN inst)) (List.range inst.n) (vecToList (PolyWit.sliceWires (PolyWit.offParent inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst))) (vec2ToList bt.edgeEndW); rcbLtVec r.1 (List.range (PolyWit.wM inst)) (vecToList (PolyWit.sliceWires (PolyWit.offPEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst))) r.2)
      · apply sAndThen_ofCB _ _ (f2 := fun c' => let r := rcbSelectVec c' (List.range (PolyWit.wM inst)) (List.range (PolyWit.wN inst)) (List.range inst.n) (vecToList (PolyWit.sliceWires (PolyWit.offParent inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst))) (vec2ToList bt.edgeOffW); rcbLeVec r.1 (List.range (PolyWit.wM inst)) r.2 (vecToList (PolyWit.sliceWires (PolyWit.offPEdge inst + j.1 * PolyWit.wM inst) (PolyWit.wM inst))))
        · apply sAndThen_ofCB _ _ (f2 := fun c' => let r := rcbSelectVec c' (List.range (PolyWit.wN inst)) (List.range (PolyWit.wN inst)) (List.range inst.n) (vecToList (PolyWit.sliceWires (PolyWit.offParent inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst))) (vec2ToList (fun k : Fin inst.n => PolyWit.sliceWires (PolyWit.offDepth inst + k.1 * PolyWit.wN inst) (PolyWit.wN inst))); rcbLtVec r.1 (List.range (PolyWit.wN inst)) r.2 (vecToList (PolyWit.sliceWires (PolyWit.offDepth inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst))))
          · rw [rcbSConstVec_ofCB c (PolyWit.wN inst) inst.n]
            rcases c.sConstVec (PolyWit.wN inst) inst.n with ⟨c1, wN_, e1, ltN, corN, sz1⟩; dsimp only
            exact rcbSLtVec_ofCB c1 (PolyWit.wN inst) _ wN_ (ha := PolyWit.parentWires_lt inst c1 j) (hb := ltN) (sa := fun w => PolyWit.decParent inst w j) (sb := fun _ => inst.n) (hsa := fun w => PolyWit.eval_sliceWires c1 _ (PolyWit.wN inst) _ w) (hsb := corN)
          · intro c2 _; dsimp only
            rw [rcbSSelectVec_ofCB (hN := inst.hn) (hidx := PolyWit.parentWires_lt inst c2 j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c2 _ (PolyWit.wN inst) _ w) (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := hDj_lt c2) (svals := fun k w => PolyWit.decDepth inst w k) (hsvals := fun k w => PolyWit.eval_sliceWires c2 _ (PolyWit.wN inst) _ w)]
            rcases c2.sSelectVec (PolyWit.wN inst) (PolyWit.wN inst) inst.n inst.hn _ (PolyWit.parentWires_lt inst c2 j) (sidx := fun w => PolyWit.decParent inst w j) (fun w => PolyWit.eval_sliceWires c2 _ (PolyWit.wN inst) _ w) (le_of_lt (nat_lt_two_pow_natBitLen inst.n)) _ (hDj_lt c2) (svals := fun k w => PolyWit.decDepth inst w k) (fun k w => PolyWit.eval_sliceWires c2 _ (PolyWit.wN inst) _ w) with ⟨c3, wDp, e3, ltDp, corDp, sz3⟩; dsimp only
            exact rcbSLtVec_ofCB c3 (PolyWit.wN inst) wDp _ (ha := ltDp) (hb := hDj_lt c3 j) (sb := fun w => PolyWit.decDepth inst w j) (hsa := corDp) (hsb := fun w => PolyWit.eval_sliceWires c3 _ (PolyWit.wN inst) _ w)
        · intro c5 e5; dsimp only; have eB := hec.trans e5
          rw [rcbSSelectVec_ofCB (hN := inst.hn) (hidx := PolyWit.parentWires_lt inst c5 j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c5 _ (PolyWit.wN inst) _ w) (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeOff k b) eB.1) (svals := fun k _ => edgeOffset inst k) (hsvals := fun k w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeOffW k) (bt.ltEdgeOff k) w, bt.corEdgeOff k w])]
          rcases c5.sSelectVec (PolyWit.wM inst) (PolyWit.wN inst) inst.n inst.hn _ (PolyWit.parentWires_lt inst c5 j) (sidx := fun w => PolyWit.decParent inst w j) (fun w => PolyWit.eval_sliceWires c5 _ (PolyWit.wN inst) _ w) (le_of_lt (nat_lt_two_pow_natBitLen inst.n)) bt.edgeOffW (fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeOff k b) eB.1) (svals := fun k _ => edgeOffset inst k) (fun k w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeOffW k) (bt.ltEdgeOff k) w, bt.corEdgeOff k w]) with ⟨c6, wOffP, e6, ltOffP, corOffP, sz6⟩; dsimp only
          exact rcbSLeVec_ofCB c6 (PolyWit.wM inst) wOffP _ (ha := ltOffP) (hb := PolyWit.pEdgeWires_lt inst c6 j) (sb := fun w => PolyWit.decPEdge inst w j) (hsa := corOffP) (hsb := fun w => PolyWit.eval_sliceWires c6 _ (PolyWit.wM inst) _ w)
      · intro c8 e8; dsimp only; have eB := hec.trans e8
        rw [rcbSSelectVec_ofCB (hN := inst.hn) (hidx := PolyWit.parentWires_lt inst c8 j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c8 _ (PolyWit.wN inst) _ w) (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeEnd k b) eB.1) (svals := fun k _ => edgeOffset inst k + (inst.pieces k).edges.length) (hsvals := fun k w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeEndW k) (bt.ltEdgeEnd k) w, bt.corEdgeEnd k w])]
        rcases c8.sSelectVec (PolyWit.wM inst) (PolyWit.wN inst) inst.n inst.hn _ (PolyWit.parentWires_lt inst c8 j) (sidx := fun w => PolyWit.decParent inst w j) (fun w => PolyWit.eval_sliceWires c8 _ (PolyWit.wN inst) _ w) (le_of_lt (nat_lt_two_pow_natBitLen inst.n)) bt.edgeEndW (fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeEnd k b) eB.1) (svals := fun k _ => edgeOffset inst k + (inst.pieces k).edges.length) (fun k w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeEndW k) (bt.ltEdgeEnd k) w, bt.corEdgeEnd k w]) with ⟨c9, wEndP, e9, ltEndP, corEndP, sz9⟩; dsimp only
        exact rcbSLtVec_ofCB c9 (PolyWit.wM inst) _ wEndP (ha := PolyWit.pEdgeWires_lt inst c9 j) (hb := ltEndP) (sa := fun w => PolyWit.decPEdge inst w j) (hsa := fun w => PolyWit.eval_sliceWires c9 _ (PolyWit.wM inst) _ w) (hsb := corEndP)
    · intro c11 e11; dsimp only; have eB := hec.trans e11
      exact rcbSLeVec_ofCB c11 (PolyWit.wM inst) (bt.edgeOffW j) _ (ha := fun b => Nat.lt_of_lt_of_le (bt.ltEdgeOff j b) eB.1) (hb := PolyWit.cEdgeWires_lt inst c11 j) (sa := fun _ => edgeOffset inst j) (sb := fun w => PolyWit.decCEdge inst w j) (hsa := fun w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeOffW j) (bt.ltEdgeOff j) w, bt.corEdgeOff j w]) (hsb := fun w => PolyWit.eval_sliceWires c11 _ (PolyWit.wM inst) _ w)
  · intro c13 e13; dsimp only; have eB := hec.trans e13
    exact rcbSLtVec_ofCB c13 (PolyWit.wM inst) _ (bt.edgeEndW j) (ha := PolyWit.cEdgeWires_lt inst c13 j) (hb := fun b => Nat.lt_of_lt_of_le (bt.ltEdgeEnd j b) eB.1) (sa := fun w => PolyWit.decCEdge inst w j) (sb := fun _ => edgeOffset inst j + (inst.pieces j).edges.length) (hsa := fun w => PolyWit.eval_sliceWires c13 _ (PolyWit.wM inst) _ w) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext eB (bt.edgeEndW j) (bt.ltEdgeEnd j) w, bt.corEdgeEnd j w])

lemma rawBuildTreeCheck_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst) :
    rawBuildTreeCheck (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) =
      (ofCB (PolyWit.buildTreeCheck inst bt).cb', (PolyWit.buildTreeCheck inst bt).wire) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨hn, _, _, hK, _, _, _, _, _, _, _, _⟩ := buildRawParams_eq_dims inst
  obtain ⟨hNR, hN1R, _, hPR, hDR, _, _, hWNR, _, hWKR, hW2R⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildTreeCheck PolyWit.buildTreeCheck
  dsimp only [btCB, baseTablesToRaw]
  apply sAndThen_ofCB _ _ (f2 := fun c => rcbAll (fun t => let r := rcbConstVec t.2.1 (rpWKRange t.1) (rpK t.1); rcbLtVec r.1 (rpWKRange t.1) (rawRowWires t.1 t.2.2) r.2) P c (rpDRange P))
  · apply sAndThen_ofCB _ _ (f2 := fun c => rcbAll (fun t => let r := rcbConstVec t.2.1 (rpW2Range t.1) 3; rcbLtVec r.1 (rpW2Range t.1) (rawSideWires t.1 t.2.2) r.2) P c (rpPRange P))
    · apply sAndThen_ofCB _ _ (f2 := fun c => rcbAll (fun t => rawBuildTreeEdgeCheck t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, baseTablesToRaw bt) c (rpN1Range P))
      · apply sAndThen_ofCB _ _ (f2 := fun c => rcbAll (fun t => let r := rcbConstVec t.2.1 (rpWNRange t.1) (rpN t.1); rcbLtVec r.1 (rpWNRange t.1) (rawDepthWires t.1 t.2.2) r.2) P c (rpNRange P))
        · rw [hWNR, show rawDepthWires P 0 = vecToList (PolyWit.sliceWires (PolyWit.offDepth inst + 0 * PolyWit.wN inst) (PolyWit.wN inst)) from rawDepthWires_eq inst ⟨0, inst.hn⟩]
          rw [rcbSConstVec_ofCB bt.cb (PolyWit.wN inst) 0]
          rcases bt.cb.sConstVec (PolyWit.wN inst) 0 with ⟨c1, w0, e1, lt0, cor0, sz1⟩; dsimp only
          have hD0_lt : ∀ i, PolyWit.sliceWires (PolyWit.offDepth inst + 0 * PolyWit.wN inst) (PolyWit.wN inst) i < c1.numWires := fun i => by
            have := PolyWit.fin_mul_add_le (b := PolyWit.wN inst) (⟨0, inst.hn⟩ : Fin inst.n); have := i.2
            unfold PolyWit.sliceWires CircuitBuilder.numWires PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows PolyWit.offSide PolyWit.offOwner PolyWit.offAlpha PolyWit.offKappa PolyWit.offZIm PolyWit.offZRe PolyWit.offCEdge PolyWit.offPEdge PolyWit.offDepth; omega
          exact rcbSEqVec_ofCB c1 (PolyWit.wN inst) _ w0 (ha := hD0_lt) (hb := lt0) (sa := fun w => PolyWit.decDepth inst w ⟨0, inst.hn⟩) (sb := fun _ => 0) (hsa := fun w => PolyWit.eval_sliceWires c1 _ (PolyWit.wN inst) _ w) (hsb := cor0)
        · intro c1 _; rw [hNR]
          exact rcbAll_ofCB _ P c1 inst.n _ _ _ (fun j c _ => by
            dsimp only; rw [hWNR, hn, rawDepthWires_eq inst j]
            rw [rcbSConstVec_ofCB c (PolyWit.wN inst) inst.n]
            rcases c.sConstVec (PolyWit.wN inst) inst.n with ⟨c', wN_, e', ltN, corN, sz'⟩; dsimp only
            have hDj_lt : ∀ i, PolyWit.sliceWires (PolyWit.offDepth inst + j.1 * PolyWit.wN inst) (PolyWit.wN inst) i < c'.numWires := fun i => by
              have := PolyWit.fin_mul_add_le (b := PolyWit.wN inst) j; have := i.2
              unfold PolyWit.sliceWires CircuitBuilder.numWires PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows PolyWit.offSide PolyWit.offOwner PolyWit.offAlpha PolyWit.offKappa PolyWit.offZIm PolyWit.offZRe PolyWit.offCEdge PolyWit.offPEdge PolyWit.offDepth; omega
            exact rcbSLtVec_ofCB c' (PolyWit.wN inst) _ wN_ (ha := hDj_lt) (hb := ltN) (sa := fun w => PolyWit.decDepth inst w j) (sb := fun _ => inst.n) (hsa := fun w => PolyWit.eval_sliceWires c' _ (PolyWit.wN inst) _ w) (hsb := corN))
      · intro c2 e2; rw [hN1R]
        exact rcbAll_ofCB _ (P, baseTablesToRaw bt) c2 (inst.n - 1) _ _ _ (fun idx c hc => by
          dsimp only; exact rawBuildTreeEdgeCheck_ofCB inst bt c (e2.trans hc) ⟨idx.1 + 1, by omega⟩)
    · intro c3 _; rw [hPR]
      exact rcbAll_ofCB _ P c3 (PolyWit.PCount inst) _ _ _ (fun p c _ => by
        dsimp only; rw [hW2R, rawSideWires_eq inst p]
        rw [rcbSConstVec_ofCB c 2 3]
        rcases c.sConstVec 2 3 with ⟨c', w3, e', lt3, cor3, sz'⟩; dsimp only
        have hSp_lt : ∀ i, PolyWit.sliceWires (PolyWit.offSide inst + p.1 * 2) 2 i < c'.numWires := fun i => by
          have := PolyWit.fin_mul_add_le (b := 2) p; have := i.2
          unfold PolyWit.sliceWires CircuitBuilder.numWires PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows PolyWit.offSide; omega
        exact rcbSLtVec_ofCB c' 2 _ w3 (ha := hSp_lt) (hb := lt3) (sa := fun w => PolyWit.decSide inst w p) (sb := fun _ => 3) (hsa := fun w => PolyWit.eval_sliceWires c' _ 2 _ w) (hsb := cor3))
  · intro c4 _; rw [hDR]
    exact rcbAll_ofCB _ P c4 (PolyWit.dDim inst) _ _ _ (fun r c _ => by
      dsimp only; rw [hWKR, hK, rawRowWires_eq inst r]
      rw [rcbSConstVec_ofCB c (PolyWit.wK inst) (PolyWit.KRows inst)]
      rcases c.sConstVec (PolyWit.wK inst) (PolyWit.KRows inst) with ⟨c', wK_, e', ltK, corK, sz'⟩; dsimp only
      have hRr_lt : ∀ i, PolyWit.sliceWires (PolyWit.offRows inst + r.1 * PolyWit.wK inst) (PolyWit.wK inst) i < c'.numWires := fun i => by
        have := PolyWit.fin_mul_add_le (b := PolyWit.wK inst) r; have := i.2
        unfold PolyWit.sliceWires CircuitBuilder.numWires PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows; omega
      exact rcbSLtVec_ofCB c' (PolyWit.wK inst) _ wK_ (ha := hRr_lt) (hb := ltK) (sa := fun w => PolyWit.decRow inst w r) (sb := fun _ => PolyWit.KRows inst) (hsa := fun w => PolyWit.eval_sliceWires c' _ (PolyWit.wK inst) _ w) (hsb := corK))

/-! ## Section 5: Stage 2 (`rawBuildStdZCheck`) -/

def rawBuildStdZStep (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j : ℕ) : RawCB × ℕ :=
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j
  let peW := rawPEdgeWires P j
  let ceW := rawCEdgeWires P j
  let r1 := rcbSelectVec c wR wnR nR pjW (rawZReTable P)
  let r2 := rcbSelectVec r1.1 wR wnR nR pjW (rawZImTable P)
  let r3 := rcbSelectVec r2.1 wR wmR mR peW (btEVReW bt)
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btEVImW bt)
  let r5 := rcbSelectVec r4.1 wR wmR mR ceW (btEVReW bt)
  let r6 := rcbSelectVec r5.1 wR wmR mR ceW (btEVImW bt)
  let r7 := rcbIntNeg r6.1 wR r6.2
  let r8 := rcbGaussMul r7.1 wR r1.2 r2.2 r3.2 r4.2
  let r9 := rcbGaussMul r8.1 wR r8.2.1 r8.2.2 r5.2 r7.2
  let r10 := rcbIntNeg r9.1 wR r9.2.1
  let r11 := rcbIntNeg r10.1 wR r9.2.2
  let r12 := rcbEqVec r11.1 wR (rawZReWires P j) r10.2
  let r13 := rcbEqVec r12.1 wR (rawZImWires P j) r11.2
  rcbAnd r13.1 r12.2 r13.2

def rawBuildStdZCheck (P : RawParams) (bt : RawBaseTables) (c : RawCB) : RawCB × ℕ :=
  let wR := rpWRange P
  let r1a := rcbIntConst c wR 1
  let rRe0 := rcbEqVec r1a.1 wR (rawZReWires P 0) r1a.2
  let r2a := rcbIntConst rRe0.1 wR 0
  let rIm0 := rcbEqVec r2a.1 wR (rawZImWires P 0) r2a.2
  let r0 := rcbAnd rIm0.1 rRe0.2 rIm0.2
  let rAll := rcbAll (fun (t : (RawParams × RawBaseTables) × RawCB × ℕ) =>
    rawBuildStdZStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, bt) r0.1 (rpN1Range P)
  rcbAnd rAll.1 r0.2 rAll.2

lemma rawBuildStdZStep_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildStdZStep t.1.1 t.1.2 t.2.1 t.2.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)
  let T := (RawParams × RawBaseTables) × (RawCB × ℕ)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hj : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hwmR := PolyTM.comp hP rpWMRange_polyTM
  have hnR := PolyTM.comp hP rpNRange_polyTM
  have hmR := PolyTM.comp hP rpMRange_polyTM
  have hPj := PolyTM.comp (PolyTM.pair hP hj) rawParentWires_polyTM
  have hPE := PolyTM.comp (PolyTM.pair hP hj) rawPEdgeWires_polyTM
  have hCE := PolyTM.comp (PolyTM.pair hP hj) rawCEdgeWires_polyTM
  have hZReT := PolyTM.comp hP rawZReTable_polyTM
  have hZImT := PolyTM.comp hP rawZImTable_polyTM
  have hEVRe := PolyTM.comp hbt btEVReW_polyTM
  have hEVIm := PolyTM.comp hbt btEVImW_polyTM
  let f1 : T → RawCB × List ℕ := fun t => rcbSelectVec t.2.1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (rawZReTable t.1.1)
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hZReT)) rcbSelectVec_polyTM)
  let f2 : T → RawCB × List ℕ := fun t => rcbSelectVec (f1 t).1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (rawZImTable t.1.1)
  have hr2 : PolyTM E (encProd encRawCB (encList encNat)) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hZImT)) rcbSelectVec_polyTM)
  let f3 : T → RawCB × List ℕ := fun t => rcbSelectVec (f2 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2) (btEVReW t.1.2)
  have hr3 : PolyTM E (encProd encRawCB (encList encNat)) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hEVRe)) rcbSelectVec_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rcbSelectVec (f3 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2) (btEVImW t.1.2)
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hEVIm)) rcbSelectVec_polyTM)
  let f5 : T → RawCB × List ℕ := fun t => rcbSelectVec (f4 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawCEdgeWires t.1.1 t.2.2) (btEVReW t.1.2)
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hCE hEVRe)) rcbSelectVec_polyTM)
  let f6 : T → RawCB × List ℕ := fun t => rcbSelectVec (f5 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawCEdgeWires t.1.1 t.2.2) (btEVImW t.1.2)
  have hr6 : PolyTM E (encProd encRawCB (encList encNat)) f6 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hCE hEVIm)) rcbSelectVec_polyTM)
  let f7 : T → RawCB × List ℕ := fun t => rcbIntNeg (f6 t).1 (rpWRange t.1.1) (f6 t).2
  have hr7 : PolyTM E (encProd encRawCB (encList encNat)) f7 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr6) hwR) (PolyTM.snd_of hr6)) rcbIntNeg_polyTM)
  let f8 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f7 t).1 (rpWRange t.1.1) (f1 t).2 (f2 t).2 (f3 t).2 (f4 t).2
  have hr8 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f8 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr7) hwR)
      (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4)))) rcbGaussMul_polyTM)
  let f9 : T → RawCB × List ℕ × List ℕ := fun t => rcbGaussMul (f8 t).1 (rpWRange t.1.1) (f8 t).2.1 (f8 t).2.2 (f5 t).2 (f7 t).2
  have hr9 : PolyTM E (encProd encRawCB (encProd (encList encNat) (encList encNat))) f9 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr8) hwR)
      (PolyTM.pair (PolyTM.snd_of hr8) (PolyTM.pair (PolyTM.snd_of hr5) (PolyTM.snd_of hr7)))) rcbGaussMul_polyTM)
  let f10 : T → RawCB × List ℕ := fun t => rcbIntNeg (f9 t).1 (rpWRange t.1.1) (f9 t).2.1
  have hr10 : PolyTM E (encProd encRawCB (encList encNat)) f10 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr9) hwR) (PolyTM.fst_of (PolyTM.snd_of hr9))) rcbIntNeg_polyTM)
  let f11 : T → RawCB × List ℕ := fun t => rcbIntNeg (f10 t).1 (rpWRange t.1.1) (f9 t).2.2
  have hr11 : PolyTM E (encProd encRawCB (encList encNat)) f11 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr10) hwR) (PolyTM.snd_of (PolyTM.snd_of hr9))) rcbIntNeg_polyTM)
  have hZReJ := PolyTM.comp (PolyTM.pair hP hj) rawZReWires_polyTM
  have hZImJ := PolyTM.comp (PolyTM.pair hP hj) rawZImWires_polyTM
  let f12 : T → RawCB × ℕ := fun t => rcbEqVec (f11 t).1 (rpWRange t.1.1) (rawZReWires t.1.1 t.2.2) (f10 t).2
  have hr12 : PolyTM E (encProd encRawCB encNat) f12 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr11) hwR) (PolyTM.pair hZReJ (PolyTM.snd_of hr10))) rcbEqVec_polyTM)
  have hr13 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr12) hwR) (PolyTM.pair hZImJ (PolyTM.snd_of hr11))) rcbEqVec_polyTM
  have hres := PolyTM.comp₂ (PolyTM.fst_of hr13) (PolyTM.pair (PolyTM.snd_of hr12) (PolyTM.snd_of hr13)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawBuildStdZStep_extLen (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j Wlen : ℕ)
    (hW : 10 * (encProd encRawParams encRawBaseTables (P, bt)).length + 10 * natBitLen j + 20 ≤ Wlen)
    (hwf : ∀ k ≤ (Polynomial.C 400 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    c.ExtLen (rawBuildStdZStep P bt c j).1
      ((Polynomial.C 400 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length) (2 * Wlen + 2) ∧
    (encNat (rawBuildStdZStep P bt c j).2).length ≤ Wlen := by
  set M := (encProd encRawParams encRawBaseTables (P, bt)).length
  have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length _ _ (P, bt)
  have hbt_le : (encRawBaseTables bt).length ≤ M := right_le_encProd_length _ _ (P, bt)
  have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
  have h0 : 2 ≤ Wlen := by omega
  have hbtF := bt_fields_le bt
  have hEVRe_enc : (encList (encList encNat) (btEVReW bt)).length ≤ M := le_trans hbtF.2.2.2.2.2.2.2.1 hbt_le
  have hEVIm_enc : (encList (encList encNat) (btEVImW bt)).length ≤ M := le_trans hbtF.2.2.2.2.2.2.2.2.1 hbt_le
  have hPj_mem : ∀ w ∈ rawParentWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_mul_le_tri j (rpWN P); omega
  have hPE_mem : ∀ w ∈ rawPEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffPEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hCE_mem : ∀ w ∈ rawCEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffCEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hbz1_nb : natBitLen (rpBz P + 1) ≤ (encRawParams P).length + 2 := by
    have h1 := natBitLen_add_le_up (rpBz P) 1; have h2 : natBitLen 1 = 1 := by decide
    omega
  have hZRe_k : ∀ k, ∀ w ∈ rawZReWires P k, (encNat k).length ≤ M → (encNat w).length ≤ Wlen := fun k w hw hk => by
    have h1 := rawSignExtWires_mem_le _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffZRe P) (k * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri k (rpBz P + 1)
    have h4 := natBitLen_le_encNat_length k; omega
  have hZIm_k : ∀ k, ∀ w ∈ rawZImWires P k, (encNat k).length ≤ M → (encNat w).length ≤ Wlen := fun k w hw hk => by
    have h1 := rawSignExtWires_mem_le _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffZIm P) (k * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri k (rpBz P + 1)
    have h4 := natBitLen_le_encNat_length k; omega
  have hZRe_j : ∀ w ∈ rawZReWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSignExtWires_mem_le _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffZRe P) (j * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri j (rpBz P + 1); omega
  have hZIm_j : ∀ w ∈ rawZImWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSignExtWires_mem_le _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffZIm P) (j * (rpBz P + 1))
    have h3 := natBitLen_mul_le_tri j (rpBz P + 1); omega
  have hZReT : ∀ k, ∀ w ∈ (rawZReTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZReTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw; simp only [rawZReTable, List.getElem_map] at hw
      exact hZRe_k _ w hw (le_trans (encA_le_encList encNat (List.getElem_mem (by simpa [rawZReTable] using hk))) (le_trans hRg.1 hP_le))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
  have hZImT : ∀ k, ∀ w ∈ (rawZImTable P).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawZImTable P).length
    · rw [List.getD_eq_getElem _ _ hk] at hw; simp only [rawZImTable, List.getElem_map] at hw
      exact hZIm_k _ w hw (le_trans (encA_le_encList encNat (List.getElem_mem (by simpa [rawZImTable] using hk))) (le_trans hRg.1 hP_le))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
  have hEVRe_m : ∀ k, ∀ w ∈ (btEVReW bt).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    have := encList_list_getD_mem_le (btEVReW bt) k hw; omega
  have hEVIm_m : ∀ k, ∀ w ∈ (btEVImW bt).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    have := encList_list_getD_mem_le (btEVImW bt) k hw; omega
  set M2 := M * M
  have hG : (Polynomial.C 400 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval M =
      400 * M2 + 300 * M + 50 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, M2]; ring
  rw [hG] at hwf ⊢
  have hS1_g : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (show 10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hS3_g : (rpMRange P).length * (10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul (le_trans hRL.2.2.1 hP_le) (show 10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hGM_g : 4 * ((rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2)) +
      ((rpWRange P).length * 42 + 2) + ((rpWRange P).length * 20 + 1) ≤ 112 * M2 + 74 * M + 3 := by
    have hW_le : (rpWRange P).length ≤ M := le_trans hRL.2.2.2.2.2.2.1 hP_le
    have h1 := Nat.mul_le_mul hW_le (show (rpWRange P).length * 28 + 2 ≤ M * 28 + 2 by omega)
    have h2 : M * (M * 28 + 2) = 28 * M2 + 2 * M := by simp only [M2]; ring
    omega
  obtain ⟨e1, hm1⟩ := rcbSelectVec_extLen c (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZReTable P) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hZReT (fun k hk => hwf k (by omega))
  obtain ⟨e2, hm2⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawZImTable P) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hZImT (e1.fresh_shift (fun k hk => hwf k (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, hm3⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVReW bt) h0
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i) hEVRe_m (e12.fresh_shift (fun k hk => hwf k (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, hm4⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btEVImW bt) h0
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i) hEVIm_m (e13.fresh_shift (fun k hk => hwf k (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, hm5⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) (btEVReW bt) h0
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i) hEVRe_m (e14.fresh_shift (fun k hk => hwf k (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, hm6⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) (btEVImW bt) h0
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i) hEVIm_m (e15.fresh_shift (fun k hk => hwf k (by omega)))
  have e16 := e15.trans e6
  obtain ⟨e7, _, hm7⟩ := rcbIntNeg_extLen _ (rpWRange P) _ h0 (fun i _ => encList_getD_le_of_mem hm6 h0 i)
    (e16.fresh_shift (fun k hk => hwf k (by omega)))
  have e17 := e16.trans e7
  obtain ⟨e8, _, _, hm8re, hm8im⟩ := rcbGaussMul_extLen _ (rpWRange P) _ _ _ _ h0 hm1 hm2 hm3 hm4
    (e17.fresh_shift (fun k hk => hwf k (by omega)))
  have e18 := e17.trans e8
  obtain ⟨e9, _, _, hm9re, hm9im⟩ := rcbGaussMul_extLen _ (rpWRange P) _ _ _ _ h0 hm8re hm8im hm5 hm7
    (e18.fresh_shift (fun k hk => hwf k (by omega)))
  have e19 := e18.trans e9
  obtain ⟨e10, _, hm10⟩ := rcbIntNeg_extLen _ (rpWRange P) _ h0 (fun i _ => encList_getD_le_of_mem hm9re h0 i)
    (e19.fresh_shift (fun k hk => hwf k (by omega)))
  have e110 := e19.trans e10
  obtain ⟨e11, _, hm11⟩ := rcbIntNeg_extLen _ (rpWRange P) _ h0 (fun i _ => encList_getD_le_of_mem hm9im h0 i)
    (e110.fresh_shift (fun k hk => hwf k (by omega)))
  have e111 := e110.trans e11
  obtain ⟨e12', w12⟩ := rcbEqVec_extLen _ (rpWRange P) (rawZReWires P j) _
    (fun i _ => encList_getD_le_of_mem hZRe_j h0 i) (fun i _ => encList_getD_le_of_mem hm10 h0 i)
    (e111.fresh_shift (fun k hk => hwf k (by omega)))
  have e112 := e111.trans e12'
  obtain ⟨e13', w13⟩ := rcbEqVec_extLen _ (rpWRange P) (rawZImWires P j) _
    (fun i _ => encList_getD_le_of_mem hZIm_j h0 i) (fun i _ => encList_getD_le_of_mem hm11 h0 i)
    (e112.fresh_shift (fun k hk => hwf k (by omega)))
  have e113 := e112.trans e13'
  obtain ⟨e14', wRes⟩ := rcbAnd_extLen _ _ _ w12 w13 (e113.fresh_shift (fun k hk => hwf k (by omega)))
  exact ⟨(e113.trans e14').mono (by omega) le_rfl, wRes⟩

lemma rawBuildStdZCheck_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) encRawCB) (encProd encRawCB encNat)
      (fun p => rawBuildStdZCheck p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hc : PolyTM E encRawCB Prod.snd := PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hr1a := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.const E encInt 1)) rcbIntConst_polyTM
  have hZRe0 := PolyTM.comp (PolyTM.pair hP (PolyTM.const E encNat 0)) rawZReWires_polyTM
  have hrRe0 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1a) hwR) (PolyTM.pair hZRe0 (PolyTM.snd_of hr1a))) rcbEqVec_polyTM
  have hr2a := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hrRe0) hwR) (PolyTM.const E encInt 0)) rcbIntConst_polyTM
  have hZIm0 := PolyTM.comp (PolyTM.pair hP (PolyTM.const E encNat 0)) rawZImWires_polyTM
  have hrIm0 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2a) hwR) (PolyTM.pair hZIm0 (PolyTM.snd_of hr2a))) rcbEqVec_polyTM
  have hr0 := PolyTM.comp₂ (PolyTM.fst_of hrIm0) (PolyTM.pair (PolyTM.snd_of hrRe0) (PolyTM.snd_of hrIm0)) rcbAnd_polyTM
  have hstep : PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildStdZStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) := by
    have h := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.natSucc)))
      rawBuildStdZStep_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hAll := rcbAll_polyTM hstep (Polynomial.C 400 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50)
    (fun ctx c idx Wlen hW hwf => by
      rcases ctx with ⟨P, bt⟩
      have h1 := natBitLen_add_le_up idx 1
      have h2 := natBitLen_le_encNat_length idx
      have h3 : natBitLen 1 = 1 := by decide
      exact rawBuildStdZStep_extLen P bt c (idx + 1) Wlen (by omega) hwf)
  have hrAll := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of hr0) (PolyTM.comp hP rpN1Range_polyTM))) hAll
  have hres := PolyTM.comp₂ (PolyTM.fst_of hrAll) (PolyTM.pair (PolyTM.snd_of hr0) (PolyTM.snd_of hrAll)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawBuildStdZStep_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) (j : Fin inst.n) :
    rawBuildStdZStep (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) j.1 =
      (ofCB (PolyWit.buildStdZStep inst bt c hec j).cb', (PolyWit.buildStdZStep inst bt c hec j).wire) := by
  set P := buildRawParams (normConnToRaw inst)
  set btR := baseTablesToRaw bt
  obtain ⟨hNR, _, hMR, _, _, _, hWR, hWNR, hWMR, _, _⟩ := buildRawParams_ranges_eq inst
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j.1; let peW := rawPEdgeWires P j.1; let ceW := rawCEdgeWires P j.1
  let r1 := rcbSelectVec (ofCB c) wR wnR nR pjW (rawZReTable P)
  let r2 := rcbSelectVec r1.1 wR wnR nR pjW (rawZImTable P)
  let r3 := rcbSelectVec r2.1 wR wmR mR peW (btEVReW btR)
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btEVImW btR)
  let r5 := rcbSelectVec r4.1 wR wmR mR ceW (btEVReW btR)
  let r6 := rcbSelectVec r5.1 wR wmR mR ceW (btEVImW btR)
  let r7 := rcbIntNeg r6.1 wR r6.2
  let r8 := rcbGaussMul r7.1 wR r1.2 r2.2 r3.2 r4.2
  let r9 := rcbGaussMul r8.1 wR r8.2.1 r8.2.2 r5.2 r7.2
  let r10 := rcbIntNeg r9.1 wR r9.2.1
  let r11 := rcbIntNeg r10.1 wR r9.2.2
  let r12 := rcbEqVec r11.1 wR (rawZReWires P j.1) r10.2
  let r13 := rcbEqVec r12.1 wR (rawZImWires P j.1) r11.2
  let r14 := rcbAnd r13.1 r12.2 r13.2
  change r14 = (ofCB (PolyWit.buildStdZStep inst bt c hec j).cb', (PolyWit.buildStdZStep inst bt c hec j).wire)
  unfold PolyWit.buildStdZStep
  try dsimp (config := { iota := false }) only
  split; rename_i c1 zpRe e1 ltzpRe corzpRe sz1 h_s1
  have h1 : r1 = (ofCB c1, vecToList zpRe) := by
    dsimp only [r1, wR, wnR, nR, pjW]; rw [hWR, hWNR, hNR, rawParentWires_eq inst j, rawZReTable_eq inst]
    have h := rcbSSelectVec_ofCB c (WOf inst) (PolyWit.wN inst) inst.n (hN := inst.hn) _ (PolyWit.zReWires inst)
      (hidx := PolyWit.parentWires_lt inst c j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c _ (PolyWit.wN inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := PolyWit.zReWires_lt inst c)
      (svals := fun k w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).re) (hsvals := fun k w => PolyWit.eval_zReWires inst c k w)
    dsimp only at h; rw [h_s1] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c2 zpIm e2 ltzpIm corzpIm sz2 h_s2
  have h2 : r2 = (ofCB c2, vecToList zpIm) := by
    dsimp only [r2, wR, wnR, nR, pjW]; rw [h1, hWR, hWNR, hNR, rawParentWires_eq inst j, rawZImTable_eq inst]
    have h := rcbSSelectVec_ofCB c1 (WOf inst) (PolyWit.wN inst) inst.n (hN := inst.hn) _ (PolyWit.zImWires inst)
      (hidx := PolyWit.parentWires_lt inst c1 j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c1 _ (PolyWit.wN inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := PolyWit.zImWires_lt inst c1)
      (svals := fun k w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).im) (hsvals := fun k w => PolyWit.eval_zImWires inst c1 k w)
    dsimp only at h; rw [h_s2] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c3 psiRe e3 ltpsiRe corpsiRe sz3 h_s3
  have h3 : r3 = (ofCB c3, vecToList psiRe) := by
    dsimp only [r3, wR, wmR, mR, peW, btR, btEVReW, baseTablesToRaw]; rw [h2, hWR, hWMR, hMR, rawPEdgeWires_eq inst j]
    have eB2 := hec.trans (e1.trans e2)
    have h := rcbSSelectVec_ofCB c2 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVReW
      (hidx := PolyWit.pEdgeWires_lt inst c2 j) (sidx := fun w => PolyWit.decPEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c2 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB2.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB2 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w])
    dsimp only at h; rw [h_s3] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c4 psiIm e4 ltpsiIm corpsiIm sz4 h_s4
  have h4 : r4 = (ofCB c4, vecToList psiIm) := by
    dsimp only [r4, wR, wmR, mR, peW, btR, btEVImW, baseTablesToRaw]; rw [h3, hWR, hWMR, hMR, rawPEdgeWires_eq inst j]
    have eB3 := hec.trans (e1.trans (e2.trans e3))
    have h := rcbSSelectVec_ofCB c3 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVImW
      (hidx := PolyWit.pEdgeWires_lt inst c3 j) (sidx := fun w => PolyWit.decPEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c3 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB3.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB3 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w])
    dsimp only at h; rw [h_s4] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c5 chiRe e5 ltchiRe corchiRe sz5 h_s5
  have h5 : r5 = (ofCB c5, vecToList chiRe) := by
    dsimp only [r5, wR, wmR, mR, ceW, btR, btEVReW, baseTablesToRaw]; rw [h4, hWR, hWMR, hMR, rawCEdgeWires_eq inst j]
    have eB4 := hec.trans (e1.trans (e2.trans (e3.trans e4)))
    have h := rcbSSelectVec_ofCB c4 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVReW
      (hidx := PolyWit.cEdgeWires_lt inst c4 j) (sidx := fun w => PolyWit.decCEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c4 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB4.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB4 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w])
    dsimp only at h; rw [h_s5] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c6 chiIm e6 ltchiIm corchiIm sz6 h_s6
  have h6 : r6 = (ofCB c6, vecToList chiIm) := by
    dsimp only [r6, wR, wmR, mR, ceW, btR, btEVImW, baseTablesToRaw]; rw [h5, hWR, hWMR, hMR, rawCEdgeWires_eq inst j]
    have eB5 := hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))
    have h := rcbSSelectVec_ofCB c5 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eVImW
      (hidx := PolyWit.cEdgeWires_lt inst c5 j) (sidx := fun w => PolyWit.decCEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c5 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB5.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB5 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w])
    dsimp only at h; rw [h_s6] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c7 chiCIm e7 ltchiCIm corchiCIm sz7 h_s7
  have h7 : r7 = (ofCB c7, vecToList chiCIm) := by
    dsimp only [r7, wR]; rw [h6, hWR]
    have h := rcbSIntNeg_ofCB c6 (WOf inst) chiIm (ha := ltchiIm) (sa := fun w => (inst.allEdges.get (PolyWit.decCEdgeFin inst w j)).vec.im)
      (hsa := fun w => by rw [corchiIm w]; congr 1; exact PolyWit.select_decCEdgeFin inst w j (fun e => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im))
    dsimp only at h; rw [h_s7] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c8 p1Re p1Im e8 ltp1Re ltp1Im corp1Re corp1Im sz8 h_s8
  have h8 : r8 = (ofCB c8, vecToList p1Re, vecToList p1Im) := by
    dsimp only [r8, wR]; rw [h7, h1, h2, h3, h4, hWR]
    have e17 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))
    have e27 := e3.trans (e4.trans (e5.trans (e6.trans e7)))
    have e37 := e4.trans (e5.trans (e6.trans e7))
    have e47 := e5.trans (e6.trans e7)
    have h := rcbGaussMul_ofCB c7 (WOf inst) zpRe zpIm psiRe psiIm
      (fun i => Nat.lt_of_lt_of_le (ltzpRe i) e17.1) (fun i => Nat.lt_of_lt_of_le (ltzpIm i) e27.1)
      (fun i => Nat.lt_of_lt_of_le (ltpsiRe i) e37.1) (fun i => Nat.lt_of_lt_of_le (ltpsiIm i) e47.1)
      (sa := fun w => PolyWit.decZ inst w (PolyWit.decParentFin inst w j))
      (sb := fun w => (inst.allEdges.get (PolyWit.decPEdgeFin inst w j)).vec)
      (fun w => by rw [CircuitBuilder.eval_vec_ext e17 zpRe ltzpRe w, corzpRe w]; congr 1; exact PolyWit.select_decParentFin inst w j (fun k => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).re))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e27 zpIm ltzpIm w, corzpIm w]; congr 1; exact PolyWit.select_decParentFin inst w j (fun k => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w k).im))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e37 psiRe ltpsiRe w, corpsiRe w]; congr 1; exact PolyWit.select_decPEdgeFin inst w j (fun e => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e47 psiIm ltpsiIm w, corpsiIm w]; congr 1; exact PolyWit.select_decPEdgeFin inst w j (fun e => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im))
    dsimp only at h; rw [h_s8] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c9 p2Re p2Im e9 ltp2Re ltp2Im corp2Re corp2Im sz9 h_s9
  have h9 : r9 = (ofCB c9, vecToList p2Re, vecToList p2Im) := by
    dsimp only [r9, wR]; rw [h8, h5, h7, hWR]
    have e58 := e6.trans (e7.trans e8)
    have h := rcbGaussMul_ofCB c8 (WOf inst) p1Re p1Im chiRe chiCIm ltp1Re ltp1Im
      (fun i => Nat.lt_of_lt_of_le (ltchiRe i) e58.1) (fun i => Nat.lt_of_lt_of_le (ltchiCIm i) e8.1)
      (sa := fun w => PolyWit.decZ inst w (PolyWit.decParentFin inst w j) * (inst.allEdges.get (PolyWit.decPEdgeFin inst w j)).vec)
      (sb := fun w => (inst.allEdges.get (PolyWit.decCEdgeFin inst w j)).vec.conj) corp1Re corp1Im
      (fun w => by rw [CircuitBuilder.eval_vec_ext e58 chiRe ltchiRe w, corchiRe w]; congr 1; exact PolyWit.select_decCEdgeFin inst w j (fun e => CircuitBuilder.intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e8 chiCIm ltchiCIm w, corchiCIm w]; rfl)
    dsimp only at h; rw [h_s9] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c10 rRe e10 ltrRe corrRe sz10 h_s10
  have h10 : r10 = (ofCB c10, vecToList rRe) := by
    dsimp only [r10, wR]; rw [h9, hWR]
    have h := rcbSIntNeg_ofCB c9 (WOf inst) p2Re (ha := ltp2Re) (hsa := corp2Re)
    dsimp only at h; rw [h_s10] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c11 rIm e11 ltrIm corrIm sz11 h_s11
  have h11 : r11 = (ofCB c11, vecToList rIm) := by
    dsimp only [r11, wR]; rw [h10, h9, hWR]
    have h := rcbSIntNeg_ofCB c10 (WOf inst) p2Im (ha := fun i => Nat.lt_of_lt_of_le (ltp2Im i) e10.1) (hsa := fun w => by rw [CircuitBuilder.eval_vec_ext e10 p2Im ltp2Im w, corp2Im w])
    dsimp only at h; rw [h_s11] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c12 eqRe e12 lteqRe coreqRe sz12 h_s12
  have h12 : r12 = (ofCB c12, eqRe) := by
    dsimp only [r12, wR]; rw [h11, h10, hWR, rawZReWires_eq inst j]
    have h := rcbSEqVec_ofCB c11 (WOf inst) (PolyWit.zReWires inst j) rRe (ha := PolyWit.zReWires_lt inst c11 j)
      (hb := fun i => Nat.lt_of_lt_of_le (ltrRe i) e11.1) (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w j).re)
      (sb := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.stdZStepTarget inst w j).re)
      (hsa := fun w => PolyWit.eval_zReWires inst c11 j w) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext e11 rRe ltrRe w, corrRe w]; rfl)
    dsimp only at h; rw [h_s12] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c13 eqIm e13 lteqIm coreqIm sz13 h_s13
  have h13 : r13 = (ofCB c13, eqIm) := by
    dsimp only [r13, wR]; rw [h12, h11, hWR, rawZImWires_eq inst j]
    have h := rcbSEqVec_ofCB c12 (WOf inst) (PolyWit.zImWires inst j) rIm (ha := PolyWit.zImWires_lt inst c12 j)
      (hb := fun i => Nat.lt_of_lt_of_le (ltrIm i) e12.1) (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w j).im)
      (sb := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.stdZStepTarget inst w j).im)
      (hsa := fun w => PolyWit.eval_zImWires inst c12 j w) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext e12 rIm ltrIm w, corrIm w]; rfl)
    dsimp only at h; rw [h_s13] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c14 res e14 ltRes corRes sz14 h_s14
  dsimp only [r14]; rw [h13, h12]
  have h := rcbSAnd_ofCB c13 eqRe eqIm (hs₁ := Nat.lt_of_lt_of_le lteqRe e13.1) (hs₂ := lteqIm)
    (h₁ := fun w => by rw [e13.2 w eqRe lteqRe, coreqRe w]) (h₂ := coreqIm)
  dsimp only at h; rw [h_s14] at h; exact h

lemma rawBuildStdZCheck_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) :
    rawBuildStdZCheck (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) =
      (ofCB (PolyWit.buildStdZCheck inst bt c hec).cb', (PolyWit.buildStdZCheck inst bt c hec).wire) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, hN1R, _, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildStdZCheck PolyWit.buildStdZCheck; dsimp only
  apply sAndThen_ofCB _ _ (f2 := fun c' => rcbAll (fun t => rawBuildStdZStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, baseTablesToRaw bt) c' (rpN1Range P))
  · apply sAndThen_ofCB _ _ (f2 := fun c' => let r0a := rcbIntConst c' (rpWRange P) 0; rcbEqVec r0a.1 (rpWRange P) (rawZImWires P 0) r0a.2)
    · rw [hWR, show rawZReWires P 0 = vecToList (PolyWit.zReWires inst ⟨0, inst.hn⟩) from rawZReWires_eq inst ⟨0, inst.hn⟩]
      rw [rcbIntConst_ofCB c (WOf inst) 1]
      rcases c.sIntConst (WOf inst) 1 with ⟨c1, w1, e1, lt1, cor1, sz1⟩; dsimp only
      exact rcbSEqVec_ofCB c1 (WOf inst) (PolyWit.zReWires inst ⟨0, inst.hn⟩) w1 (ha := PolyWit.zReWires_lt inst c1 _) (hb := lt1) (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w ⟨0, inst.hn⟩).re) (sb := fun _ => CircuitBuilder.intToTwosNat (WOf inst) 1) (hsa := fun w => PolyWit.eval_zReWires inst c1 _ w) (hsb := cor1)
    · intro c1 _; dsimp only; rw [hWR, show rawZImWires P 0 = vecToList (PolyWit.zImWires inst ⟨0, inst.hn⟩) from rawZImWires_eq inst ⟨0, inst.hn⟩]
      rw [rcbIntConst_ofCB c1 (WOf inst) 0]
      rcases c1.sIntConst (WOf inst) 0 with ⟨c2, w0, e2, lt0, cor0, sz2⟩; dsimp only
      exact rcbSEqVec_ofCB c2 (WOf inst) (PolyWit.zImWires inst ⟨0, inst.hn⟩) w0 (ha := PolyWit.zImWires_lt inst c2 _) (hb := lt0) (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decZ inst w ⟨0, inst.hn⟩).im) (sb := fun _ => CircuitBuilder.intToTwosNat (WOf inst) 0) (hsa := fun w => PolyWit.eval_zImWires inst c2 _ w) (hsb := cor0)
  · intro c2 e2; rw [hN1R]
    exact rcbAll_ofCB _ (P, baseTablesToRaw bt) c2 (inst.n - 1) _ _ _ (fun idx c' hc' => by
      dsimp only; exact rawBuildStdZStep_ofCB inst bt c' (hec.trans (e2.trans hc')) ⟨idx.1 + 1, by omega⟩)

/-! ## Section 6: Stage 3 (`rawBuildKappaAlphaCheck`) -/

def rawBuildKAStep1 (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j : ℕ) :
    RawCB × List ℕ × List ℕ :=
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j
  let peW := rawPEdgeWires P j
  -- 1. Select κ_p
  let r1 := rcbSelectVec c wR wnR nR pjW (rawKappaTable P (btFalseW bt))
  -- 2. Select α_p : m wires
  let r2 := rcbBuildWireArray (fun (t : (RawParams × ℕ) × RawCB × ℕ) =>
    let P' := t.1.1; let j' := t.1.2; let e := t.2.2
    rcbSelectWire t.2.1 (rpWNRange P') (rpNRange P') (rawParentWires P' j')
      ((rpNRange P').map (fun k => rawAlphaWireIdx P' k e))) (P, j) r1.1 mR
  -- 3. Select α_p[ep]
  let r3 := rcbSelectWire r2.1 wmR mR peW r2.2
  -- 4. Select normSq[ep]
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btENSqW bt)
  -- 5. κ1 = if α_p[ep] then κ_p * normSq[ep] else κ_p
  let r5 := rcbMulVec r4.1 wR r1.2 r4.2
  let r6 := rcbMuxVec r5.1 wR r3.2 r5.2 r1.2
  (r6.1, r2.2, r6.2)

private def kaBuildAlpha1 (P : RawParams) (j : ℕ) (apW : List ℕ) (c : RawCB) : RawCB × List ℕ :=
  rcbBuildWireArray (fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
    let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2
    let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawPEdgeWires t.1.1 t.1.2.1)
    rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2) (P, j, apW) c (rpMRange P)

private def kaCheckAlpha (P : RawParams) (j : ℕ) (a1W : List ℕ) (c : RawCB) : RawCB × ℕ :=
  rcbAll (fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
    let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2
    let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawCEdgeWires t.1.1 t.1.2.1)
    let rc := rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2
    rcbIff rc.1 (rawAlphaWireIdx t.1.1 t.1.2.1 t.2.2) rc.2) (P, j, a1W) c (rpMRange P)

def rawBuildKAStep2 (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j : ℕ)
    (apW k1W : List ℕ) : RawCB × ℕ :=
  let wR := rpWRange P; let wmR := rpWMRange P; let mR := rpMRange P
  let ceW := rawCEdgeWires P j
  -- 6. α1 e = xor (α_p e) (e == decPEdge j)
  let r7 := kaBuildAlpha1 P j apW c
  -- 7. Select α1[ec]
  let r8 := rcbSelectWire r7.1 wmR mR ceW r7.2
  -- 8. Select normSq[ec]
  let r9 := rcbSelectVec r8.1 wR wmR mR ceW (btENSqW bt)
  -- 9. κ2 = if α1[ec] then κ1 * normSq[ec] else κ1
  let r10 := rcbMulVec r9.1 wR k1W r9.2
  let r11 := rcbMuxVec r10.1 wR r8.2 r10.2 k1W
  -- 10. Check κ_j == κ2
  let r12 := rcbEqVec r11.1 wR (rawKappaWires P (btFalseW bt) j) r11.2
  -- 11. Check ∀ e, decAlpha j e == xor (α1 e) (e == decCEdge j)
  let r13 := kaCheckAlpha P j r7.2 r12.1
  rcbAnd r13.1 r12.2 r13.2

def rawBuildKAStep (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j : ℕ) : RawCB × ℕ :=
  let s := rawBuildKAStep1 P bt c j
  rawBuildKAStep2 P bt s.1 j s.2.1 s.2.2

def rawBuildKappaAlphaCheck (P : RawParams) (bt : RawBaseTables) (c : RawCB) : RawCB × ℕ :=
  let wR := rpWRange P
  let r1a := rcbIntConst c wR 1
  let rK0 := rcbEqVec r1a.1 wR (rawKappaWires P (btFalseW bt) 0) r1a.2
  let rA0 := rcbAll (fun (t : RawParams × RawCB × ℕ) =>
    rcbNot t.2.1 (rawAlphaWireIdx t.1 0 t.2.2)) P rK0.1 (rpMRange P)
  let r0 := rcbAnd rA0.1 rK0.2 rA0.2
  let rAll := rcbAll (fun (t : (RawParams × RawBaseTables) × RawCB × ℕ) =>
    rawBuildKAStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, bt) r0.1 (rpN1Range P)
  rcbAnd rAll.1 r0.2 rAll.2

lemma rawBuildKAStep1_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat))
      (encProd encRawCB (encProd (encList encNat) (encList encNat)))
      (fun t => rawBuildKAStep1 t.1.1 t.1.2 t.2.1 t.2.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)
  let T := (RawParams × RawBaseTables) × (RawCB × ℕ)
  have hP : PolyTM E encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hj : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwnR := PolyTM.comp hP rpWNRange_polyTM
  have hwmR := PolyTM.comp hP rpWMRange_polyTM
  have hnR := PolyTM.comp hP rpNRange_polyTM
  have hmR := PolyTM.comp hP rpMRange_polyTM
  have hPj := PolyTM.comp (PolyTM.pair hP hj) rawParentWires_polyTM
  have hPE := PolyTM.comp (PolyTM.pair hP hj) rawPEdgeWires_polyTM
  have hCE := PolyTM.comp (PolyTM.pair hP hj) rawCEdgeWires_polyTM
  have hF := PolyTM.comp hbt btFalseW_polyTM
  have hENSq := PolyTM.comp hbt btENSqW_polyTM
  -- 1. Select κ_p
  have hKapT := PolyTM.comp (PolyTM.pair hP hF) rawKappaTable_polyTM
  let f1 : T → RawCB × List ℕ := fun t => rcbSelectVec t.2.1 (rpWRange t.1.1) (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.2.2) (rawKappaTable t.1.1 (btFalseW t.1.2))
  have hr1 : PolyTM E (encProd encRawCB (encList encNat)) f1 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hc (PolyTM.pair hwR (PolyTM.pair hwnR hnR))) (PolyTM.pair hPj hKapT)) rcbSelectVec_polyTM)
  -- 2. Select α_p
  have hstep2 : PolyTM (encProd (encProd encRawParams encNat) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rcbSelectWire t.2.1 (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.1.2)
        ((rpNRange t.1.1).map (fun k => rawAlphaWireIdx t.1.1 k t.2.2))) := by
    let E2 := encProd (encProd encRawParams encNat) (encProd encRawCB encNat)
    have hp : PolyTM E2 encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hj' : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hc' : PolyTM E2 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have he' : PolyTM E2 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hmapRaw : PolyTM (encProd (encProd encRawParams encNat) (encList encNat)) (encList encNat)
        (fun p => p.2.map (fun k => rawAlphaWireIdx p.1.1 k p.1.2)) :=
      PolyTM.listMap splitEncNat (f := fun (pe : RawParams × ℕ) (k : ℕ) => rawAlphaWireIdx pe.1 k pe.2)
        (PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair PolyTM.snd (PolyTM.snd_of PolyTM.fst))) rawAlphaWireIdx_polyTM))
    let fMap : (RawParams × ℕ) × (RawCB × ℕ) → List ℕ := fun t => (rpNRange t.1.1).map (fun k => rawAlphaWireIdx t.1.1 k t.2.2)
    have hmap : PolyTM E2 (encList encNat) fMap :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hp he') (PolyTM.comp hp rpNRange_polyTM)) hmapRaw)
    have h := PolyTM.comp (PolyTM.pair (PolyTM.pair hc' (PolyTM.pair (PolyTM.comp hp rpWNRange_polyTM) (PolyTM.comp hp rpNRange_polyTM)))
      (PolyTM.pair (PolyTM.comp (PolyTM.pair hp hj') rawParentWires_polyTM) hmap)) rcbSelectWire_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hArr2 := rcbBuildWireArray_polyTM hstep2 (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X)
    (fun ctx c e Wlen hW hwf => by
      rcases ctx with ⟨P, j⟩
      set M := (encProd encRawParams encNat (P, j)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length _ _ (P, j)
      have hj_le : (encNat j).length ≤ M := right_le_encProd_length _ _ (P, j)
      have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
      have h0 : 2 ≤ Wlen := by omega
      have hj_nb := natBitLen_le_encNat_length j; have he_nb := natBitLen_le_encNat_length e
      have hPj_m : ∀ w ∈ rawParentWires P j, (encNat w).length ≤ Wlen := fun w hw => by
        have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_mul_le_tri j (rpWN P); omega
      have hvals_m : ∀ k, (encNat (((rpNRange P).map (fun k => rawAlphaWireIdx P k e)).getD k 0)).length ≤ Wlen := fun k => by
        by_cases hk : k < ((rpNRange P).map (fun k => rawAlphaWireIdx P k e)).length
        · rw [List.getD_eq_getElem _ _ hk]; simp only [List.getElem_map]
          have hkm : (rpNRange P)[k]'(by simpa using hk) ∈ rpNRange P := List.getElem_mem _
          have hk_le : (encNat ((rpNRange P)[k]'(by simpa using hk))).length ≤ M := le_trans (encA_le_encList encNat hkm) (le_trans hRg.1 hP_le)
          have hk_nb := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa using hk))
          unfold rawAlphaWireIdx
          have h1 := encNat_add_bitLen_le (rpOffAlpha P + (rpNRange P)[k]'(by simpa using hk) * rpM P) e
          have h2 := natBitLen_add_le_up (rpOffAlpha P) ((rpNRange P)[k]'(by simpa using hk) * rpM P)
          have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa using hk)) (rpM P)
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp [encNat, natBitsLSB]; omega
      set M2 := M * M
      have hG : (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X).eval M = 20 * M2 + 10 * M := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, M2]; ring
      rw [hG] at hwf ⊢
      have hB : (rpNRange P).length * (10 * (rpWNRange P).length + 8) ≤ 20 * M2 + 10 * M := by
        have h1 := Nat.mul_le_mul (le_trans hRL.1 hP_le) (show 10 * (rpWNRange P).length + 8 ≤ 20 * M + 10 by omega)
        have h2 : M * (20 * M + 10) = 20 * M2 + 10 * M := by simp only [M2]; ring
        omega
      obtain ⟨e1, w1⟩ := rcbSelectWire_extLen c (rpWNRange P) (rpNRange P) (rawParentWires P j) _ h0
        (fun i _ => encList_getD_le_of_mem hPj_m h0 i) hvals_m (fun k hk => hwf k (by omega))
      exact ⟨e1.mono (by omega) le_rfl, w1⟩)
  let f2 : T → RawCB × List ℕ := fun t =>
    rcbBuildWireArray (fun (t' : (RawParams × ℕ) × RawCB × ℕ) =>
      rcbSelectWire t'.2.1 (rpWNRange t'.1.1) (rpNRange t'.1.1) (rawParentWires t'.1.1 t'.1.2)
        ((rpNRange t'.1.1).map (fun k => rawAlphaWireIdx t'.1.1 k t'.2.2))) (t.1.1, t.2.2) (f1 t).1 (rpMRange t.1.1)
  have hr2 : PolyTM E (encProd encRawCB (encList encNat)) f2 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP hj) (PolyTM.pair (PolyTM.fst_of hr1) hmR)) hArr2)
  -- 3, 4, 5, 6
  let f3 : T → RawCB × ℕ := fun t => rcbSelectWire (f2 t).1 (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2) (f2 t).2
  have hr3 : PolyTM E (encProd encRawCB encNat) f3 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair hwmR hmR)) (PolyTM.pair hPE (PolyTM.snd_of hr2))) rcbSelectWire_polyTM)
  let f4 : T → RawCB × List ℕ := fun t => rcbSelectVec (f3 t).1 (rpWRange t.1.1) (rpWMRange t.1.1) (rpMRange t.1.1) (rawPEdgeWires t.1.1 t.2.2) (btENSqW t.1.2)
  have hr4 : PolyTM E (encProd encRawCB (encList encNat)) f4 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hPE hENSq)) rcbSelectVec_polyTM)
  let f5 : T → RawCB × List ℕ := fun t => rcbMulVec (f4 t).1 (rpWRange t.1.1) (f1 t).2 (f4 t).2
  have hr5 : PolyTM E (encProd encRawCB (encList encNat)) f5 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr4) hwR) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr4))) rcbMulVec_polyTM)
  let f6 : T → RawCB × List ℕ := fun t => rcbMuxVec (f5 t).1 (rpWRange t.1.1) (f3 t).2 (f5 t).2 (f1 t).2
  have hr6 : PolyTM E (encProd encRawCB (encList encNat)) f6 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr5) hwR) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.pair (PolyTM.snd_of hr5) (PolyTM.snd_of hr1)))) rcbMuxVec_polyTM)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hr6) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr6)))

private lemma kaStep7_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encList encNat))) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2; let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawPEdgeWires t.1.1 t.1.2.1); rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2) := by
  let E7 := encProd (encProd encRawParams (encProd encNat (encList encNat))) (encProd encRawCB encNat)
  have hp : PolyTM E7 encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hj' : PolyTM E7 encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hap : PolyTM E7 (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc' : PolyTM E7 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have he' : PolyTM E7 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwm := PolyTM.comp hp rpWMRange_polyTM
  have hra := PolyTM.comp (PolyTM.pair (PolyTM.pair hc' hwm) he') rcbConstVec_polyTM
  have hrb := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hra) hwm) (PolyTM.pair (PolyTM.snd_of hra) (PolyTM.comp (PolyTM.pair hp hj') rawPEdgeWires_polyTM))) rcbEqVec_polyTM
  have hape := PolyTM.comp₂ hap he' (PolyTM.listGetD splitEncNat 0)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrb) (PolyTM.pair hape (PolyTM.snd_of hrb)) rcbXor_polyTM)

private lemma kaBuildAlpha1_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encList encNat))) encRawCB) (encProd encRawCB (encList encNat))
      (fun t => kaBuildAlpha1 t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  have hArr7 := rcbBuildWireArray_polyTM kaStep7_polyTM (Polynomial.C 15 * Polynomial.X + Polynomial.C 15)
    (fun ctx c e Wlen hW hwf => by
      rcases ctx with ⟨P, j, apW⟩
      set M := (encProd encRawParams (encProd encNat (encList encNat)) (P, j, apW)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, apW))
      have hj_le : (encNat j).length ≤ M := le_trans (left_le_encProd_length encNat (encList encNat) (j, apW)) (right_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, apW)))
      have hap_le : (encList encNat apW).length ≤ M := le_trans (right_le_encProd_length encNat (encList encNat) (j, apW)) (right_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, apW)))
      have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
      have h0 : 2 ≤ Wlen := by omega
      have hj_nb := natBitLen_le_encNat_length j
      have hPE_m : ∀ w ∈ rawPEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
        have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffPEdge P) (j * rpWM P)
        have h3 := natBitLen_mul_le_tri j (rpWM P); omega
      have hape_m : (encNat (apW.getD e 0)).length ≤ Wlen := by
        have h1 : ∀ w ∈ apW, (encNat w).length ≤ Wlen := fun w hw => le_trans (encA_le_encList encNat hw) (by omega)
        exact encList_getD_le_of_mem h1 h0 e
      have hG : (Polynomial.C 15 * Polynomial.X + Polynomial.C 15).eval M = 15 * M + 15 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hG] at hwf ⊢
      obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWMRange P) e (fun k hk => hwf k (by omega))
      obtain ⟨e2, w2⟩ := rcbEqVec_extLen _ (rpWMRange P) _ (rawPEdgeWires P j)
        (fun i _ => encList_getD_le_of_mem hm1 h0 i) (fun i _ => encList_getD_le_of_mem hPE_m h0 i)
        (e1.fresh_shift (fun k hk => hwf k (by omega)))
      have e12 := e1.trans e2
      obtain ⟨e3, w3⟩ := rcbXor_extLen _ _ _ hape_m w2 (e12.fresh_shift (fun k hk => hwf k (by omega)))
      exact ⟨(e12.trans e3).mono (by omega) le_rfl, w3⟩)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.comp (PolyTM.fst_of PolyTM.fst) rpMRange_polyTM))) hArr7)

private lemma kaStep13_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encList encNat))) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2; let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawCEdgeWires t.1.1 t.1.2.1)
        let rc := rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2; rcbIff rc.1 (rawAlphaWireIdx t.1.1 t.1.2.1 t.2.2) rc.2) := by
  let E13 := encProd (encProd encRawParams (encProd encNat (encList encNat))) (encProd encRawCB encNat)
  have hp : PolyTM E13 encRawParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
  have hj' : PolyTM E13 encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have ha1 : PolyTM E13 (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hc' : PolyTM E13 encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have he' : PolyTM E13 encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwm := PolyTM.comp hp rpWMRange_polyTM
  have hra := PolyTM.comp (PolyTM.pair (PolyTM.pair hc' hwm) he') rcbConstVec_polyTM
  have hrb := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hra) hwm) (PolyTM.pair (PolyTM.snd_of hra) (PolyTM.comp (PolyTM.pair hp hj') rawCEdgeWires_polyTM))) rcbEqVec_polyTM
  have ha1e := PolyTM.comp₂ ha1 he' (PolyTM.listGetD splitEncNat 0)
  have hrc := PolyTM.comp₂ (PolyTM.fst_of hrb) (PolyTM.pair ha1e (PolyTM.snd_of hrb)) rcbXor_polyTM
  have halp := PolyTM.comp (PolyTM.pair hp (PolyTM.pair hj' he')) rawAlphaWireIdx_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of hrc) (PolyTM.pair halp (PolyTM.snd_of hrc)) rcbIff_polyTM)

private lemma kaCheckAlpha_polyTM :
    PolyTM (encProd (encProd encRawParams (encProd encNat (encList encNat))) encRawCB) (encProd encRawCB encNat)
      (fun t => kaCheckAlpha t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  have hAll13 := rcbAll_polyTM kaStep13_polyTM (Polynomial.C 15 * Polynomial.X + Polynomial.C 25)
    (fun ctx c e Wlen hW hwf => by
      rcases ctx with ⟨P, j, a1W⟩
      set M := (encProd encRawParams (encProd encNat (encList encNat)) (P, j, a1W)).length
      have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, a1W))
      have hj_le : (encNat j).length ≤ M := le_trans (left_le_encProd_length encNat (encList encNat) (j, a1W)) (right_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, a1W)))
      have ha1_le : (encList encNat a1W).length ≤ M := le_trans (right_le_encProd_length encNat (encList encNat) (j, a1W)) (right_le_encProd_length encRawParams (encProd encNat (encList encNat)) (P, (j, a1W)))
      have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
      have h0 : 2 ≤ Wlen := by omega
      have hj_nb := natBitLen_le_encNat_length j; have he_nb := natBitLen_le_encNat_length e
      have hCE_m : ∀ w ∈ rawCEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
        have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffCEdge P) (j * rpWM P)
        have h3 := natBitLen_mul_le_tri j (rpWM P); omega
      have ha1e_m : (encNat (a1W.getD e 0)).length ≤ Wlen := by
        have h1 : ∀ w ∈ a1W, (encNat w).length ≤ Wlen := fun w hw => le_trans (encA_le_encList encNat hw) (by omega)
        exact encList_getD_le_of_mem h1 h0 e
      have halp_m : (encNat (rawAlphaWireIdx P j e)).length ≤ Wlen := by
        unfold rawAlphaWireIdx
        have h1 := encNat_add_bitLen_le (rpOffAlpha P + j * rpM P) e
        have h2 := natBitLen_add_le_up (rpOffAlpha P) (j * rpM P)
        have h3 := natBitLen_mul_le_tri j (rpM P); omega
      have hG : (Polynomial.C 15 * Polynomial.X + Polynomial.C 25).eval M = 15 * M + 25 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hG] at hwf ⊢
      obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen c (rpWMRange P) e (fun k hk => hwf k (by omega))
      obtain ⟨e2, w2⟩ := rcbEqVec_extLen _ (rpWMRange P) _ (rawCEdgeWires P j)
        (fun i _ => encList_getD_le_of_mem hm1 h0 i) (fun i _ => encList_getD_le_of_mem hCE_m h0 i)
        (e1.fresh_shift (fun k hk => hwf k (by omega)))
      have e12 := e1.trans e2
      obtain ⟨e3, w3⟩ := rcbXor_extLen _ _ _ ha1e_m w2 (e12.fresh_shift (fun k hk => hwf k (by omega)))
      have e13 := e12.trans e3
      obtain ⟨e4, w4⟩ := rcbIff_extLen _ _ _ halp_m w3 (e13.fresh_shift (fun k hk => hwf k (by omega)))
      exact ⟨(e13.trans e4).mono (by omega) le_rfl, w4⟩)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.comp (PolyTM.fst_of PolyTM.fst) rpMRange_polyTM))) hAll13)

lemma rawBuildKAStep2_polyTM :
    PolyTM (encProd (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB encNat)
      (fun t => rawBuildKAStep2 t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  let E := encProd (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd (encList encNat) (encList encNat))
  let T := ((RawParams × RawBaseTables) × (RawCB × ℕ)) × (List ℕ × List ℕ)
  have hP : PolyTM E encRawParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hbt : PolyTM E encRawBaseTables (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hc : PolyTM E encRawCB (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hj : PolyTM E encNat (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hapW : PolyTM E (encList encNat) (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hk1W : PolyTM E (encList encNat) (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hwmR := PolyTM.comp hP rpWMRange_polyTM
  have hmR := PolyTM.comp hP rpMRange_polyTM
  have hCE := PolyTM.comp (PolyTM.pair hP hj) rawCEdgeWires_polyTM
  have hF := PolyTM.comp hbt btFalseW_polyTM
  have hENSq := PolyTM.comp hbt btENSqW_polyTM
  let f7 : T → RawCB × List ℕ := fun t => kaBuildAlpha1 t.1.1.1 t.1.2.2 t.2.1 t.1.2.1
  have hr7 : PolyTM E (encProd encRawCB (encList encNat)) f7 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hj hapW)) hc) kaBuildAlpha1_polyTM)
  let f8 : T → RawCB × ℕ := fun t => rcbSelectWire (f7 t).1 (rpWMRange t.1.1.1) (rpMRange t.1.1.1) (rawCEdgeWires t.1.1.1 t.1.2.2) (f7 t).2
  have hr8 : PolyTM E (encProd encRawCB encNat) f8 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr7) (PolyTM.pair hwmR hmR)) (PolyTM.pair hCE (PolyTM.snd_of hr7))) rcbSelectWire_polyTM)
  let f9 : T → RawCB × List ℕ := fun t => rcbSelectVec (f8 t).1 (rpWRange t.1.1.1) (rpWMRange t.1.1.1) (rpMRange t.1.1.1) (rawCEdgeWires t.1.1.1 t.1.2.2) (btENSqW t.1.1.2)
  have hr9 : PolyTM E (encProd encRawCB (encList encNat)) f9 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr8) (PolyTM.pair hwR (PolyTM.pair hwmR hmR))) (PolyTM.pair hCE hENSq)) rcbSelectVec_polyTM)
  let f10 : T → RawCB × List ℕ := fun t => rcbMulVec (f9 t).1 (rpWRange t.1.1.1) t.2.2 (f9 t).2
  have hr10 : PolyTM E (encProd encRawCB (encList encNat)) f10 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr9) hwR) (PolyTM.pair hk1W (PolyTM.snd_of hr9))) rcbMulVec_polyTM)
  let f11 : T → RawCB × List ℕ := fun t => rcbMuxVec (f10 t).1 (rpWRange t.1.1.1) (f8 t).2 (f10 t).2 t.2.2
  have hr11 : PolyTM E (encProd encRawCB (encList encNat)) f11 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr10) hwR) (PolyTM.pair (PolyTM.snd_of hr8) (PolyTM.pair (PolyTM.snd_of hr10) hk1W))) rcbMuxVec_polyTM)
  have hKapJ := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hF) hj) rawKappaWires_polyTM
  let f12 : T → RawCB × ℕ := fun t => rcbEqVec (f11 t).1 (rpWRange t.1.1.1) (rawKappaWires t.1.1.1 (btFalseW t.1.1.2) t.1.2.2) (f11 t).2
  have hr12 : PolyTM E (encProd encRawCB encNat) f12 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr11) hwR) (PolyTM.pair hKapJ (PolyTM.snd_of hr11))) rcbEqVec_polyTM)
  let f13 : T → RawCB × ℕ := fun t => kaCheckAlpha t.1.1.1 t.1.2.2 (f7 t).2 (f12 t).1
  have hr13 : PolyTM E (encProd encRawCB encNat) f13 :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair (PolyTM.pair hP (PolyTM.pair hj (PolyTM.snd_of hr7))) (PolyTM.fst_of hr12)) kaCheckAlpha_polyTM)
  have hres := PolyTM.comp₂ (PolyTM.fst_of hr13) (PolyTM.pair (PolyTM.snd_of hr12) (PolyTM.snd_of hr13)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawBuildKAStep_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildKAStep t.1.1 t.1.2 t.2.1 t.2.2) := by
  have h1 := rawBuildKAStep1_polyTM
  have h := PolyTM.comp
    (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of h1) (PolyTM.snd_of PolyTM.snd))) (PolyTM.snd_of h1))
    rawBuildKAStep2_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawBuildKAStep_extLen (P : RawParams) (bt : RawBaseTables) (c : RawCB) (j Wlen : ℕ)
    (hW : 10 * (encProd encRawParams encRawBaseTables (P, bt)).length + 10 * natBitLen j + 20 ≤ Wlen)
    (hwf : ∀ k ≤ (Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length,
      (encNat (c.1.1 + c.1.2 + k)).length ≤ Wlen) :
    c.ExtLen (rawBuildKAStep P bt c j).1
      ((Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval
        (encProd encRawParams encRawBaseTables (P, bt)).length) (2 * Wlen + 2) ∧
    (encNat (rawBuildKAStep P bt c j).2).length ≤ Wlen := by
  set M := (encProd encRawParams encRawBaseTables (P, bt)).length
  have hP_le : (encRawParams P).length ≤ M := left_le_encProd_length _ _ (P, bt)
  have hbt_le : (encRawBaseTables bt).length ≤ M := right_le_encProd_length _ _ (P, bt)
  have hSc := rp_scalars_le P; have hOf := rp_offs_le P; have hRg := rp_ranges_le P; have hRL := rp_range_lens_le P
  have h0 : 2 ≤ Wlen := by omega
  have hbtF := bt_fields_le bt
  have hF_le : (encNat (btFalseW bt)).length ≤ M := le_trans hbtF.1 hbt_le
  have hF_nb := natBitLen_le_encNat_length (btFalseW bt)
  have hENSq_enc : (encList (encList encNat) (btENSqW bt)).length ≤ M := le_trans hbtF.2.2.2.2.2.2.2.2.2 hbt_le
  have hPj_mem : ∀ w ∈ rawParentWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_mul_le_tri j (rpWN P); omega
  have hPE_mem : ∀ w ∈ rawPEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffPEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hCE_mem : ∀ w ∈ rawCEdgeWires P j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawSliceWires_mem_le _ _ hw; have h2 := natBitLen_add_le_up (rpOffCEdge P) (j * rpWM P)
    have h3 := natBitLen_mul_le_tri j (rpWM P); omega
  have hKap_k : ∀ k, ∀ w ∈ rawKappaWires P (btFalseW bt) k, (encNat k).length ≤ M → (encNat w).length ≤ Wlen := fun k w hw hk => by
    have h1 := rawZeroExtWires_mem_le _ _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffKappa P) (k * rpBz P)
    have h3 := natBitLen_mul_le_tri k (rpBz P); have h4 := natBitLen_le_encNat_length k; omega
  have hKap_j : ∀ w ∈ rawKappaWires P (btFalseW bt) j, (encNat w).length ≤ Wlen := fun w hw => by
    have h1 := rawZeroExtWires_mem_le _ _ _ _ hw
    have h2 := natBitLen_add_le_up (rpOffKappa P) (j * rpBz P)
    have h3 := natBitLen_mul_le_tri j (rpBz P); omega
  have hKapT : ∀ k, ∀ w ∈ (rawKappaTable P (btFalseW bt)).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    by_cases hk : k < (rawKappaTable P (btFalseW bt)).length
    · rw [List.getD_eq_getElem _ _ hk] at hw; simp only [rawKappaTable, List.getElem_map] at hw
      exact hKap_k _ w hw (le_trans (encA_le_encList encNat (List.getElem_mem (by simpa [rawKappaTable] using hk))) (le_trans hRg.1 hP_le))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw
  have hENSq_m : ∀ k, ∀ w ∈ (btENSqW bt).getD k [], (encNat w).length ≤ Wlen := fun k w hw => by
    have := encList_list_getD_mem_le (btENSqW bt) k hw; omega
  set M2 := M * M
  set M3 := M * M2
  have hG : (Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50).eval M =
      30 * M3 + 200 * M2 + 300 * M + 50 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, M3, M2]; ring
  rw [hG] at hwf ⊢
  -- Gate-count bounds for each of the 14 sub-steps:
  have hN_le : (rpNRange P).length ≤ M := le_trans hRL.1 hP_le
  have hM_le : (rpMRange P).length ≤ M := le_trans hRL.2.2.1 hP_le
  have hW_le : (rpWRange P).length ≤ M := le_trans hRL.2.2.2.2.2.2.1 hP_le
  have hWN_le : (rpWNRange P).length ≤ M := le_trans hRL.2.2.2.2.2.2.2.1 hP_le
  have hWM_le : (rpWMRange P).length ≤ M := le_trans hRL.2.2.2.2.2.2.2.2.1 hP_le
  have hB1 : (rpNRange P).length * (10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul hN_le (show 10 * (rpWNRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hB2 : (rpMRange P).length * ((rpNRange P).length * (10 * (rpWNRange P).length + 8)) ≤ 10 * M3 + 8 * M2 := by
    have h1 := Nat.mul_le_mul hN_le (show 10 * (rpWNRange P).length + 8 ≤ 10 * M + 8 by omega)
    have h1' : M * (10 * M + 8) = 10 * M2 + 8 * M := by simp only [M2]; ring
    have h2 := Nat.mul_le_mul hM_le (show (rpNRange P).length * (10 * (rpWNRange P).length + 8) ≤ 10 * M2 + 8 * M by omega)
    have h2' : M * (10 * M2 + 8 * M) = 10 * M3 + 8 * M2 := by simp only [M3, M2]; ring
    omega
  have hB3 : (rpMRange P).length * (10 * (rpWMRange P).length + 8) ≤ 10 * M2 + 8 * M := by
    have h1 := Nat.mul_le_mul hM_le (show 10 * (rpWMRange P).length + 8 ≤ 10 * M + 8 by omega)
    have h2 : M * (10 * M + 8) = 10 * M2 + 8 * M := by simp only [M2]; ring
    omega
  have hB4 : (rpMRange P).length * (10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1) ≤ 17 * M2 + M := by
    have h1 := Nat.mul_le_mul hM_le (show 10 * (rpWMRange P).length + 7 * (rpWRange P).length + 1 ≤ 17 * M + 1 by omega)
    have h2 : M * (17 * M + 1) = 17 * M2 + M := by simp only [M2]; ring
    omega
  have hB5 : (rpWRange P).length + (rpWRange P).length * ((rpWRange P).length * 28 + 2) ≤ 28 * M2 + 3 * M := by
    have h1 := Nat.mul_le_mul hW_le (show (rpWRange P).length * 28 + 2 ≤ M * 28 + 2 by omega)
    have h2 : M * (M * 28 + 2) = 28 * M2 + 2 * M := by simp only [M2]; ring
    omega
  have hB13 : (rpMRange P).length * (10 * (rpWMRange P).length + 17) + 1 ≤ 10 * M2 + 17 * M + 1 := by
    have h1 := Nat.mul_le_mul hM_le (show 10 * (rpWMRange P).length + 17 ≤ 10 * M + 17 by omega)
    have h2 : M * (10 * M + 17) = 10 * M2 + 17 * M := by simp only [M2]; ring
    omega
  -- Step 1
  obtain ⟨e1, hm1⟩ := rcbSelectVec_extLen c (rpWRange P) (rpWNRange P) (rpNRange P) (rawParentWires P j) (rawKappaTable P (btFalseW bt)) h0
    (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hKapT (fun k hk => hwf k (by omega))
  -- Step 2: rcbBuildWireArray
  obtain ⟨e2, _, hm2⟩ := rcbBuildWireArray_extLen (step := fun (t : (RawParams × ℕ) × RawCB × ℕ) =>
      rcbSelectWire t.2.1 (rpWNRange t.1.1) (rpNRange t.1.1) (rawParentWires t.1.1 t.1.2)
        ((rpNRange t.1.1).map (fun k => rawAlphaWireIdx t.1.1 k t.2.2)))
    (P, j) _ (rpMRange P) ((rpNRange P).length * (10 * (rpWNRange P).length + 8)) Wlen
    (fun c' e he hwf' => by
      have he_le : (encNat e).length ≤ M := le_trans (encA_le_encList encNat he) (le_trans hRg.2.2.1 hP_le)
      have he_nb := natBitLen_le_encNat_length e
      have hvals_m : ∀ k, (encNat (((rpNRange P).map (fun k => rawAlphaWireIdx P k e)).getD k 0)).length ≤ Wlen := fun k => by
        by_cases hk : k < ((rpNRange P).map (fun k => rawAlphaWireIdx P k e)).length
        · rw [List.getD_eq_getElem _ _ hk]; simp only [List.getElem_map]
          have hkm : (rpNRange P)[k]'(by simpa using hk) ∈ rpNRange P := List.getElem_mem _
          have hk_le : (encNat ((rpNRange P)[k]'(by simpa using hk))).length ≤ M := le_trans (encA_le_encList encNat hkm) (le_trans hRg.1 hP_le)
          have hk_nb := natBitLen_le_encNat_length ((rpNRange P)[k]'(by simpa using hk))
          unfold rawAlphaWireIdx
          have h1 := encNat_add_bitLen_le (rpOffAlpha P + (rpNRange P)[k]'(by simpa using hk) * rpM P) e
          have h2 := natBitLen_add_le_up (rpOffAlpha P) ((rpNRange P)[k]'(by simpa using hk) * rpM P)
          have h3 := natBitLen_mul_le_tri ((rpNRange P)[k]'(by simpa using hk)) (rpM P); omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp [encNat, natBitsLSB]; omega
      exact rcbSelectWire_extLen c' (rpWNRange P) (rpNRange P) (rawParentWires P j) _ h0
        (fun i _ => encList_getD_le_of_mem hPj_mem h0 i) hvals_m hwf')
    (e1.fresh_shift (fun k hk => hwf k (by omega)))
  have e12 := e1.trans e2
  -- Step 3
  obtain ⟨e3, w3⟩ := rcbSelectWire_extLen _ (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) _ h0
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i) (fun k => encList_getD_le_of_mem hm2 h0 k)
    (e12.fresh_shift (fun k hk => hwf k (by omega)))
  have e13 := e12.trans e3
  -- Step 4
  obtain ⟨e4, hm4⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawPEdgeWires P j) (btENSqW bt) h0
    (fun i _ => encList_getD_le_of_mem hPE_mem h0 i) hENSq_m (e13.fresh_shift (fun k hk => hwf k (by omega)))
  have e14 := e13.trans e4
  -- Step 5 & 6
  obtain ⟨e5, _, hm5⟩ := rcbMulVec_extLen _ (rpWRange P) _ _ h0
    hm1 (fun i _ => encList_getD_le_of_mem hm4 h0 i)
    (e14.fresh_shift (fun k hk => hwf k (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, _, hm6⟩ := rcbMuxVec_extLen _ (rpWRange P) _ _ _ w3
    (fun i _ => encList_getD_le_of_mem hm5 h0 i) (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e15.fresh_shift (fun k hk => hwf k (by omega)))
  have e16 := e15.trans e6
  -- Step 7: rcbBuildWireArray
  obtain ⟨e7, _, hm7⟩ := rcbBuildWireArray_extLen (step := fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
      let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2
      let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawPEdgeWires t.1.1 t.1.2.1)
      rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2)
    (P, j, _) _ (rpMRange P) (10 * (rpWMRange P).length + 8) Wlen
    (fun c' e _ hwf' => by
      obtain ⟨ea, _, hma⟩ := rcbConstVec_extLen c' (rpWMRange P) e (fun k hk => hwf' k (by omega))
      obtain ⟨eb, wb⟩ := rcbEqVec_extLen _ (rpWMRange P) _ (rawPEdgeWires P j)
        (fun i _ => encList_getD_le_of_mem hma h0 i) (fun i _ => encList_getD_le_of_mem hPE_mem h0 i)
        (ea.fresh_shift (fun k hk => hwf' k (by omega)))
      have eab := ea.trans eb
      obtain ⟨ec, wc⟩ := rcbXor_extLen _ _ _ (encList_getD_le_of_mem hm2 h0 e) wb (eab.fresh_shift (fun k hk => hwf' k (by omega)))
      exact ⟨(eab.trans ec).mono (by omega) le_rfl, wc⟩)
    (e16.fresh_shift (fun k hk => hwf k (by omega)))
  have e17 := e16.trans e7
  -- Step 8, 9, 10, 11, 12
  obtain ⟨e8, w8⟩ := rcbSelectWire_extLen _ (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) _ h0
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i) (fun k => encList_getD_le_of_mem hm7 h0 k)
    (e17.fresh_shift (fun k hk => hwf k (by omega)))
  have e18 := e17.trans e8
  obtain ⟨e9, hm9⟩ := rcbSelectVec_extLen _ (rpWRange P) (rpWMRange P) (rpMRange P) (rawCEdgeWires P j) (btENSqW bt) h0
    (fun i _ => encList_getD_le_of_mem hCE_mem h0 i) hENSq_m (e18.fresh_shift (fun k hk => hwf k (by omega)))
  have e19 := e18.trans e9
  obtain ⟨e10, _, hm10⟩ := rcbMulVec_extLen _ (rpWRange P) _ _ h0
    hm6 (fun i _ => encList_getD_le_of_mem hm9 h0 i)
    (e19.fresh_shift (fun k hk => hwf k (by omega)))
  have e110 := e19.trans e10
  obtain ⟨e11, _, hm11⟩ := rcbMuxVec_extLen _ (rpWRange P) _ _ _ w8
    (fun i _ => encList_getD_le_of_mem hm10 h0 i) (fun i _ => encList_getD_le_of_mem hm6 h0 i)
    (e110.fresh_shift (fun k hk => hwf k (by omega)))
  have e111 := e110.trans e11
  obtain ⟨e12', w12⟩ := rcbEqVec_extLen _ (rpWRange P) (rawKappaWires P (btFalseW bt) j) _
    (fun i _ => encList_getD_le_of_mem hKap_j h0 i) (fun i _ => encList_getD_le_of_mem hm11 h0 i)
    (e111.fresh_shift (fun k hk => hwf k (by omega)))
  have e112 := e111.trans e12'
  -- Step 13: rcbAll
  have hStep13 : (rpMRange P).length * (10 * (rpWMRange P).length + 16 + 1) ≤ 27 * M2 := by
    have h1 : (rpMRange P).length * (rpWMRange P).length ≤ M2 := Nat.mul_le_mul (le_trans hRL.2.2.1 hP_le) (le_trans hRL.2.2.2.2.2.2.2.2.1 hP_le)
    have h2 : (rpMRange P).length ≤ M2 := le_trans (le_trans hRL.2.2.1 hP_le) (Nat.le_mul_self M)
    calc (rpMRange P).length * (10 * (rpWMRange P).length + 16 + 1)
        = 10 * ((rpMRange P).length * (rpWMRange P).length) + 17 * (rpMRange P).length := by ring
      _ ≤ 10 * M2 + 17 * M2 := by omega
      _ = 27 * M2 := by ring
  obtain ⟨e13', w13⟩ := rcbAll_extLen (step := fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
      let ra := rcbConstVec t.2.1 (rpWMRange t.1.1) t.2.2
      let rb := rcbEqVec ra.1 (rpWMRange t.1.1) ra.2 (rawCEdgeWires t.1.1 t.1.2.1)
      let rc := rcbXor rb.1 (t.1.2.2.getD t.2.2 0) rb.2
      rcbIff rc.1 (rawAlphaWireIdx t.1.1 t.1.2.1 t.2.2) rc.2)
    (P, j, _) _ (rpMRange P) (10 * (rpWMRange P).length + 16) Wlen
    (fun c' e he hwf' => by
      have he_le : (encNat e).length ≤ M := le_trans (encA_le_encList encNat he) (le_trans hRg.2.2.1 hP_le)
      have he_nb := natBitLen_le_encNat_length e
      have halp_m : (encNat (rawAlphaWireIdx P j e)).length ≤ Wlen := by
        unfold rawAlphaWireIdx
        have h1 := encNat_add_bitLen_le (rpOffAlpha P + j * rpM P) e
        have h2 := natBitLen_add_le_up (rpOffAlpha P) (j * rpM P)
        have h3 := natBitLen_mul_le_tri j (rpM P); omega
      obtain ⟨ea, _, hma⟩ := rcbConstVec_extLen c' (rpWMRange P) e (fun k hk => hwf' k (by omega))
      obtain ⟨eb, wb⟩ := rcbEqVec_extLen _ (rpWMRange P) _ (rawCEdgeWires P j)
        (fun i _ => encList_getD_le_of_mem hma h0 i) (fun i _ => encList_getD_le_of_mem hCE_mem h0 i)
        (ea.fresh_shift (fun k hk => hwf' k (by omega)))
      have eab := ea.trans eb
      obtain ⟨ec, wc⟩ := rcbXor_extLen _ _ _ (encList_getD_le_of_mem hm7 h0 e) wb (eab.fresh_shift (fun k hk => hwf' k (by omega)))
      have eac := eab.trans ec
      obtain ⟨ed, wd⟩ := rcbIff_extLen _ _ _ halp_m wc (eac.fresh_shift (fun k hk => hwf' k (by omega)))
      exact ⟨(eac.trans ed).mono (by omega) le_rfl, wd⟩)
    (e112.fresh_shift (fun k hk => hwf k (by omega)))
  have e113 := e112.trans e13'
  obtain ⟨e14', wRes⟩ := rcbAnd_extLen _ _ _ w12 w13 (e113.fresh_shift (fun k hk => hwf k (by omega)))
  exact ⟨(e113.trans e14').mono (by omega) le_rfl, wRes⟩

lemma rawBuildKappaAlphaCheck_polyTM :
    PolyTM (encProd (encProd encRawParams encRawBaseTables) encRawCB) (encProd encRawCB encNat)
      (fun p => rawBuildKappaAlphaCheck p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawParams encRawBaseTables) encRawCB
  have hP : PolyTM E encRawParams (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hbt : PolyTM E encRawBaseTables (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encRawCB Prod.snd := PolyTM.snd
  have hwR := PolyTM.comp hP rpWRange_polyTM
  have hF := PolyTM.comp hbt btFalseW_polyTM
  have hr1a := PolyTM.comp (PolyTM.pair (PolyTM.pair hc hwR) (PolyTM.const E encInt 1)) rcbIntConst_polyTM
  have hKap0 := PolyTM.comp (PolyTM.pair (PolyTM.pair hP hF) (PolyTM.const E encNat 0)) rawKappaWires_polyTM
  have hrK0 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hr1a) hwR) (PolyTM.pair hKap0 (PolyTM.snd_of hr1a))) rcbEqVec_polyTM
  have hstepA0 : PolyTM (encProd encRawParams (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rcbNot t.2.1 (rawAlphaWireIdx t.1 0 t.2.2)) := by
    let EA := encProd encRawParams (encProd encRawCB encNat)
    have hp : PolyTM EA encRawParams Prod.fst := PolyTM.fst
    have hc' : PolyTM EA encRawCB (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have he' : PolyTM EA encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hc'
      (PolyTM.comp (PolyTM.pair hp (PolyTM.pair (PolyTM.const EA encNat 0) he')) rawAlphaWireIdx_polyTM) rcbNot_polyTM)
  have hAllA0 := rcbAll_polyTM hstepA0 (Polynomial.C 2) (fun P c e Wlen hW hwf => by
    have hOf := rp_offs_le P; have he_nb := natBitLen_le_encNat_length e
    have halp : (encNat (rawAlphaWireIdx P 0 e)).length ≤ Wlen := by
      unfold rawAlphaWireIdx; simp only [zero_mul, add_zero]
      have h1 := encNat_add_bitLen_le (rpOffAlpha P) e; omega
    have hG : (Polynomial.C 2).eval (encRawParams P).length = 2 := by simp
    rw [hG] at hwf ⊢
    obtain ⟨e1, w1⟩ := rcbNot_extLen c _ halp (fun k hk => hwf k (by omega))
    exact ⟨e1.mono (by omega) le_rfl, w1⟩)
  have hrA0 := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.fst_of hrK0) (PolyTM.comp hP rpMRange_polyTM))) hAllA0
  have hr0 := PolyTM.comp₂ (PolyTM.fst_of hrA0) (PolyTM.pair (PolyTM.snd_of hrK0) (PolyTM.snd_of hrA0)) rcbAnd_polyTM
  have hstep : PolyTM (encProd (encProd encRawParams encRawBaseTables) (encProd encRawCB encNat)) (encProd encRawCB encNat)
      (fun t => rawBuildKAStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) := by
    have h := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.natSucc)))
      rawBuildKAStep_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hAll := rcbAll_polyTM hstep
    (Polynomial.C 30 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X * Polynomial.X + Polynomial.C 300 * Polynomial.X + Polynomial.C 50)
    (fun ctx c idx Wlen hW hwf => by
      rcases ctx with ⟨P, bt⟩
      have h1 := natBitLen_add_le_up idx 1
      have h2 := natBitLen_le_encNat_length idx
      have h3 : natBitLen 1 = 1 := by decide
      exact rawBuildKAStep_extLen P bt c (idx + 1) Wlen (by omega) hwf)
  have hrAll := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of hr0) (PolyTM.comp hP rpN1Range_polyTM))) hAll
  have hres := PolyTM.comp₂ (PolyTM.fst_of hrAll) (PolyTM.pair (PolyTM.snd_of hr0) (PolyTM.snd_of hrAll)) rcbAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawBuildKAStep_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) (j : Fin inst.n) :
    rawBuildKAStep (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) j.1 =
      (ofCB (PolyWit.buildKAStep inst bt c hec j).cb', (PolyWit.buildKAStep inst bt c hec j).wire) := by
  set P := buildRawParams (normConnToRaw inst)
  set btR := baseTablesToRaw bt
  obtain ⟨hNR, _, hMR, _, _, _, hWR, hWNR, hWMR, _, _⟩ := buildRawParams_ranges_eq inst
  let wR := rpWRange P; let wnR := rpWNRange P; let wmR := rpWMRange P
  let nR := rpNRange P; let mR := rpMRange P
  let pjW := rawParentWires P j.1; let peW := rawPEdgeWires P j.1; let ceW := rawCEdgeWires P j.1
  let r1 := rcbSelectVec (ofCB c) wR wnR nR pjW (rawKappaTable P (btFalseW btR))
  let r2 := rcbBuildWireArray (fun (t : (RawParams × ℕ) × RawCB × ℕ) =>
    let P' := t.1.1; let j' := t.1.2; let e := t.2.2
    rcbSelectWire t.2.1 (rpWNRange P') (rpNRange P') (rawParentWires P' j')
      ((rpNRange P').map (fun k => rawAlphaWireIdx P' k e))) (P, j.1) r1.1 mR
  let r3 := rcbSelectWire r2.1 wmR mR peW r2.2
  let r4 := rcbSelectVec r3.1 wR wmR mR peW (btENSqW btR)
  let r5 := rcbMulVec r4.1 wR r1.2 r4.2
  let r6 := rcbMuxVec r5.1 wR r3.2 r5.2 r1.2
  let r7 := rcbBuildWireArray (fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
    let P' := t.1.1; let j' := t.1.2.1; let apW := t.1.2.2; let e := t.2.2
    let ra := rcbConstVec t.2.1 (rpWMRange P') e
    let rb := rcbEqVec ra.1 (rpWMRange P') ra.2 (rawPEdgeWires P' j')
    rcbXor rb.1 (apW.getD e 0) rb.2) (P, j.1, r2.2) r6.1 mR
  let r8 := rcbSelectWire r7.1 wmR mR ceW r7.2
  let r9 := rcbSelectVec r8.1 wR wmR mR ceW (btENSqW btR)
  let r10 := rcbMulVec r9.1 wR r6.2 r9.2
  let r11 := rcbMuxVec r10.1 wR r8.2 r10.2 r6.2
  let r12 := rcbEqVec r11.1 wR (rawKappaWires P (btFalseW btR) j.1) r11.2
  let r13 := rcbAll (fun (t : (RawParams × ℕ × List ℕ) × RawCB × ℕ) =>
    let P' := t.1.1; let j' := t.1.2.1; let a1W := t.1.2.2; let e := t.2.2
    let ra := rcbConstVec t.2.1 (rpWMRange P') e
    let rb := rcbEqVec ra.1 (rpWMRange P') ra.2 (rawCEdgeWires P' j')
    let rc := rcbXor rb.1 (a1W.getD e 0) rb.2
    rcbIff rc.1 (rawAlphaWireIdx P' j' e) rc.2) (P, j.1, r7.2) r12.1 mR
  let r14 := rcbAnd r13.1 r12.2 r13.2
  change r14 = (ofCB (PolyWit.buildKAStep inst bt c hec j).cb', (PolyWit.buildKAStep inst bt c hec j).wire)
  unfold PolyWit.buildKAStep
  have hFlt : bt.falseW < c.numWires := Nat.lt_of_lt_of_le bt.ltFalse hec.1
  have hFcor : ∀ w, c.eval w bt.falseW hFlt = false := fun w => by rw [hec.2 w bt.falseW bt.ltFalse, bt.corFalse w]
  try dsimp (config := { iota := false }) only
  split; rename_i c1 kpW e1 ltkp corkp sz1 h_s1
  have h1 : r1 = (ofCB c1, vecToList kpW) := by
    dsimp only [r1, wR, wnR, nR, pjW, btR, btFalseW, baseTablesToRaw]; rw [hWR, hWNR, hNR, rawParentWires_eq inst j, rawKappaTable_eq inst bt.falseW]
    have h := rcbSSelectVec_ofCB c (WOf inst) (PolyWit.wN inst) inst.n (hN := inst.hn) _ (PolyWit.kappaWires inst bt.falseW)
      (hidx := PolyWit.parentWires_lt inst c j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c _ (PolyWit.wN inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := PolyWit.kappaWires_lt inst c bt.falseW hFlt)
      (svals := fun k w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w k : ℤ)) (hsvals := fun k w => PolyWit.eval_kappaWires inst c bt.falseW hFlt hFcor k w)
    dsimp only at h; rw [h_s1] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c2 apW e2 ltap corap sz2 h_s2
  have h2 : r2 = (ofCB c2, vecToList apW) := by
    dsimp only [r2, mR]; rw [h1, hMR]
    have h2' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s2; dsimp only at h2'; rw [← h2']
    exact rcbBuildWireArray_ofCB _ (P, j.1) c1 inst.numEdges _ _ _ (fun e c' _ => by
      dsimp only; rw [hWNR, hNR, rawParentWires_eq inst j]
      have hmap : (List.range inst.n).map (fun k => rawAlphaWireIdx P k e.1) = vecToList (fun k : Fin inst.n => PolyWit.alphaWireIdx inst k e) := by
        unfold vecToList; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_range]
        simpa using rawAlphaWireIdx_eq inst ⟨i, by simpa using hi⟩ e
      rw [hmap]
      exact rcbSSelectWire_ofCB c' (PolyWit.wN inst) inst.n (hN := inst.hn) _ (fun k => PolyWit.alphaWireIdx inst k e) (hidx := PolyWit.parentWires_lt inst c' j) (sidx := fun w => PolyWit.decParent inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c' _ (PolyWit.wN inst) _ w) (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.n)) (hvals := fun k => PolyWit.alphaWireIdx_lt inst c' k e) (svals := fun k w => PolyWit.decAlpha inst w k e) (hsvals := fun k w => PolyWit.eval_alphaWireIdx inst c' k e w))
  try dsimp (config := { iota := false }) only
  split; rename_i c3 apEpW e3 ltapEp corapEp sz3 h_s3
  have h3 : r3 = (ofCB c3, apEpW) := by
    dsimp only [r3, wmR, mR, peW]; rw [h2, hWMR, hMR, rawPEdgeWires_eq inst j]
    have h := rcbSSelectWire_ofCB c2 (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ apW
      (hidx := PolyWit.pEdgeWires_lt inst c2 j) (sidx := fun w => PolyWit.decPEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c2 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := ltap) (svals := fun e w => PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) e) (hsvals := corap)
    dsimp only at h; rw [h_s3] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c4 nsqEpW e4 ltnsqEp cornsqEp sz4 h_s4
  have h4 : r4 = (ofCB c4, vecToList nsqEpW) := by
    dsimp only [r4, wR, wmR, mR, peW, btR, btENSqW, baseTablesToRaw]; rw [h3, hWR, hWMR, hMR, rawPEdgeWires_eq inst j]
    have eB3 := hec.trans (e1.trans (e2.trans e3))
    have h := rcbSSelectVec_ofCB c3 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eNSqW
      (hidx := PolyWit.pEdgeWires_lt inst c3 j) (sidx := fun w => PolyWit.decPEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c3 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltENSq e b) eB3.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ)) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB3 (bt.eNSqW e) (bt.ltENSq e) w, bt.corENSq e w])
    dsimp only at h; rw [h_s4] at h; exact h
  have hkp_eq : ∀ w, (if h : PolyWit.decParent inst w j % 2 ^ PolyWit.wN inst < inst.n then CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w ⟨PolyWit.decParent inst w j % 2 ^ PolyWit.wN inst, h⟩ : ℤ) else CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w ⟨0, inst.hn⟩ : ℤ)) = CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w (PolyWit.decParentFin inst w j) : ℤ) := fun w => by rw [Nat.mod_eq_of_lt (PolyWit.decParent_lt inst w j)]; unfold PolyWit.decParentFin; split_ifs <;> rfl
  have hapEp_eq : ∀ w, (if h : PolyWit.decPEdge inst w j % 2 ^ PolyWit.wM inst < inst.numEdges then PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) ⟨PolyWit.decPEdge inst w j % 2 ^ PolyWit.wM inst, h⟩ else PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) ⟨0, inst.numEdges_pos⟩) = PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) (PolyWit.decPEdgeFin inst w j) := fun w => by rw [Nat.mod_eq_of_lt (PolyWit.decPEdge_lt inst w j)]; unfold PolyWit.decPEdgeFin; split_ifs <;> rfl
  have hnsqEp_eq : ∀ w, (if h : PolyWit.decPEdge inst w j % 2 ^ PolyWit.wM inst < inst.numEdges then CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec ⟨PolyWit.decPEdge inst w j % 2 ^ PolyWit.wM inst, h⟩).normSq : ℤ) else CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec ⟨0, inst.numEdges_pos⟩).normSq : ℤ)) = CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec (PolyWit.decPEdgeFin inst w j)).normSq : ℤ) := fun w => by rw [Nat.mod_eq_of_lt (PolyWit.decPEdge_lt inst w j)]; unfold PolyWit.decPEdgeFin; split_ifs <;> rfl
  try dsimp (config := { iota := false }) only
  split; rename_i c5 kpMulW e5 ltkpMul corkpMul sz5 h_s5
  have h5 : r5 = (ofCB c5, vecToList kpMulW) := by
    dsimp only [r5, wR]; rw [h4, h1, hWR]
    have e14 := e2.trans (e3.trans e4)
    have h := rcbSIntMul_ofCB c4 (WOf inst) kpW nsqEpW (fun i => Nat.lt_of_lt_of_le (ltkp i) e14.1) ltnsqEp
      (sa := fun w => (PolyWit.decKappa inst w (PolyWit.decParentFin inst w j) : ℤ))
      (sb := fun w => ((inst.edgeVec (PolyWit.decPEdgeFin inst w j)).normSq : ℤ))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e14 kpW ltkp w, corkp w, hkp_eq w])
      (fun w => by rw [cornsqEp w, hnsqEp_eq w])
    dsimp only at h; rw [h_s5] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c6 k1W e6 ltk1 cork1 sz6 h_s6
  have h6 : r6 = (ofCB c6, vecToList k1W) := by
    dsimp only [r6, wR]; rw [h5, h3, h1, hWR]
    have e35 := e4.trans e5; have e15 := e2.trans (e3.trans (e4.trans e5))
    have h := rcbSIntMux_ofCB c5 (WOf inst) apEpW (hc := Nat.lt_of_lt_of_le ltapEp e35.1)
      (sc := fun w => PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) (PolyWit.decPEdgeFin inst w j))
      (hsc := fun w => by rw [e35.2 w apEpW ltapEp, corapEp w, hapEp_eq w]) kpMulW kpW
      (ha := ltkpMul) (hb := fun i => Nat.lt_of_lt_of_le (ltkp i) e15.1)
      (sa := fun w => (PolyWit.decKappa inst w (PolyWit.decParentFin inst w j) : ℤ) * ((inst.edgeVec (PolyWit.decPEdgeFin inst w j)).normSq : ℤ))
      (sb := fun w => (PolyWit.decKappa inst w (PolyWit.decParentFin inst w j) : ℤ))
      (hsa := corkpMul) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext e15 kpW ltkp w, corkp w, hkp_eq w])
    dsimp only at h; rw [h_s6] at h; exact h
  have e26 := e3.trans (e4.trans (e5.trans e6))
  let α1Spec : Fin inst.numEdges → (Fin (PolyWit.witnessLen inst) → Bool) → Bool := fun e w => xor (PolyWit.decAlpha inst w (PolyWit.decParentFin inst w j) e) (decide (e.1 = PolyWit.decPEdge inst w j))
  try dsimp (config := { iota := false }) only
  split; rename_i c7 a1W e7 lta1 cora1 sz7 h_s7
  have h7 : r7 = (ofCB c7, vecToList a1W) := by
    dsimp only [r7, mR]; rw [h6, h2, hMR]
    have h7' := congrArg (fun r => (ofCB r.cb', vecToList r.wires)) h_s7; dsimp only at h7'; rw [← h7']
    exact rcbBuildWireArray_ofCB _ (P, j.1, vecToList apW) c6 inst.numEdges _ _ _ (fun e c' hc' => by
      dsimp only; rw [hWMR, rawPEdgeWires_eq inst j]
      have hget : (vecToList apW).getD e.1 0 = apW e := by simp [vecToList]
      rw [hget]
      rw [rcbSConstVec_ofCB c' (PolyWit.wM inst) e.1]
      rcases c'.sConstVec (PolyWit.wM inst) e.1 with ⟨c'1, wE, e'1, ltE, corE, sz'1⟩; dsimp only
      rw [rcbSEqVec_ofCB (ha := ltE) (hb := PolyWit.pEdgeWires_lt inst c'1 j) (sa := fun _ => e.1) (sb := fun w => PolyWit.decPEdge inst w j) (hsa := corE) (hsb := fun w => PolyWit.eval_sliceWires c'1 _ (PolyWit.wM inst) _ w)]
      rcases c'1.sEqVec (PolyWit.wM inst) wE _ ltE (PolyWit.pEdgeWires_lt inst c'1 j) (sa := fun _ => e.1) (sb := fun w => PolyWit.decPEdge inst w j) corE (fun w => PolyWit.eval_sliceWires c'1 _ (PolyWit.wM inst) _ w) with ⟨c'2, eqEp, e'2, lteqEp, coreqEp, sz'2⟩; dsimp only
      have eTo := e26.trans (hc'.trans (e'1.trans e'2))
      exact rcbSXor_ofCB c'2 (apW e) eqEp (hs₁ := Nat.lt_of_lt_of_le (ltap e) eTo.1) (hs₂ := lteqEp) (h₁ := fun w => by rw [eTo.2 w (apW e) (ltap e), corap e w]) (h₂ := coreqEp))
  try dsimp (config := { iota := false }) only
  split; rename_i c8 a1EcW e8 lta1Ec cora1Ec sz8 h_s8
  have h8 : r8 = (ofCB c8, a1EcW) := by
    dsimp only [r8, wmR, mR, ceW]; rw [h7, hWMR, hMR, rawCEdgeWires_eq inst j]
    have h := rcbSSelectWire_ofCB c7 (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ a1W
      (hidx := PolyWit.cEdgeWires_lt inst c7 j) (sidx := fun w => PolyWit.decCEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c7 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := lta1) (svals := α1Spec) (hsvals := cora1)
    dsimp only at h; rw [h_s8] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c9 nsqEcW e9 ltnsqEc cornsqEc sz9 h_s9
  have h9 : r9 = (ofCB c9, vecToList nsqEcW) := by
    dsimp only [r9, wR, wmR, mR, ceW, btR, btENSqW, baseTablesToRaw]; rw [h8, hWR, hWMR, hMR, rawCEdgeWires_eq inst j]
    have eB8 := hec.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8)))))))
    have h := rcbSSelectVec_ofCB c8 (WOf inst) (PolyWit.wM inst) inst.numEdges (hN := inst.numEdges_pos) _ bt.eNSqW
      (hidx := PolyWit.cEdgeWires_lt inst c8 j) (sidx := fun w => PolyWit.decCEdge inst w j) (hsidx := fun w => PolyWit.eval_sliceWires c8 _ (PolyWit.wM inst) _ w)
      (hNlt := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)) (hvals := fun e b => Nat.lt_of_lt_of_le (bt.ltENSq e b) eB8.1)
      (svals := fun e _ => CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ)) (hsvals := fun e w => by rw [CircuitBuilder.eval_vec_ext eB8 (bt.eNSqW e) (bt.ltENSq e) w, bt.corENSq e w])
    dsimp only at h; rw [h_s9] at h; exact h
  have ha1Ec_eq : ∀ w, (if h : PolyWit.decCEdge inst w j % 2 ^ PolyWit.wM inst < inst.numEdges then α1Spec ⟨PolyWit.decCEdge inst w j % 2 ^ PolyWit.wM inst, h⟩ w else α1Spec ⟨0, inst.numEdges_pos⟩ w) = α1Spec (PolyWit.decCEdgeFin inst w j) w := fun w => by rw [Nat.mod_eq_of_lt (PolyWit.decCEdge_lt inst w j)]; unfold PolyWit.decCEdgeFin; split_ifs <;> rfl
  have hnsqEc_eq : ∀ w, (if h : PolyWit.decCEdge inst w j % 2 ^ PolyWit.wM inst < inst.numEdges then CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec ⟨PolyWit.decCEdge inst w j % 2 ^ PolyWit.wM inst, h⟩).normSq : ℤ) else CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec ⟨0, inst.numEdges_pos⟩).normSq : ℤ)) = CircuitBuilder.intToTwosNat (WOf inst) ((inst.edgeVec (PolyWit.decCEdgeFin inst w j)).normSq : ℤ) := fun w => by rw [Nat.mod_eq_of_lt (PolyWit.decCEdge_lt inst w j)]; unfold PolyWit.decCEdgeFin; split_ifs <;> rfl
  try dsimp (config := { iota := false }) only
  split; rename_i c10 k1MulW e10 ltk1Mul cork1Mul sz10 h_s10
  have h10 : r10 = (ofCB c10, vecToList k1MulW) := by
    dsimp only [r10, wR]; rw [h9, h6, hWR]
    have e69 := e7.trans (e8.trans e9)
    have h := rcbSIntMul_ofCB c9 (WOf inst) k1W nsqEcW (fun i => Nat.lt_of_lt_of_le (ltk1 i) e69.1) ltnsqEc
      (sb := fun w => ((inst.edgeVec (PolyWit.decCEdgeFin inst w j)).normSq : ℤ))
      (fun w => by rw [CircuitBuilder.eval_vec_ext e69 k1W ltk1 w, cork1 w])
      (fun w => by rw [cornsqEc w, hnsqEc_eq w])
    dsimp only at h; rw [h_s10] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c11 k2W e11 ltk2 cork2 sz11 h_s11
  have h11 : r11 = (ofCB c11, vecToList k2W) := by
    dsimp only [r11, wR]; rw [h10, h8, h6, hWR]
    have e810 := e9.trans e10; have e610 := e7.trans (e8.trans (e9.trans e10))
    have h := rcbSIntMux_ofCB c10 (WOf inst) a1EcW (hc := Nat.lt_of_lt_of_le lta1Ec e810.1)
      (sc := fun w => α1Spec (PolyWit.decCEdgeFin inst w j) w)
      (hsc := fun w => by rw [e810.2 w a1EcW lta1Ec, cora1Ec w, ha1Ec_eq w]) k1MulW k1W
      (ha := ltk1Mul) (hb := fun i => Nat.lt_of_lt_of_le (ltk1 i) e610.1)
      (hsa := cork1Mul) (hsb := fun w => by rw [CircuitBuilder.eval_vec_ext e610 k1W ltk1 w, cork1 w])
    dsimp only at h; rw [h_s11] at h; exact h
  try dsimp (config := { iota := false }) only
  split; rename_i c12 eqK e12 lteqK coreqK sz12 h_s12
  have h12 : r12 = (ofCB c12, eqK) := by
    dsimp only [r12, wR, btR, btFalseW, baseTablesToRaw]; rw [h11, hWR, rawKappaWires_eq inst bt.falseW j]
    have eB11 := hec.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11))))))))))
    have hF11 : bt.falseW < c11.numWires := Nat.lt_of_lt_of_le bt.ltFalse eB11.1
    have hF11cor : ∀ w, c11.eval w bt.falseW hF11 = false := fun w => by rw [eB11.2 w bt.falseW bt.ltFalse, bt.corFalse w]
    have h := rcbSEqVec_ofCB c11 (WOf inst) (PolyWit.kappaWires inst bt.falseW j) k2W
      (ha := PolyWit.kappaWires_lt inst c11 bt.falseW hF11 j) (hb := ltk2)
      (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w j : ℤ))
      (hsa := fun w => PolyWit.eval_kappaWires inst c11 bt.falseW hF11 hF11cor j w) (hsb := cork2)
    dsimp only at h; rw [h_s12] at h; exact h
  have e712 := e8.trans (e9.trans (e10.trans (e11.trans e12)))
  try dsimp (config := { iota := false }) only
  split; rename_i c13 eqA e13 lteqA coreqA sz13 h_s13
  have h13 : r13 = (ofCB c13, eqA) := by
    dsimp only [r13, mR]; rw [h12, h7, hMR]
    have h13' := congrArg (fun r => (ofCB r.cb', r.wire)) h_s13; dsimp only at h13'; rw [← h13']
    exact rcbAll_ofCB _ (P, j.1, vecToList a1W) c12 inst.numEdges _ _ _ (fun e c' hc' => by
      dsimp only; rw [hWMR, rawCEdgeWires_eq inst j, rawAlphaWireIdx_eq inst j e]
      have hget : (vecToList a1W).getD e.1 0 = a1W e := by simp [vecToList]
      rw [hget]
      rw [rcbSConstVec_ofCB c' (PolyWit.wM inst) e.1]
      rcases c'.sConstVec (PolyWit.wM inst) e.1 with ⟨c'1, wE, e'1, ltE, corE, sz'1⟩; dsimp only
      rw [rcbSEqVec_ofCB (ha := ltE) (hb := PolyWit.cEdgeWires_lt inst c'1 j) (sa := fun _ => e.1) (sb := fun w => PolyWit.decCEdge inst w j) (hsa := corE) (hsb := fun w => PolyWit.eval_sliceWires c'1 _ (PolyWit.wM inst) _ w)]
      rcases c'1.sEqVec (PolyWit.wM inst) wE _ ltE (PolyWit.cEdgeWires_lt inst c'1 j) (sa := fun _ => e.1) (sb := fun w => PolyWit.decCEdge inst w j) corE (fun w => PolyWit.eval_sliceWires c'1 _ (PolyWit.wM inst) _ w) with ⟨c'2, eqEc, e'2, lteqEc, coreqEc, sz'2⟩; dsimp only
      have eTo := e712.trans (hc'.trans (e'1.trans e'2))
      rw [rcbSXor_ofCB (hs₁ := Nat.lt_of_lt_of_le (lta1 e) eTo.1) (hs₂ := lteqEc) (h₁ := fun w => by rw [eTo.2 w (a1W e) (lta1 e), cora1 e w]) (h₂ := coreqEc)]
      rcases c'2.sXor (a1W e) eqEc (Nat.lt_of_lt_of_le (lta1 e) eTo.1) lteqEc (fun w => by rw [eTo.2 w (a1W e) (lta1 e), cora1 e w]) coreqEc with ⟨c'3, xW, e'3, ltxW, corxW, sz'3⟩; dsimp only
      exact rcbSIff_ofCB c'3 (PolyWit.alphaWireIdx inst j e) xW (hs₁ := PolyWit.alphaWireIdx_lt inst c'3 j e) (hs₂ := ltxW) (h₁ := fun w => PolyWit.eval_alphaWireIdx inst c'3 j e w) (h₂ := corxW))
  try dsimp (config := { iota := false }) only
  split; rename_i c14 res e14 ltRes corRes sz14 h_s14
  dsimp only [r14]; rw [h13, h12]
  have h := rcbSAnd_ofCB c13 eqK eqA (hs₁ := Nat.lt_of_lt_of_le lteqK e13.1) (hs₂ := lteqA)
    (h₁ := fun w => by rw [e13.2 w eqK lteqK, coreqK w]) (h₂ := coreqA)
  dsimp only at h; rw [h_s14] at h; exact h

lemma rawBuildKappaAlphaCheck_ofCB (inst : NormalizedConnInstance) (bt : PolyWit.BaseTables inst)
    (c : CircuitBuilder (PolyWit.witnessLen inst)) (hec : bt.cb.Extends c) :
    rawBuildKappaAlphaCheck (buildRawParams (normConnToRaw inst)) (baseTablesToRaw bt) (ofCB c) =
      (ofCB (PolyWit.buildKappaAlphaCheck inst bt c hec).cb', (PolyWit.buildKappaAlphaCheck inst bt c hec).wire) := by
  set P := buildRawParams (normConnToRaw inst)
  obtain ⟨_, hN1R, hMR, _, _, _, hWR, _, _, _, _⟩ := buildRawParams_ranges_eq inst
  unfold rawBuildKappaAlphaCheck PolyWit.buildKappaAlphaCheck; dsimp only
  simp only [btFalseW, baseTablesToRaw]
  apply sAndThen_ofCB _ _ (f2 := fun c' => rcbAll (fun t => rawBuildKAStep t.1.1 t.1.2 t.2.1 (t.2.2 + 1)) (P, baseTablesToRaw bt) c' (rpN1Range P))
  · apply sAndThen_ofCB _ _ (f2 := fun c' => rcbAll (fun t => rcbNot t.2.1 (rawAlphaWireIdx t.1 0 t.2.2)) P c' (rpMRange P))
    · rw [hWR, show rawKappaWires P bt.falseW 0 = vecToList (PolyWit.kappaWires inst bt.falseW ⟨0, inst.hn⟩) from rawKappaWires_eq inst bt.falseW ⟨0, inst.hn⟩]
      rw [rcbIntConst_ofCB c (WOf inst) 1]
      rcases c.sIntConst (WOf inst) 1 with ⟨c1, w1, e1, lt1, cor1, sz1⟩; dsimp only
      have hF1 : bt.falseW < c1.numWires := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le bt.ltFalse hec.1) e1.1
      have hF1cor : ∀ w, c1.eval w bt.falseW hF1 = false := fun w => by rw [e1.2 w bt.falseW (Nat.lt_of_lt_of_le bt.ltFalse hec.1), hec.2 w bt.falseW bt.ltFalse, bt.corFalse w]
      exact rcbSEqVec_ofCB c1 (WOf inst) (PolyWit.kappaWires inst bt.falseW ⟨0, inst.hn⟩) w1 (ha := PolyWit.kappaWires_lt inst c1 bt.falseW hF1 _) (hb := lt1) (sa := fun w => CircuitBuilder.intToTwosNat (WOf inst) (PolyWit.decKappa inst w ⟨0, inst.hn⟩ : ℤ)) (sb := fun _ => CircuitBuilder.intToTwosNat (WOf inst) 1) (hsa := fun w => PolyWit.eval_kappaWires inst c1 bt.falseW hF1 hF1cor _ w) (hsb := cor1)
    · intro c1 _; rw [hMR]
      exact rcbAll_ofCB _ P c1 inst.numEdges _ _ _ (fun e c' _ => by
        dsimp only; rw [show rawAlphaWireIdx P 0 e.1 = PolyWit.alphaWireIdx inst ⟨0, inst.hn⟩ e from rawAlphaWireIdx_eq inst ⟨0, inst.hn⟩ e]
        exact rcbSNot_ofCB c' (PolyWit.alphaWireIdx inst ⟨0, inst.hn⟩ e))
  · intro c2 e2; rw [hN1R]
    exact rcbAll_ofCB _ (P, baseTablesToRaw bt) c2 (inst.n - 1) _ _ _ (fun idx c' hc' => by
      dsimp only; exact rawBuildKAStep_ofCB inst bt c' (hec.trans (e2.trans hc')) ⟨idx.1 + 1, by omega⟩)

end ConnLean
