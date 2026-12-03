import ConnLean.Millennium.Bridge
import ConnLean.Millennium.Reverse
import ConnLean.Section6Spec
import ConnLean.Section6Translations
import ConnLean.Section6FewSquareClasses

/-!
# Bridging Additional Section 6 & Appendix E Theorems to `LeanMillenniumPrizeProblems`

Extends `ConnLean.Millennium.Bridge` with `PrefixFree` proofs for `encodeThreePartitionUnary` and
`encodeSLP`, and derives the `LeanMillenniumPrizeProblems` statements for:
1. `threePartition_le_conn_translations_millennium`: polynomial-time Turing-machine reduction from
   unary `3-Partition` to translations-only `CONN` (Theorem 20 / `cor:translations`).
2. `planarSqrtSum_le_posSLP_millennium`: polynomial-time Turing-machine reduction from
   `PlanarSqrtSum` to `PosSLP` (Corollary 19 / `cor:ch`).
3. `few_square_classes_in_np_millennium`, `few_square_classes_rank_in_np_millennium`, and
   `rational_edges_in_np_millennium`: membership in `NP` for bounded square-class rank and
   rational edge lengths (Appendix E Corollary 52 / `cor:few-square-classes`).
-/

namespace ConnLean.Millennium

open ConnLean

lemma prefixFree_encodeThreePartitionUnary : PrefixFree encodeThreePartitionUnary := by
  intro X Y r r' h
  obtain ⟨kX, hkX, BX, hBX, aX, haX, hsX⟩ := X
  obtain ⟨kY, hkY, BY, hBY, aY, haY, hsY⟩ := Y
  simp only [encodeThreePartitionUnary, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encUnary.split h
  obtain ⟨rfl, h2⟩ := prefixFree_encUnary.split h1
  have ha : aX = aY := prefixFree_encFinFun prefixFree_encUnary _ _ _ _ h2
  subst ha
  rfl

/-- Non-dependent code of an `SLPGate k` with identical `encSLPGate` bitstring. -/
private inductive SLPGateCode where
  | zero
  | one
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

private def slpGateToCode {k : ℕ} : SLPGate k → SLPGateCode
  | .zero => .zero
  | .one => .one
  | .add i j => .add i.1 j.1
  | .sub i j => .sub i.1 j.1
  | .mul i j => .mul i.1 j.1

private lemma slpGateToCode_injective {k : ℕ} : Function.Injective (slpGateToCode (k := k)) := by
  intro g₁ g₂ h
  cases g₁ <;> cases g₂ <;> simp [slpGateToCode, Fin.ext_iff] at h ⊢ <;> exact h

private def encSLPGateCode : SLPGateCode → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .add i j => true :: false :: false :: (encNat i ++ encNat j)
  | .sub i j => true :: false :: true :: (encNat i ++ encNat j)
  | .mul i j => true :: true :: (encNat i ++ encNat j)

private lemma encSLPGate_eq_code {k : ℕ} (g : SLPGate k) :
    encSLPGate g = encSLPGateCode (slpGateToCode g) := by
  cases g <;> rfl

private lemma prefixFree_encSLPGateCode : PrefixFree encSLPGateCode := by
  intro g₁ g₂ r r' h
  cases g₁ <;> cases g₂ <;>
    simp only [encSLPGateCode, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq] at h
  all_goals try simp at h
  · rfl
  · rfl
  · obtain ⟨hi, h⟩ := prefixFree_encNat.split h
    obtain ⟨hj, -⟩ := prefixFree_encNat.split h
    rw [hi, hj]
  · obtain ⟨hi, h⟩ := prefixFree_encNat.split h
    obtain ⟨hj, -⟩ := prefixFree_encNat.split h
    rw [hi, hj]
  · obtain ⟨hi, h⟩ := prefixFree_encNat.split h
    obtain ⟨hj, -⟩ := prefixFree_encNat.split h
    rw [hi, hj]

private lemma encList_slpGates_eq (n : ℕ) (g : (k : Fin n) → SLPGate k.1) :
    encList (fun k : Fin n => encSLPGate (g k)) (List.finRange n) =
    encList encSLPGateCode (List.ofFn fun k : Fin n => slpGateToCode (g k)) := by
  rw [List.ofFn_eq_map]
  generalize List.finRange n = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, encList]
    rw [encSLPGate_eq_code, ih]

lemma prefixFree_encodeSLP : PrefixFree encodeSLP := by
  intro C₁ C₂ r r' h
  obtain ⟨n₁, hp₁, g₁, o₁⟩ := C₁
  obtain ⟨n₂, hp₂, g₂, o₂⟩ := C₂
  simp only [encodeSLP, encList_slpGates_eq, List.append_assoc] at h
  obtain ⟨hlist, hrest⟩ := (prefixFree_encList prefixFree_encSLPGateCode).split h
  have hn : n₁ = n₂ := by
    have := congrArg List.length hlist
    simpa using this
  subst hn
  have hg : g₁ = g₂ := by
    funext k
    have hk := congrFun (List.ofFn_injective hlist) k
    exact slpGateToCode_injective hk
  subst hg
  obtain ⟨ho, -⟩ := prefixFree_encNat.split hrest
  obtain rfl := Fin.ext ho
  rfl

end ConnLean.Millennium

namespace ConnLean.MillenniumBridge

open ConnLean ConnLean.Millennium

noncomputable abbrev threePartitionUnaryEnc :=
  finEncodingOfInjective encodeThreePartitionUnary prefixFree_encodeThreePartitionUnary.injective

noncomputable abbrev slpEnc :=
  finEncodingOfInjective encodeSLP prefixFree_encodeSLP.injective

/-- **Theorem 20 (Strong `NP`-hardness, Millennium definition)**:
unary `3-Partition` reduces in polynomial time to translations-only `CONN`. -/
theorem threePartition_le_conn_translations_millennium :
    _root_.Millennium.PolynomialTimeReducible threePartitionUnaryEnc connEnc
      ThreePartition.Accepted CONN.TranslationAccepted :=
  polynomialTimeReducible_of_tm _ _ threePartition_le_conn_translations_tm

/-- **Corollary 19 (`PlanarSqrtSum ⪯ₘ PosSLP`, Millennium definition)**. -/
theorem planarSqrtSum_le_posSLP_millennium :
    _root_.Millennium.PolynomialTimeReducible planarSqrtSumEnc slpEnc
      PlanarSqrtSum.Accepted PosSLP.Accepted :=
  polynomialTimeReducible_of_tm _ _ planarSqrtSum_le_posSLP_tm

/-- **Appendix E Corollary 52 (`Few square classes`, Millennium `NP` definition)**. -/
theorem few_square_classes_in_np_millennium (c : ℕ) :
    _root_.Millennium.InNondeterministicPolynomialTime connEnc
      (fun inst => HasFewSquareClasses c inst ∧ CONN.Accepted inst) :=
  inNP_of_inNPTM _ two_le_encodeConn_length (corollary_52_few_square_classes_in_np_tm c)

/-- **Appendix E Corollary 52 (`rank ≤ c log₂ N` form, Millennium `NP` definition)**. -/
theorem few_square_classes_rank_in_np_millennium (c : ℕ) :
    _root_.Millennium.InNondeterministicPolynomialTime connEnc
      (fun inst =>
        (edgeSquareClassRank inst : ℝ) ≤ (c : ℝ) * Real.logb 2 ((encodeConn inst).length : ℝ) ∧
          CONN.Accepted inst) :=
  inNP_of_inNPTM _ two_le_encodeConn_length (corollary_52_few_square_classes_rank_in_np_tm c)

/-- **Appendix E Corollary 52 (`Rational edge lengths`, Millennium `NP` definition)**. -/
theorem rational_edges_in_np_millennium :
    _root_.Millennium.InNondeterministicPolynomialTime connEnc
      (fun inst => HasRationalEdgeLengths inst ∧ CONN.Accepted inst) :=
  inNP_of_inNPTM _ two_le_encodeConn_length corollary_52_rational_edges_in_np_tm

end ConnLean.MillenniumBridge
