import ConnLean.Millennium.Defs
import ConnLean.Millennium.Expand
import ConnLean.Millennium.PrefixFree
import ConnLean.TranslationNPTM

/-!
# From the definitions of this repository to those of LeanMillenniumPrizeProblems

This file checks that the complexity classes used in this repository imply the corresponding
notions of the P vs NP statement in LeanMillenniumPrizeProblems (copied in
`ConnLean.Millennium.Defs`):

* `inNP_of_inNPTM`: `InNPTM ea A` implies `Millennium.InNondeterministicPolynomialTime E A`,
  where `E` is the `FinEncoding` with alphabet `Bool` and encoding function `ea`.
  The hypothesis `2 ≤ (ea x).length` is needed because the Millennium definition bounds
  certificates by `|x| ^ k` rather than by a polynomial in `|x|`.
* `polynomialTimeReducible_of_tm`: a `PolyTimeTMReduction ea eb A B` gives
  `Millennium.PolynomialTimeReducible E F A B`.

Both are applied to the CONN results at the end of the file.

The checking machine of the Millennium definition reads `x # w` over the alphabet
`Bool ⊕ Option Bool`; expanding each symbol to at most two bits (`expandSym`) turns this string
into `encPair (ea x) w`, which is what the verifier of `InNPTM` reads, and
`polyTM_precomp_expand` turns the verifier into a machine on the Millennium input.
-/

namespace ConnLean.MillenniumBridge

open ConnLean ConnLean.Millennium

/-- The `FinEncoding` over `Bool` with a given injective encoding function. -/
noncomputable def finEncodingOfInjective {α : Type} (e : α → List Bool)
    (he : Function.Injective e) : _root_.Millennium.FinEncoding α where
  Γ := Bool
  encode := e
  decode l := by
    classical
    exact if h : ∃ a, e a = l then some h.choose else none
  decode_encode x := by
    classical
    have h : ∃ a, e a = e x := ⟨x, rfl⟩
    simp only [dif_pos h]
    exact congrArg some (he h.choose_spec)
  ΓFin := inferInstance

@[simp] lemma finEncodingOfInjective_encode {α : Type} (e : α → List Bool)
    (he : Function.Injective e) (x : α) : (finEncodingOfInjective e he).encode x = e x := rfl

/-- A polynomial over `ℕ` is bounded by a power `n ^ k` for all `n ≥ 2`. -/
lemma poly_le_pow (p : Polynomial ℕ) : ∃ k : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval n ≤ n ^ k := by
  refine ⟨p.eval 1 + p.natDegree, fun n hn => ?_⟩
  have h1 : p.eval 1 = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := by
    rw [Polynomial.eval_eq_sum_range]; simp
  calc p.eval n
      = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i :=
        Polynomial.eval_eq_sum_range n
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hi)
    _ = p.eval 1 * n ^ p.natDegree := by rw [h1, Finset.sum_mul]
    _ ≤ n ^ p.eval 1 * n ^ p.natDegree := by
        refine Nat.mul_le_mul_right _ ?_
        calc p.eval 1 ≤ 2 ^ p.eval 1 := (Nat.lt_two_pow_self).le
          _ ≤ n ^ p.eval 1 := Nat.pow_le_pow_left hn _
    _ = n ^ (p.eval 1 + p.natDegree) := (pow_add _ _ _).symm

/-- First bit of the expansion of a symbol of `x # w`: `true` for a symbol of `x`, `false` for
the separator, the bit itself for a symbol of `w`. -/
def pairBit1 : Bool ⊕ Option Bool → Bool
  | .inl _ => true
  | .inr none => false
  | .inr (some b) => b

/-- Second bit of the expansion: present only for a symbol of `x`. -/
def pairBit2 : Bool ⊕ Option Bool → Option Bool
  | .inl b => some b
  | .inr _ => none

/-- Expanding the Millennium pair string `x # w` gives `encPair x w`. -/
lemma flatMap_pairString (x w : List Bool) :
    (x.map Sum.inl ++ Sum.inr none :: w.map (fun b => Sum.inr (some b)) :
        List (Bool ⊕ Option Bool)).flatMap (expandSym pairBit1 pairBit2) = encPair x w := by
  have hx : (x.map (Sum.inl : Bool → Bool ⊕ Option Bool)).flatMap (expandSym pairBit1 pairBit2)
      = x.flatMap (fun b => [true, b]) := by
    induction x with
    | nil => rfl
    | cons b t ih => simp [ih, expandSym, pairBit1, pairBit2]
  have hw : (w.map (fun b => (Sum.inr (some b) : Bool ⊕ Option Bool))).flatMap
      (expandSym pairBit1 pairBit2) = w := by
    induction w with
    | nil => rfl
    | cons b t ih => simp [ih, expandSym, pairBit1, pairBit2]
  rw [List.flatMap_append, List.flatMap_cons, hx, hw]
  simp [encPair, expandSym, pairBit1, pairBit2]

/-- **NP of this repository ⟹ NP of LeanMillenniumPrizeProblems.** -/
theorem inNP_of_inNPTM {α : Type} {ea : α → List Bool} (he : Function.Injective ea)
    (hlen : ∀ x, 2 ≤ (ea x).length) {A : α → Prop} (h : InNPTM ea A) :
    _root_.Millennium.InNondeterministicPolynomialTime (finEncodingOfInjective ea he) A := by
  obtain ⟨V⟩ := h
  obtain ⟨k, hk⟩ := poly_le_pow V.bound
  refine ⟨Bool, inferInstance, fun a y => V.verify (a, y) = true, k, ?_, ?_⟩
  · -- the checking relation is decided in polynomial time
    have hf : PolyTM
        (fun p : α × List Bool =>
          ((ea p.1).map Sum.inl ++ Sum.inr none :: p.2.map (fun b => Sum.inr (some b)) :
            List (Bool ⊕ Option Bool)).flatMap (expandSym pairBit1 pairBit2))
        Computability.encodeBool V.verify :=
      PolyTM.of_enc_eq (fun p => (flatMap_pairString (ea p.1) p.2).symm) (fun _ => rfl)
        V.polyTime
    obtain ⟨M⟩ := polyTM_precomp_expand
      (fun p : α × List Bool =>
        ((ea p.1).map Sum.inl ++ Sum.inr none :: p.2.map (fun b => Sum.inr (some b)) :
          List (Bool ⊕ Option Bool))) pairBit1 pairBit2 hf
    exact ⟨V.verify, M, fun _ => Iff.rfl⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨w, hw, hv⟩ := V.complete a ha
      exact ⟨w, hw.trans (hk _ (hlen a)), hv⟩
    · rintro ⟨w, -, hv⟩
      exact V.sound a w hv

/-- **Reductions of this repository ⟹ reductions of LeanMillenniumPrizeProblems.** -/
theorem polynomialTimeReducible_of_tm {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : Function.Injective ea) (hb : Function.Injective eb) {A : α → Prop} {B : β → Prop}
    (R : PolyTimeTMReduction ea eb A B) :
    _root_.Millennium.PolynomialTimeReducible
      (finEncodingOfInjective ea ha) (finEncodingOfInjective eb hb) A B :=
  ⟨R.map, R.polyTime, R.correct⟩

/-! ## The CONN results in the Millennium definitions -/

/-- `encodeConn` as a Millennium `FinEncoding`. -/
noncomputable abbrev connEnc := finEncodingOfInjective encodeConn prefixFree_encodeConn.injective
noncomputable abbrev plletrEnc :=
  finEncodingOfInjective encodePLLETRStd prefixFree_encodePLLETRStd.injective
noncomputable abbrev planarSqrtSumEnc :=
  finEncodingOfInjective encodePlanarSqrtSum prefixFree_encodePlanarSqrtSum.injective
noncomputable abbrev cnfEnc := finEncodingOfInjective encodeCNF prefixFree_encodeCNF.injective

lemma encNat_length_pos (n : ℕ) : 1 ≤ (encNat n).length := by
  simp [encNat]

lemma encList_length_pos {γ : Type} (e : γ → List Bool) (l : List γ) :
    1 ≤ (encList e l).length := by
  cases l <;> simp [encList]

lemma two_le_encodeConn_length (inst : ConnInstance) : 2 ≤ (encodeConn inst).length := by
  have h1 := encNat_length_pos inst.n
  have h2 := encList_length_pos encRatSimplePolygon (List.ofFn inst.pieces)
  simp only [encodeConn, encFinFun, List.length_append]
  omega

/-- CONN restricted to translations is in NP (Millennium definition). -/
theorem translations_in_np_millennium :
    _root_.Millennium.InNondeterministicPolynomialTime connEnc CONN.TranslationAccepted :=
  inNP_of_inNPTM _ two_le_encodeConn_length translations_in_np_tm

theorem conn_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONN.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ conn_le_plletr_tm

theorem plletr_le_conn_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONN.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_conn_tm

theorem planarSqrtSum_le_conn_millennium :
    _root_.Millennium.PolynomialTimeReducible planarSqrtSumEnc connEnc
      PlanarSqrtSum.Accepted CONN.Accepted :=
  polynomialTimeReducible_of_tm _ _ planarSqrtSum_le_conn_tm

theorem sat_le_conn_millennium :
    _root_.Millennium.PolynomialTimeReducible cnfEnc connEnc CNF.Satisfiable CONN.Accepted :=
  polynomialTimeReducible_of_tm _ _ sat_le_conn_tm

end ConnLean.MillenniumBridge

#print axioms ConnLean.MillenniumBridge.translations_in_np_millennium
#print axioms ConnLean.MillenniumBridge.conn_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_conn_millennium
#print axioms ConnLean.MillenniumBridge.planarSqrtSum_le_conn_millennium
#print axioms ConnLean.MillenniumBridge.sat_le_conn_millennium
