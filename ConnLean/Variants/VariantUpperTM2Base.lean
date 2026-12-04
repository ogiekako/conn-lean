import ConnLean.Variants.VariantUpperFormula
import ConnLean.TM2RowToPLLETR
import ConnLean.TM2LowerAlg

/-!
# Polynomial-Time `TM2` Computability of `variantNormToPLLETR` & `variantToPLLETR`

Proves:
- `variantNormToPLLETR_polyTM_std` : `PolyTM encodeNormalizedConn encodePLLETRStd (variantNormToPLLETR allowRefl reqSimple)`
- `variantToPLLETR_polyTM_std` : `PolyTM encodeConn encodePLLETRStd (variantToPLLETR allowRefl reqSimple)`
-/

namespace ConnLean

/-! ## Section 1: Bit-Level Formula & Polynomial Combinators -/

section BitCombinators

lemma rawBigAndBits_eq_vfBigAnd {n : ℕ} (fs : List (QFFormula n)) :
    encQFFormula (vfBigAnd fs) = rawBigAndBits (fs.map encQFFormula) := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    rw [vfBigAnd, List.map_cons, rawBigAndBits_cons, encQFFormula, ih]

def rawConstBits (b : Bool) : List Bool := [false, true, b]

def rawNotBits (f : List Bool) : List Bool := true :: false :: false :: f

def rawAndBits (f g : List Bool) : List Bool := true :: false :: true :: (f ++ g)

def rawOrBits (f g : List Bool) : List Bool := true :: true :: (f ++ g)

def vfRawBigOrBits (fs : List (List Bool)) : List Bool :=
  fs.reverse.foldl (fun acc f => true :: true :: (f ++ acc)) [false, true, false]

lemma vfRawBigOrBits_nil : vfRawBigOrBits [] = [false, true, false] := rfl

lemma vfRawBigOrBits_cons (f : List Bool) (fs : List (List Bool)) :
    vfRawBigOrBits (f :: fs) = true :: true :: (f ++ vfRawBigOrBits fs) := by
  simp [vfRawBigOrBits]

lemma vfRawBigOrBits_eq_vfBigOr {n : ℕ} (fs : List (QFFormula n)) :
    encQFFormula (vfBigOr fs) = vfRawBigOrBits (fs.map encQFFormula) := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    rw [vfBigOr, List.map_cons, vfRawBigOrBits_cons, encQFFormula, ih]

lemma rawConstBits_polyTM : PolyTM encBool encBits rawConstBits := by
  have h0 : PolyTM encBool _root_.id (fun b => [b]) := PolyTM.reindex (fun _ => rfl)
  have h1 := PolyTM.cons_bits false (PolyTM.cons_bits true h0)
  have h2 := PolyTM.comp h1 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h2

lemma rawNotBits_polyTM : PolyTM encBits encBits rawNotBits := by
  have h1 := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits false bits_of_encBits))
  have h2 := PolyTM.comp h1 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h2

lemma rawAndBits_polyTM : PolyTM (encProd encBits encBits) encBits (fun p => rawAndBits p.1 p.2) := by
  have h1 := PolyTM.comp (PolyTM.fst (eb := encBits) (ec := encBits)) bits_of_encBits
  have h2 := PolyTM.comp (PolyTM.snd (eb := encBits) (ec := encBits)) bits_of_encBits
  have h3 := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true (PolyTM.append_bits h1 h2)))
  have h4 := PolyTM.comp h3 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h4

lemma rawOrBits_polyTM : PolyTM (encProd encBits encBits) encBits (fun p => rawOrBits p.1 p.2) := by
  have h1 := PolyTM.comp (PolyTM.fst (eb := encBits) (ec := encBits)) bits_of_encBits
  have h2 := PolyTM.comp (PolyTM.snd (eb := encBits) (ec := encBits)) bits_of_encBits
  have h3 := PolyTM.cons_bits true (PolyTM.cons_bits true (PolyTM.append_bits h1 h2))
  have h4 := PolyTM.comp h3 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h4

lemma rawBigAndBitsE_polyTM : PolyTM (encList encBits) encBits rawBigAndBits := by
  have h := PolyTM.comp rawBigAndBits_polyTM encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h

lemma vfRawBigOrBits_polyTM : PolyTM (encList encBits) encBits vfRawBigOrBits := by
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
            acc.length + 2 * (encList encBits xs).length := by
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
      have hl : (encList encBits l).length ≤ (encProd eU (encProd _root_.id (encList encBits)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length _root_.id (encList encBits) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      dsimp only [step, _root_.id]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hprep : PolyTM (encList encBits) (encProd eU (encProd _root_.id (encList encBits)))
      (fun fs => ((), ([false, true, false], fs.reverse))) :=
    PolyTM.pair (PolyTM.const _ eU ())
      (PolyTM.pair (PolyTM.const _ _root_.id [false, true, false]) (PolyTM.listReverse splitEncBits))
  have hres := PolyTM.comp (PolyTM.comp hprep hfold) encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawVarEqBool (varRange : List ℕ) (v : ℕ) (b : Bool) : List Bool :=
  rawAtomEqZeroBits [rawSmLinearR varRange 1 v, rawSmConstR varRange (if b then -1 else 1)]

lemma rawVarEqBool_polyTM :
    PolyTM (encProd (encList encNat) (encProd encNat encBool)) encBits
      (fun p => rawVarEqBool p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encNat) (encProd encNat encBool)
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hv : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM E encBool (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hm1 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair (PolyTM.const E encInt 1) hv)) rawSmLinearR_polyTM
  have hm2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.ite hb (PolyTM.const E encInt (-1)) (PolyTM.const E encInt 1)))
    rawSmConstR_polyTM
  have hlist := PolyTM.comp₂ hm1
    (PolyTM.comp₂ hm2 (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
    (PolyTM.listCons encRawMonomial)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hlist rawAtomEqZeroBits_polyTM)

def rawImp1Bits (varRange : List ℕ) (v : ℕ) (b : Bool) (φ : List Bool) : List Bool :=
  rawOrBits (rawNotBits (rawVarEqBool varRange v b)) φ

def rawImp2Bits (varRange : List ℕ) (v₁ : ℕ) (b₁ : Bool) (v₂ : ℕ) (b₂ : Bool) (φ : List Bool) : List Bool :=
  rawImp1Bits varRange v₁ b₁ (rawImp1Bits varRange v₂ b₂ φ)

def rawImp3Bits (varRange : List ℕ) (v₁ : ℕ) (b₁ : Bool) (v₂ : ℕ) (b₂ : Bool)
    (v₃ : ℕ) (b₃ : Bool) (φ : List Bool) : List Bool :=
  rawImp1Bits varRange v₁ b₁ (rawImp1Bits varRange v₂ b₂ (rawImp1Bits varRange v₃ b₃ φ))

def rawImp4Bits (varRange : List ℕ) (v₁ : ℕ) (b₁ : Bool) (v₂ : ℕ) (b₂ : Bool)
    (v₃ : ℕ) (b₃ : Bool) (v₄ : ℕ) (b₄ : Bool) (φ : List Bool) : List Bool :=
  rawImp1Bits varRange v₁ b₁ (rawImp1Bits varRange v₂ b₂ (rawImp1Bits varRange v₃ b₃ (rawImp1Bits varRange v₄ b₄ φ)))

lemma rawImp1Bits_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encProd encNat encBool) encBits)) encBits
      (fun p => rawImp1Bits p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let E := encProd (encList encNat) (encProd (encProd encNat encBool) encBits)
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hp : PolyTM E (encProd encNat encBool) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hphi : PolyTM E encBits (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have heq := PolyTM.comp (PolyTM.pair hvr hp) rawVarEqBool_polyTM
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.comp heq rawNotBits_polyTM) hphi) rawOrBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawImp2Bits_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits))) encBits
      (fun p => rawImp2Bits p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2) := by
  let E := encProd (encList encNat) (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits))
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hp1 : PolyTM E (encProd encNat encBool) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hp2 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hphi : PolyTM E encBits (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hi2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp2 hphi)) rawImp1Bits_polyTM
  have hres := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp1 hi2)) rawImp1Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawImp3Bits_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encProd encNat encBool)
      (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits)))) encBits
      (fun p => rawImp3Bits p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1.1 p.2.2.2.1.2 p.2.2.2.2) := by
  let E := encProd (encList encNat) (encProd (encProd encNat encBool)
    (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits)))
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hp1 : PolyTM E (encProd encNat encBool) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hp2 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hp3 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hphi : PolyTM E encBits (fun p => p.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hi3 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp3 hphi)) rawImp1Bits_polyTM
  have hi2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp2 hi3)) rawImp1Bits_polyTM
  have hres := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp1 hi2)) rawImp1Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawImp4Bits_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encProd encNat encBool)
      (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits))))) encBits
      (fun p => rawImp4Bits p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2
        p.2.2.2.1.1 p.2.2.2.1.2 p.2.2.2.2.1.1 p.2.2.2.2.1.2 p.2.2.2.2.2) := by
  let E := encProd (encList encNat) (encProd (encProd encNat encBool)
    (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) (encProd (encProd encNat encBool) encBits))))
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hp1 : PolyTM E (encProd encNat encBool) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hp2 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hp3 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hp4 : PolyTM E (encProd encNat encBool) (fun p => p.2.2.2.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hphi : PolyTM E encBits (fun p => p.2.2.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hi4 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp4 hphi)) rawImp1Bits_polyTM
  have hi3 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp3 hi4)) rawImp1Bits_polyTM
  have hi2 := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp2 hi3)) rawImp1Bits_polyTM
  have hres := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp1 hi2)) rawImp1Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawOneHotBits (varRange : List ℕ) (vars : List ℕ) : List Bool :=
  rawAtomEqZeroBits ((vars.map (rawSmLinearR varRange 1)) ++ [rawSmConstR varRange ((vars.length : ℤ) - 2)])

lemma rawOneHotBits_polyTM :
    PolyTM (encProd (encList encNat) (encList encNat)) encBits (fun p => rawOneHotBits p.1 p.2) := by
  let E := encProd (encList encNat) (encList encNat)
  have hvr : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hvs : PolyTM E (encList encNat) Prod.snd := PolyTM.snd
  have hm : PolyTM (encProd (encList encNat) encNat) encRawMonomial (fun q => rawSmLinearR q.1 1 q.2) := by
    have h := PolyTM.comp (PolyTM.pair (PolyTM.fst (eb := encList encNat) (ec := encNat))
      (PolyTM.pair (PolyTM.const _ encInt 1) (PolyTM.snd (eb := encList encNat) (ec := encNat)))) rawSmLinearR_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hlin := PolyTM.listMap splitEncNat (f := fun vr (v : ℕ) => rawSmLinearR vr 1 v) hm
  have hlen : PolyTM E encInt (fun p => ((p.2.length : ℕ) : ℤ) - 2) :=
    PolyTM.comp₂ (PolyTM.comp (PolyTM.comp hvs (PolyTM.listLen splitEncNat)) PolyTM.intOfNat)
      (PolyTM.const E encInt 2) PolyTM.intSub
  have hconst := PolyTM.comp (PolyTM.pair hvr hlen) rawSmConstR_polyTM
  have htail := PolyTM.comp₂ hconst (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial)
  have hfull := PolyTM.comp₂ hlin htail (PolyTM.listAppend encRawMonomial)
  have hres := PolyTM.comp hfull rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawPolyScale (c : ℤ) (p : List RawMonomial) : List RawMonomial :=
  p.map fun m => (c * m.1, m.2)

def rawPolySub (p q : List RawMonomial) : List RawMonomial :=
  p ++ rawPolyScale (-1) q

def rawMulMonR (varRange : List ℕ) (m₁ m₂ : RawMonomial) : RawMonomial :=
  (m₁.1 * m₂.1, varRange.map fun v => m₁.2.getD v 0 + m₂.2.getD v 0)

def rawPolyMulR (varRange : List ℕ) (p q : List RawMonomial) : List RawMonomial :=
  p.flatMap fun m₁ => q.map (rawMulMonR varRange m₁)

def rawPolySum (ps : List (List RawMonomial)) : List RawMonomial :=
  ps.flatMap id

lemma rawPolyScale_polyTM :
    PolyTM (encProd encInt (encList encRawMonomial)) (encList encRawMonomial)
      (fun p => rawPolyScale p.1 p.2) := by
  let E := encProd encInt encRawMonomial
  have hfst : PolyTM E encInt Prod.fst := PolyTM.fst
  have hsnd : PolyTM E encRawMonomial Prod.snd := PolyTM.snd
  have hc : PolyTM E encInt (fun q => q.1 * q.2.1) :=
    PolyTM.comp₂ hfst (PolyTM.comp hsnd (splitEncInt.fst_concat (eb := encList encUnary)))
      PolyTM.intMul
  have he : PolyTM E (encList encUnary) (fun q => q.2.2) :=
    PolyTM.comp hsnd (splitEncInt.snd_concat (eb := encList encUnary))
  have hitem : PolyTM E encRawMonomial (fun q => (q.1 * q.2.1, q.2.2)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hc he)
  exact PolyTM.listMap splitEncRawMonomial (f := fun (c : ℤ) (m : RawMonomial) => (c * m.1, m.2)) hitem

lemma rawPolySub_polyTM :
    PolyTM (encProd (encList encRawMonomial) (encList encRawMonomial)) (encList encRawMonomial)
      (fun p => rawPolySub p.1 p.2) :=
  PolyTM.comp₂ (PolyTM.fst (eb := encList encRawMonomial) (ec := encList encRawMonomial))
    (PolyTM.comp (PolyTM.pair (PolyTM.const _ encInt (-1))
      (PolyTM.snd (eb := encList encRawMonomial) (ec := encList encRawMonomial))) rawPolyScale_polyTM)
    (PolyTM.listAppend encRawMonomial)

lemma unary_getD_le_encList (l : List ℕ) (v : ℕ) :
    l.getD v 0 ≤ (encList encUnary l).length := by
  induction l generalizing v with
  | nil => simp
  | cons a t ih =>
    cases v with
    | zero =>
      simp [encList, encUnary]
      omega
    | succ k =>
      have h1 := ih k
      simp only [List.getD] at h1 ⊢
      simp only [List.getElem?_cons_succ, encList, List.length_cons, List.length_append]
      omega

lemma rawMulMonR_polyTM :
    PolyTM (encProd (encList encNat) (encProd encRawMonomial encRawMonomial)) encRawMonomial
      (fun p => rawMulMonR p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encNat) (encProd encRawMonomial encRawMonomial)
  let Em := encProd (encProd encRawMonomial encRawMonomial) encNat
  have hE1 : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hE2 : PolyTM E (encProd encRawMonomial encRawMonomial) Prod.snd := PolyTM.snd
  have hc1 : PolyTM E encInt (fun p => p.2.1.1) :=
    PolyTM.comp (PolyTM.fst_of hE2) (splitEncInt.fst_concat (eb := encList encUnary))
  have hc2 : PolyTM E encInt (fun p => p.2.2.1) :=
    PolyTM.comp (PolyTM.snd_of hE2) (splitEncInt.fst_concat (eb := encList encUnary))
  have hc := PolyTM.comp₂ hc1 hc2 PolyTM.intMul
  have hEm1 : PolyTM Em (encProd encRawMonomial encRawMonomial) Prod.fst := PolyTM.fst
  have hEm2 : PolyTM Em encNat Prod.snd := PolyTM.snd
  have he1 : PolyTM Em (encList encUnary) (fun q => q.1.1.2) :=
    PolyTM.comp (PolyTM.fst_of hEm1) (splitEncInt.snd_concat (eb := encList encUnary))
  have he2 : PolyTM Em (encList encUnary) (fun q => q.1.2.2) :=
    PolyTM.comp (PolyTM.snd_of hEm1) (splitEncInt.snd_concat (eb := encList encUnary))
  have hv1 : PolyTM Em encNat (fun q => q.1.1.2.getD q.2 0) :=
    PolyTM.comp (PolyTM.comp₂ he1 hEm2 (PolyTM.listGetD splitEncUnary 0)) PolyTM.unaryToNat
  have hv2 : PolyTM Em encNat (fun q => q.1.2.2.getD q.2 0) :=
    PolyTM.comp (PolyTM.comp₂ he2 hEm2 (PolyTM.listGetD splitEncUnary 0)) PolyTM.unaryToNat
  have hsum := PolyTM.comp₂ hv1 hv2 PolyTM.natAdd
  have hsumU : PolyTM Em encUnary (fun q => q.1.1.2.getD q.2 0 + q.1.2.2.getD q.2 0) :=
    PolyTM.natToUnary hsum Polynomial.X (fun q => by
      simp only [Polynomial.eval_X]
      have h1 := unary_getD_le_encList q.1.1.2 q.2
      have h2 := unary_getD_le_encList q.1.2.2 q.2
      have ha : (encList encUnary q.1.1.2).length ≤ (encRawMonomial q.1.1).length := by
        unfold encRawMonomial; rw [List.length_append]; omega
      have hb : (encList encUnary q.1.2.2).length ≤ (encRawMonomial q.1.2).length := by
        unfold encRawMonomial; rw [List.length_append]; omega
      have hprod : (encRawMonomial q.1.1).length + (encRawMonomial q.1.2).length ≤ (Em q).length := by
        dsimp only [Em]
        rw [encProd_length, encProd_length]
        omega
      omega)
  have hexps := PolyTM.comp (PolyTM.pair hE2 hE1)
    (PolyTM.listMap (f := fun (m : RawMonomial × RawMonomial) v => m.1.2.getD v 0 + m.2.2.getD v 0) splitEncNat hsumU)
  have hres := PolyTM.concat hc hexps
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawPolyMulR_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encList encRawMonomial) (encList encRawMonomial)))
      (encList encRawMonomial) (fun p => rawPolyMulR p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encNat) (encProd (encList encRawMonomial) (encList encRawMonomial))
  let C1 := List ℕ × List RawMonomial
  let eC1 : C1 → List Bool := encProd (encList encNat) (encList encRawMonomial)
  have hE1 : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hE2 : PolyTM E (encProd (encList encRawMonomial) (encList encRawMonomial)) Prod.snd := PolyTM.snd
  have hinner : PolyTM (encProd eC1 encRawMonomial) (encList encRawMonomial)
      (fun t => t.1.2.map (rawMulMonR t.1.1 t.2)) := by
    let ET := encProd eC1 encRawMonomial
    have ht1 : PolyTM ET eC1 Prod.fst := PolyTM.fst
    have ht2 : PolyTM ET encRawMonomial Prod.snd := PolyTM.snd
    let ES := encProd (encList encNat) encRawMonomial
    have hstep : PolyTM (encProd ES encRawMonomial) encRawMonomial
        (fun q => rawMulMonR q.1.1 q.1.2 q.2) :=
      PolyTM.comp (PolyTM.pair (PolyTM.fst_of (PolyTM.fst (eb := ES) (ec := encRawMonomial)))
        (PolyTM.pair (PolyTM.snd_of (PolyTM.fst (eb := ES) (ec := encRawMonomial)))
          (PolyTM.snd (eb := ES) (ec := encRawMonomial))))
        rawMulMonR_polyTM
    have hmap := PolyTM.listMap (f := fun (c : List ℕ × RawMonomial) m₂ => rawMulMonR c.1 c.2 m₂) splitEncRawMonomial hstep
    have hres := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of ht1) ht2) (PolyTM.snd_of ht1)) hmap
    exact PolyTM.of_eq (fun _ => rfl) hres
  have houter := PolyTM.listFlatMap (f := fun (c : List ℕ × List RawMonomial) m₁ => c.2.map (rawMulMonR c.1 m₁))
    splitEncRawMonomial hinner
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.pair hE1 (PolyTM.snd_of hE2)) (PolyTM.fst_of hE2)) houter
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawPolySum_polyTM :
    PolyTM (encList (encList encRawMonomial)) (encList encRawMonomial) rawPolySum := by
  let eU : Unit → List Bool := fun _ => []
  have h := PolyTM.listFlatMap (ea := eU) (f := fun _ (l : List RawMonomial) => l) (splitEncList splitEncRawMonomial)
    (PolyTM.snd (eb := eU) (ec := encList encRawMonomial))
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id _)) h
  exact PolyTM.of_eq (fun _ => rfl) hres

/-! ### `spToRaw` Bridge Lemmas for Exact Agreement -/

def spToRaw {n : ℕ} (p : SparsePoly n) : List RawMonomial :=
  p.map fun m => (m.coeff, (List.finRange n).map m.exps)

lemma encSparsePoly_eq_raw {n : ℕ} (p : SparsePoly n) :
    encSparsePoly p = encList encRawMonomial (spToRaw p) := by
  unfold encSparsePoly spToRaw
  exact encList_map_eq encSparseMonomial encRawMonomial
    (fun m => (m.coeff, (List.finRange n).map m.exps))
    (fun m => by unfold encSparseMonomial encRawMonomial; rw [encList_ofFn_eq]) p

lemma encAtomEqZero_eq_raw {n : ℕ} (p : SparsePoly n) :
    encQFFormula (.atom (.eqZero p)) = rawAtomEqZeroBits (spToRaw p) := by
  simp [encQFFormula, encQFAtom, rawAtomEqZeroBits, encSparsePoly_eq_raw]

lemma encAtomGeZero_eq_raw {n : ℕ} (p : SparsePoly n) :
    encQFFormula (.atom (.geZero p)) = rawAtomGeZeroBits (spToRaw p) := by
  simp [encQFFormula, encQFAtom, rawAtomGeZeroBits, encSparsePoly_eq_raw]

lemma spToRaw_append {n : ℕ} (p q : SparsePoly n) :
    spToRaw (p ++ q) = spToRaw p ++ spToRaw q :=
  List.map_append

lemma spToRaw_polyScale {n : ℕ} (c : ℤ) (p : SparsePoly n) :
    spToRaw (polyScale c p) = rawPolyScale c (spToRaw p) := by
  simp [spToRaw, polyScale, rawPolyScale, List.map_map, Function.comp_def]

lemma spToRaw_polySub {n : ℕ} (p q : SparsePoly n) :
    spToRaw (polySub p q) = rawPolySub (spToRaw p) (spToRaw q) := by
  rw [polySub, spToRaw_append, spToRaw_polyScale]; rfl

lemma spToRaw_polyMul {n : ℕ} (p q : SparsePoly n) :
    spToRaw (polyMul p q) = rawPolyMulR (List.range n) (spToRaw p) (spToRaw q) := by
  unfold spToRaw polyMul rawPolyMulR
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro m₁ _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro m₂ _
  simp only [Function.comp_apply, mulMon, rawMulMonR]
  congr 1
  rw [← finRange_map_val n, List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply]
  have hv1 : (List.map m₁.exps (List.finRange n)).getD v.1 0 = m₁.exps v := by
    rw [List.getD_eq_getElem _ _ (by simp [v.2])]
    simp
  have hv2 : (List.map m₂.exps (List.finRange n)).getD v.1 0 = m₂.exps v := by
    rw [List.getD_eq_getElem _ _ (by simp [v.2])]
    simp
  rw [hv1, hv2]

lemma spToRaw_polySum {n : ℕ} (ps : List (SparsePoly n)) :
    spToRaw (polySum ps) = rawPolySum (ps.map spToRaw) := by
  unfold spToRaw polySum rawPolySum
  rw [List.map_flatMap, List.flatMap_map]
  rfl

lemma spToRaw_smConst {n : ℕ} (c : ℤ) :
    spToRaw (n := n) [smConst c] = [rawSmConstR (List.range n) c] := by
  unfold spToRaw smConst rawSmConstR
  simp only [List.map_singleton, List.singleton_inj]
  congr 1
  rw [← finRange_map_val, List.map_map]
  rfl

lemma spToRaw_smLinear {n : ℕ} (c : ℤ) (v : Fin n) :
    spToRaw (n := n) [smLinear c v] = [rawSmLinearR (List.range n) c v.1] := by
  simp only [spToRaw, List.map_singleton, smLinear, rawSmLinearR, ← finRange_map_val, List.map_map]
  congr 1; congr 1
  apply List.map_congr_left; intro i _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : i.1 = v.1 <;> simp [h]

lemma spToRaw_smSq {n : ℕ} (c : ℤ) (v : Fin n) :
    spToRaw (n := n) [smSq c v] = [rawSmSqR (List.range n) c v.1] := by
  simp only [spToRaw, List.map_singleton, smSq, rawSmSqR, ← finRange_map_val, List.map_map]
  congr 1; congr 1
  apply List.map_congr_left; intro i _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : i.1 = v.1 <;> simp [h]

lemma encVarEqBool_eq_raw {n : ℕ} (v : Fin n) (b : Bool) :
    encQFFormula (varEqBool v b) = rawVarEqBool (List.range n) v.1 b := by
  unfold varEqBool rawVarEqBool
  rw [encAtomEqZero_eq_raw]
  congr 1
  have h1 := spToRaw_smLinear (n := n) 1 v
  have h2 := spToRaw_smConst (n := n) (if b then -1 else 1)
  simp only [spToRaw, List.map_cons, List.map_nil] at h1 h2 ⊢
  rw [List.singleton_inj] at h1 h2
  rw [h1, h2]

lemma encImp1_eq_raw {n : ℕ} (v : Fin n) (b : Bool) (φ : QFFormula n) :
    encQFFormula (imp1 v b φ) = rawImp1Bits (List.range n) v.1 b (encQFFormula φ) := by
  simp [imp1, rawImp1Bits, rawOrBits, rawNotBits, encQFFormula, encVarEqBool_eq_raw]

lemma encImp2_eq_raw {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool) (φ : QFFormula n) :
    encQFFormula (imp2 v₁ b₁ v₂ b₂ φ) =
      rawImp2Bits (List.range n) v₁.1 b₁ v₂.1 b₂ (encQFFormula φ) := by
  simp [imp2, rawImp2Bits, encImp1_eq_raw]

lemma encImp3_eq_raw {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (φ : QFFormula n) :
    encQFFormula (imp3 v₁ b₁ v₂ b₂ v₃ b₃ φ) =
      rawImp3Bits (List.range n) v₁.1 b₁ v₂.1 b₂ v₃.1 b₃ (encQFFormula φ) := by
  simp [imp3, rawImp3Bits, encImp1_eq_raw]

lemma encImp4_eq_raw {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (v₄ : Fin n) (b₄ : Bool) (φ : QFFormula n) :
    encQFFormula (imp4 v₁ b₁ v₂ b₂ v₃ b₃ v₄ b₄ φ) =
      rawImp4Bits (List.range n) v₁.1 b₁ v₂.1 b₂ v₃.1 b₃ v₄.1 b₄ (encQFFormula φ) := by
  simp [imp4, rawImp4Bits, encImp1_eq_raw]

lemma encOneHot_eq_raw {n K : ℕ} (vars : Fin K → Fin n) :
    encQFFormula (oneHot vars) = rawOneHotBits (List.range n) ((List.finRange K).map fun q => (vars q).1) := by
  unfold oneHot rawOneHotBits
  rw [encAtomEqZero_eq_raw, spToRaw_append]
  congr 1
  simp only [List.length_map, List.length_finRange]
  congr 1
  · unfold spToRaw
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro q _
    have h := spToRaw_smLinear (n := n) 1 (vars q)
    simp only [spToRaw, List.map_cons, List.map_nil, List.singleton_inj] at h
    exact h
  · exact spToRaw_smConst ((K : ℤ) - 2)

end BitCombinators

/-! ## Section 2: Geometric Raw Helpers & `RawVFParams` Bundle -/

section RawParamsBundle

lemma vf_natBitLen_mono_up {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen; have := Nat.log_mono_right (b := 2) h; omega

lemma vf_natBitLen_add_le (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b + 1 := by
  unfold natBitLen
  by_cases h0 : a + b = 0
  · simp [h0]
  · have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
    have h1 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : a + b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1) + 1) := by
      rw [pow_succ']; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hsum
    omega

lemma vf_finRange_map_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem <;> simp

def vfIntEdgeToRaw (e : IntEdge) : RawIntEdge := (e.a, e.b)
def vfIntTriToRaw (Δ : IntTriangle) : RawIntTri := (Δ.v 0, (Δ.v 1, Δ.v 2))
def vfNormPolyToRaw (P : NormalizedPolygon) : RawNormPoly :=
  (P.edges.map vfIntEdgeToRaw, P.triangles.map vfIntTriToRaw)
def vfNormConnToRaw (inst : NormalizedConnInstance) : RawNormConn :=
  (inst.n, (List.finRange inst.n).map (fun i => vfNormPolyToRaw (inst.pieces i)))

lemma encodeNormalizedConn_eq_vfRaw (inst : NormalizedConnInstance) :
    encodeNormalizedConn inst = encRawNormConn (vfNormConnToRaw inst) := by
  unfold encodeNormalizedConn encRawNormConn vfNormConnToRaw
  rw [encList_ofFn_eq]
  congr 1
  apply encList_map_congr encNormalizedPolygon encRawNormPoly
  intro i
  unfold encNormalizedPolygon encRawNormPoly vfNormPolyToRaw
  congr 1
  · exact encList_map_eq encIntEdge encRawIntEdge vfIntEdgeToRaw (fun _ => rfl) _
  · exact encList_map_eq encIntTriangle encRawIntTri vfIntTriToRaw
      (fun Δ => by simp [encIntTriangle, encRawIntTri, vfIntTriToRaw, List.append_assoc]) _

def vfEdgeOffsets (polys : List RawNormPoly) : List ℕ :=
  (polys.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (0, [])).2.reverse

lemma vf_eFst : PolyTM encRawIntEdge encGaussianInt Prod.fst := by
  obtain ⟨m⟩ := splitEncGaussianInt.fst_concat (eb := encGaussianInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun e => m.outputsFun e⟩⟩

lemma vf_eSnd : PolyTM encRawIntEdge encGaussianInt Prod.snd := by
  obtain ⟨m⟩ := splitEncGaussianInt.snd_concat (eb := encGaussianInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun e => m.outputsFun e⟩⟩

lemma vf_tV0 : PolyTM encRawIntTri encGaussianInt Prod.fst := by
  obtain ⟨m⟩ := splitEncGaussianInt.fst_concat
    (eb := fun q : GaussianInt × GaussianInt => encGaussianInt q.1 ++ encGaussianInt q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma vf_tRest : PolyTM encRawIntTri encRawIntEdge Prod.snd := by
  obtain ⟨m⟩ := splitEncGaussianInt.snd_concat
    (eb := fun q : GaussianInt × GaussianInt => encGaussianInt q.1 ++ encGaussianInt q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma vf_polyEdges : PolyTM encRawNormPoly (encList encRawIntEdge) Prod.fst := by
  obtain ⟨m⟩ := (splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma vf_polyTris : PolyTM encRawNormPoly (encList encRawIntTri) Prod.snd := by
  obtain ⟨m⟩ := (splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

def vfAllEdgesList (polys : List RawNormPoly) : List RawIntEdge :=
  polys.flatMap Prod.fst

abbrev VFRawTriPair := (ℕ × ℕ) × (ℕ × ℕ)
def encVFRawTriPair (p : VFRawTriPair) : List Bool :=
  (encNat p.1.1 ++ encNat p.1.2) ++ (encNat p.2.1 ++ encNat p.2.2)

lemma splitEncVFRawTriPair : HasPolySplitter encVFRawTriPair :=
  (splitEncNat.append splitEncNat).append (splitEncNat.append splitEncNat)

def vfTriPairsList (polys : List RawNormPoly) (nRange : List ℕ) : List VFRawTriPair :=
  nRange.flatMap fun i =>
    nRange.flatMap fun j =>
      if i < j then
        let tiLen := (polys.getD i ([], [])).2.length
        let tjLen := (polys.getD j ([], [])).2.length
        (List.range tiLen).flatMap fun ti =>
          (List.range tjLen).map fun tj => ((i, ti), (j, tj))
      else []

lemma vfEdgeOffsets_polyTM : PolyTM (encList encRawNormPoly) (encList encNat) vfEdgeOffsets := by
  let eU : Unit → List Bool := fun _ => []
  let S := ℕ × List ℕ
  let eS : S → List Bool := encProd encNat (encList encNat)
  let step : Unit × S × RawNormPoly → S := fun t => (t.2.1.1 + t.2.2.1.length, t.2.1.1 :: t.2.1.2)
  have hstep : PolyTM (encProd eU (encProd eS encRawNormPoly)) eS step := by
    have hacc : PolyTM (encProd eU (encProd eS encRawNormPoly)) encNat (fun t => t.2.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hlist : PolyTM (encProd eU (encProd eS encRawNormPoly)) (encList encNat) (fun t => t.2.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hP1 : PolyTM (encProd eU (encProd eS encRawNormPoly)) (encList encRawIntEdge) (fun t => t.2.2.1) :=
      PolyTM.comp (PolyTM.snd_of PolyTM.snd)
        ((splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri))
    exact PolyTM.pair (PolyTM.comp₂ hacc (PolyTM.comp hP1 (PolyTM.listLen splitEncRawIntEdge)) PolyTM.natAdd)
      (PolyTM.comp₂ hacc hlist (PolyTM.listCons encNat))
  have hfold := PolyTM.listFoldl splitEncRawNormPoly hstep
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 16)
    (fun _ s₀ l k _ => by
      rcases s₀ with ⟨a₀, l₀⟩
      set N := (encProd eU (encProd eS (encList encRawNormPoly)) ((), (a₀, l₀), l)).length
      have htake_len : (encList encRawNormPoly (l.take k)).length ≤ (encList encRawNormPoly l).length := by
        have h := encList_append_len encRawNormPoly (l.take k) (l.drop k)
        rw [List.take_append_drop] at h
        have hge := encList_length_ge encRawNormPoly (l.drop k); omega
      have hl_enc : (encList encRawNormPoly l).length ≤ N :=
        le_trans (right_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ ((), (a₀, l₀), l))
      have htake_l : (l.take k).length ≤ N := by
        have h1 := encList_length_ge encRawNormPoly l
        simp only [List.length_take]; omega
      have ha0 : natBitLen a₀ ≤ N :=
        le_trans (natBitLen_le_encNat_length a₀)
          (le_trans (left_le_encProd_length encNat _ (a₀, l₀))
            (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ ((), (a₀, l₀), l))))
      have hl0 : (encList encNat l₀).length ≤ N :=
        le_trans (right_le_encProd_length encNat _ (a₀, l₀))
          (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ ((), (a₀, l₀), l)))
      have hgen : ∀ (xs : List RawNormPoly) (a : ℕ) (acc : List ℕ),
          a + (encList encRawNormPoly xs).length ≤ a₀ + N →
          let r := xs.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a, acc)
          r.1 ≤ a₀ + N ∧
          (encList encNat r.2).length ≤ (encList encNat acc).length + xs.length * (4 * N + 8) := by
        intro xs
        induction xs with
        | nil => intro a acc hle; simp; omega
        | cons P t ih =>
          intro a acc hle
          simp only [List.foldl_cons, List.length_cons, encList, List.length_append] at hle ⊢
          have hP1 : P.1.length ≤ (encRawNormPoly P).length := by
            have := encList_length_ge encRawIntEdge P.1
            unfold encRawNormPoly; rw [List.length_append]; omega
          obtain ⟨h1, h2⟩ := ih (a + P.1.length) (a :: acc) (by omega)
          have ha_len : (encNat a).length ≤ 4 * N + 7 := by
            have he := encNat_length_le a
            have hnb1 : natBitLen a ≤ natBitLen (a₀ + N) := vf_natBitLen_mono_up (by omega)
            have hnb2 := vf_natBitLen_add_le a₀ N
            have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
            omega
          have hcons : (encList encNat (a :: acc)).length ≤ (encList encNat acc).length + (4 * N + 8) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul : (t.length + 1) * (4 * N + 8) = t.length * (4 * N + 8) + (4 * N + 8) := by ring
          exact ⟨h1, by omega⟩
      obtain ⟨h1, h2⟩ := hgen (l.take k) a₀ l₀ (by omega)
      dsimp only [eS, step] at h1 h2 ⊢
      rw [encProd_length]
      have ha_end : (encNat ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a₀, l₀)).1).length ≤
          4 * N + 7 := by
        have he := encNat_length_le ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a₀, l₀)).1
        have hnb1 : natBitLen _ ≤ natBitLen (a₀ + N) := vf_natBitLen_mono_up h1
        have hnb2 := vf_natBitLen_add_le a₀ N
        have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
        omega
      have hmul : (l.take k).length * (4 * N + 8) ≤ N * (4 * N + 8) := Nat.mul_le_mul_right _ htake_l
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hprep : PolyTM (encList encRawNormPoly) (encProd eU (encProd eS (encList encRawNormPoly)))
      (fun l => ((), (0, []), l)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.pair (PolyTM.const _ eS (0, [])) (PolyTM.id (encList encRawNormPoly)))
  have h1 := PolyTM.comp hprep hfold
  have hres1 := PolyTM.snd_of h1
  have hres := PolyTM.comp hres1 (PolyTM.listReverse splitEncNat)
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma vfAllEdgesList_polyTM : PolyTM (encList encRawNormPoly) (encList encRawIntEdge) vfAllEdgesList := by
  let eU : Unit → List Bool := fun _ => []
  have hf := PolyTM.listFlatMap (ea := eU) splitEncRawNormPoly (f := fun _ (P : RawNormPoly) => P.1)
    (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawNormPoly)) vf_polyEdges)
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id (encList encRawNormPoly))) hf
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma vfTriPairsList_polyTM :
    PolyTM (encProd (encList encRawNormPoly) (encList encNat)) (encList encVFRawTriPair)
      (fun p => vfTriPairsList p.1 p.2) := by
  let e1 := encProd (encList encRawNormPoly) (encList encNat)
  let inner2 : (List RawNormPoly × ℕ) × ℕ → List VFRawTriPair := fun q =>
    if q.1.2 < q.2 then
      let tiLen := (q.1.1.getD q.1.2 ([], [])).2.length
      let tjLen := (q.1.1.getD q.2 ([], [])).2.length
      (List.range tiLen).flatMap fun ti =>
        (List.range tjLen).map fun tj => ((q.1.2, ti), (q.2, tj))
    else []
  have hinner2 : PolyTM (encProd (encProd (encList encRawNormPoly) encNat) encNat) (encList encVFRawTriPair) inner2 := by
    let E2 := encProd (encProd (encList encRawNormPoly) encNat) encNat
    have hpolys : PolyTM E2 (encList encRawNormPoly) (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
    have hi : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have hj : PolyTM E2 encNat (fun q => q.2) := PolyTM.snd
    have hcond : PolyTM E2 encBool (fun q => decide (q.1.2 < q.2)) := PolyTM.comp₂ hi hj PolyTM.natBlt
    have hpi : PolyTM E2 encRawNormPoly (fun q => q.1.1.getD q.1.2 ([], [])) :=
      PolyTM.comp₂ hpolys hi (PolyTM.listGetD splitEncRawNormPoly ([], []))
    have hpj : PolyTM E2 encRawNormPoly (fun q => q.1.1.getD q.2 ([], [])) :=
      PolyTM.comp₂ hpolys hj (PolyTM.listGetD splitEncRawNormPoly ([], []))
    have htiLen : PolyTM E2 encNat (fun q => (q.1.1.getD q.1.2 ([], [])).2.length) :=
      PolyTM.comp (PolyTM.comp hpi ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)))
        (PolyTM.listLen splitEncRawIntTri)
    have htjLen : PolyTM E2 encNat (fun q => (q.1.1.getD q.2 ([], [])).2.length) :=
      PolyTM.comp (PolyTM.comp hpj ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)))
        (PolyTM.listLen splitEncRawIntTri)
    have hget_tri_le : ∀ (polys : List RawNormPoly) (idx : ℕ),
        (polys.getD idx ([], [])).2.length ≤ (encList encRawNormPoly polys).length := fun polys idx => by
      by_cases h : idx < polys.length
      · rw [List.getD_eq_getElem _ _ h]
        have h1 := encList_length_ge encRawIntTri (polys[idx]'h).2
        have h2 : (encList encRawIntTri (polys[idx]'h).2).length ≤ (encRawNormPoly (polys[idx]'h)).length := by
          unfold encRawNormPoly; rw [List.length_append]; omega
        have h3 := encA_le_encList encRawNormPoly (List.getElem_mem h)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp
    have htiRange : PolyTM E2 (encList encNat) (fun q => List.range (q.1.1.getD q.1.2 ([], [])).2.length) :=
      PolyTM.listRange htiLen Polynomial.X (fun q => by
        simp only [Polynomial.eval_X]
        have h1 := hget_tri_le q.1.1 q.1.2
        have h2 : (encList encRawNormPoly q.1.1).length ≤ (E2 q).length :=
          le_trans (left_le_encProd_length _ encNat q.1) (left_le_encProd_length _ encNat q)
        omega)
    have htjRange : PolyTM E2 (encList encNat) (fun q => List.range (q.1.1.getD q.2 ([], [])).2.length) :=
      PolyTM.listRange htjLen Polynomial.X (fun q => by
        simp only [Polynomial.eval_X]
        have h1 := hget_tri_le q.1.1 q.2
        have h2 : (encList encRawNormPoly q.1.1).length ≤ (E2 q).length :=
          le_trans (left_le_encProd_length _ encNat q.1) (left_le_encProd_length _ encNat q)
        omega)
    let eCtxTJ := encProd (encProd encNat encNat) encNat
    let eTJ := encProd eCtxTJ encNat
    have hmkTP : PolyTM eTJ encVFRawTriPair (fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) := by
      have hi_ : PolyTM eTJ encNat (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hti_ : PolyTM eTJ encNat (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
      have hj_ : PolyTM eTJ encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have htj_ : PolyTM eTJ encNat (fun p => p.2) := PolyTM.snd
      exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.concat hi_ hti_) (PolyTM.concat hj_ htj_))
    have hmapTJ : PolyTM (encProd eCtxTJ (encList encNat)) (encList encVFRawTriPair)
        (fun t => t.2.map fun tj => ((t.1.1.1, t.1.2), (t.1.1.2, tj))) :=
      PolyTM.listMap splitEncNat (f := fun (c : (ℕ × ℕ) × ℕ) (tj : ℕ) => ((c.1.1, c.2), (c.1.2, tj))) hmkTP
    let eCtxTI := encProd (encProd encNat encNat) (encList encNat)
    have hflatTI : PolyTM (encProd eCtxTI (encList encNat)) (encList encVFRawTriPair)
        (fun t => t.2.flatMap fun ti => t.1.2.map fun tj => ((t.1.1.1, ti), (t.1.1.2, tj))) :=
      PolyTM.listFlatMap splitEncNat (f := fun (c : (ℕ × ℕ) × List ℕ) (ti : ℕ) => c.2.map fun tj => ((c.1.1, ti), (c.1.2, tj)))
        (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) PolyTM.snd) (PolyTM.snd_of PolyTM.fst)) hmapTJ)
    have hthen1 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hi hj) htjRange) htiRange) hflatTI
    have hthen : PolyTM E2 (encList encVFRawTriPair)
        (fun q => (List.range (q.1.1.getD q.1.2 ([], [])).2.length).flatMap fun ti =>
          (List.range (q.1.1.getD q.2 ([], [])).2.length).map fun tj => ((q.1.2, ti), (q.2, tj))) :=
      PolyTM.of_eq (fun _ => rfl) hthen1
    exact PolyTM.of_eq (fun q => by simp [inner2]) (PolyTM.ite hcond hthen (PolyTM.listNil E2 encVFRawTriPair))
  have hflatJ : PolyTM (encProd (encProd (encList encRawNormPoly) encNat) (encList encNat)) (encList encVFRawTriPair)
      (fun t => t.2.flatMap fun j => inner2 (t.1, j)) :=
    PolyTM.listFlatMap splitEncNat (f := fun c j => inner2 (c, j)) hinner2
  have hflatI : PolyTM (encProd e1 (encList encNat)) (encList encVFRawTriPair)
      (fun t => t.2.flatMap fun i => t.1.2.flatMap fun j => inner2 ((t.1.1, i), j)) := by
    have hsub := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) PolyTM.snd) (PolyTM.snd_of PolyTM.fst)) hflatJ
    exact PolyTM.listFlatMap splitEncNat (f := fun (c : List RawNormPoly × List ℕ) (i : ℕ) => c.2.flatMap fun j => inner2 ((c.1, i), j))
      (PolyTM.of_eq (fun _ => rfl) hsub)
  have hres1 := PolyTM.comp (PolyTM.pair (PolyTM.id e1) PolyTM.snd) hflatI
  exact PolyTM.of_eq (fun _ => rfl) hres1

def rawEdgeVec (e : RawIntEdge) : GaussianInt := e.2 - e.1

def rawReflectEdge (e : RawIntEdge) : RawIntEdge := (e.2.conj, e.1.conj)

def rawCondReflectEdge (allEdges : List RawIntEdge) (α : ℕ) (b : Bool) : RawIntEdge :=
  let e := allEdges.getD α (0, 0)
  if b then rawReflectEdge e else e

def rawReflectTri (t : RawIntTri) : RawIntTri := (t.1.conj, (t.2.2.conj, t.2.1.conj))

def rawCondReflectTri (polys : List RawNormPoly) (i ti : ℕ) (b : Bool) : RawIntTri :=
  let t := (polys.getD i ([], [])).2.getD ti (0, (0, 0))
  if b then rawReflectTri t else t

def vfRawTriVert (t : RawIntTri) (q : ℕ) : GaussianInt :=
  if q == 0 then t.1 else if q == 1 then t.2.1 else t.2.2

def rawTriSideVec (t : RawIntTri) (s : ℕ) : GaussianInt :=
  if s == 0 then t.2.1 - t.1 else if s == 1 then t.2.2 - t.2.1 else t.1 - t.2.2

lemma rawEdgeVec_polyTM : PolyTM encRawIntEdge encGaussianInt rawEdgeVec := by
  have h := PolyTM.comp₂ vf_eSnd vf_eFst PolyTM.gIntSub
  exact PolyTM.of_eq (fun _ => rfl) h

lemma rawCondReflectEdge_polyTM :
    PolyTM (encProd (encList encRawIntEdge) (encProd encNat encBool)) encRawIntEdge
      (fun p => rawCondReflectEdge p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encRawIntEdge) (encProd encNat encBool)
  have h1 : PolyTM E (encList encRawIntEdge) Prod.fst := PolyTM.fst
  have h2 : PolyTM E (encProd encNat encBool) Prod.snd := PolyTM.snd
  have he := PolyTM.comp₂ h1 (PolyTM.fst_of h2) (PolyTM.listGetD splitEncRawIntEdge (0, 0))
  have href := PolyTM.concat
    (PolyTM.comp (PolyTM.comp he vf_eSnd) PolyTM.gIntConj)
    (PolyTM.comp (PolyTM.comp he vf_eFst) PolyTM.gIntConj)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite (PolyTM.snd_of h2) href he)

lemma rawCondReflectTri_polyTM :
    PolyTM (encProd (encList encRawNormPoly) (encProd (encProd encNat encNat) encBool)) encRawIntTri
      (fun p => rawCondReflectTri p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let E := encProd (encList encRawNormPoly) (encProd (encProd encNat encNat) encBool)
  have h1 : PolyTM E (encList encRawNormPoly) Prod.fst := PolyTM.fst
  have h2 : PolyTM E (encProd (encProd encNat encNat) encBool) Prod.snd := PolyTM.snd
  have hP := PolyTM.comp₂ h1 (PolyTM.fst_of (PolyTM.fst_of h2))
    (PolyTM.listGetD splitEncRawNormPoly ([], []))
  have hTs := PolyTM.comp hP vf_polyTris
  have ht := PolyTM.comp₂ hTs (PolyTM.snd_of (PolyTM.fst_of h2))
    (PolyTM.listGetD splitEncRawIntTri (0, (0, 0)))
  have hv0 := PolyTM.comp ht vf_tV0
  have htail := PolyTM.comp ht vf_tRest
  have hv1 := PolyTM.comp htail vf_eFst
  have hv2 := PolyTM.comp htail vf_eSnd
  have href := PolyTM.concat (PolyTM.comp hv0 PolyTM.gIntConj)
    (PolyTM.concat (PolyTM.comp hv2 PolyTM.gIntConj) (PolyTM.comp hv1 PolyTM.gIntConj))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite (PolyTM.snd_of h2) href ht)

lemma vfRawTriVert_polyTM :
    PolyTM (encProd encRawIntTri encNat) encGaussianInt (fun p => vfRawTriVert p.1 p.2) := by
  let E := encProd encRawIntTri encNat
  have h1 : PolyTM E encRawIntTri Prod.fst := PolyTM.fst
  have h2 : PolyTM E encNat Prod.snd := PolyTM.snd
  have hv0 := PolyTM.comp h1 vf_tV0
  have htail := PolyTM.comp h1 vf_tRest
  have hv1 := PolyTM.comp htail vf_eFst
  have hv2 := PolyTM.comp htail vf_eSnd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite (PolyTM.comp₂ h2 (PolyTM.const E encNat 0) PolyTM.natBeq) hv0
      (PolyTM.ite (PolyTM.comp₂ h2 (PolyTM.const E encNat 1) PolyTM.natBeq) hv1 hv2))

lemma rawTriSideVec_polyTM :
    PolyTM (encProd encRawIntTri encNat) encGaussianInt (fun p => rawTriSideVec p.1 p.2) := by
  let E := encProd encRawIntTri encNat
  have h1 : PolyTM E encRawIntTri Prod.fst := PolyTM.fst
  have h2 : PolyTM E encNat Prod.snd := PolyTM.snd
  have hv0 := PolyTM.comp h1 vf_tV0
  have htail := PolyTM.comp h1 vf_tRest
  have hv1 := PolyTM.comp htail vf_eFst
  have hv2 := PolyTM.comp htail vf_eSnd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite (PolyTM.comp₂ h2 (PolyTM.const E encNat 0) PolyTM.natBeq)
      (PolyTM.comp₂ hv1 hv0 PolyTM.gIntSub)
      (PolyTM.ite (PolyTM.comp₂ h2 (PolyTM.const E encNat 1) PolyTM.natBeq)
        (PolyTM.comp₂ hv2 hv1 PolyTM.gIntSub)
        (PolyTM.comp₂ hv0 hv2 PolyTM.gIntSub)))

lemma listNatMax_polyTM : PolyTM (encList encNat) encNat (fun l => l.foldl max 0) := by
  let eU : Unit → List Bool := fun _ => []
  have hstep : PolyTM (encProd eU (encProd encNat encNat)) encNat (fun t => max t.2.1 t.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd (eb := eU) (ec := encProd encNat encNat)))
      (PolyTM.snd_of (PolyTM.snd (eb := eU) (ec := encProd encNat encNat))) PolyTM.natMax
  have hfold := PolyTM.listFoldl splitEncNat hstep (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      have hgen : ∀ (xs : List ℕ) (acc : ℕ),
          natBitLen (xs.foldl max acc) ≤ max (natBitLen acc) (encList encNat xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons a t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append]
          have h1 := ih (max acc a)
          have hmax : natBitLen (max acc a) = max (natBitLen acc) (natBitLen a) := by
            rcases le_total acc a with h | h
            · rw [max_eq_right h, max_eq_right (vf_natBitLen_mono_up h)]
            · rw [max_eq_left h, max_eq_left (vf_natBitLen_mono_up h)]
          have ha := natBitLen_le_encNat_length a
          omega
      have htake : (encList encNat (l.take k)).length ≤ (encList encNat l).length := by
        have := encList_append_len encNat (l.take k) (l.drop k)
        rw [List.take_append_drop] at this
        have := encList_length_ge encNat (l.drop k)
        omega
      have h1' : natBitLen ((l.take k).foldl (fun s b => max s b) s₀) ≤
          max (natBitLen s₀) (encList encNat (l.take k)).length := hgen (l.take k) s₀
      have h2' : (encNat ((l.take k).foldl (fun s b => max s b) s₀)).length ≤
          2 * natBitLen ((l.take k).foldl (fun s b => max s b) s₀) + 1 := encNat_length_le _
      have hs0 : natBitLen s₀ ≤ (encProd eU (encProd encNat (encList encNat)) (u, s₀, l)).length :=
        le_trans (natBitLen_le_encNat_length s₀)
          (le_trans (left_le_encProd_length encNat _ (s₀, l))
            (right_le_encProd_length eU _ (u, s₀, l)))
      have hl : (encList encNat l).length ≤ (encProd eU (encProd encNat (encList encNat)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat _ (s₀, l))
          (right_le_encProd_length eU _ (u, s₀, l))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hres1 := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.pair (PolyTM.const _ encNat 0) (PolyTM.id _))) hfold
  exact PolyTM.of_eq (fun _ => rfl) hres1

def rawVertBound (polys : List RawNormPoly) : ℕ :=
  let eMax := (polys.flatMap fun P => P.1.map fun e =>
    max (max e.1.re.natAbs e.1.im.natAbs) (max e.2.re.natAbs e.2.im.natAbs)).foldl max 0
  let tMax := (polys.flatMap fun P => P.2.flatMap fun t =>
    [ max t.1.re.natAbs t.1.im.natAbs,
      max t.2.1.re.natAbs t.2.1.im.natAbs,
      max t.2.2.re.natAbs t.2.2.im.natAbs ]).foldl max 0
  max (1 + eMax) (1 + tMax)

def rawGeomBound (polys : List RawNormPoly) : ℕ :=
  let eMax := (polys.flatMap fun P => P.1.map fun e =>
    let v := rawEdgeVec e
    max v.re.natAbs v.im.natAbs).foldl max 0
  let tMax := (polys.flatMap fun P => P.2.flatMap fun t =>
    [ max (t.2.1 - t.1).re.natAbs (t.2.1 - t.1).im.natAbs,
      max (t.2.2 - t.2.1).re.natAbs (t.2.2 - t.2.1).im.natAbs,
      max (t.1 - t.2.2).re.natAbs (t.1 - t.2.2).im.natAbs ]).foldl max 0
  max (1 + eMax) (1 + tMax)

lemma gIntMaxAbs_polyTM :
    PolyTM encGaussianInt encNat (fun g => max g.re.natAbs g.im.natAbs) :=
  PolyTM.comp₂ (PolyTM.comp' gIntRe_polyTM PolyTM.intNatAbs)
    (PolyTM.comp' gIntIm_polyTM PolyTM.intNatAbs) PolyTM.natMax

lemma rawVertBound_polyTM : PolyTM (encList encRawNormPoly) encNat rawVertBound := by
  let eU : Unit → List Bool := fun _ => []
  have heItem : PolyTM (encProd eU encRawIntEdge) encNat (fun p =>
      max (max p.2.1.re.natAbs p.2.1.im.natAbs) (max p.2.2.re.natAbs p.2.2.im.natAbs)) := by
    have hsnd := PolyTM.snd (eb := eU) (ec := encRawIntEdge)
    have h1 := PolyTM.comp (PolyTM.comp hsnd vf_eFst) gIntMaxAbs_polyTM
    have h2 := PolyTM.comp (PolyTM.comp hsnd vf_eSnd) gIntMaxAbs_polyTM
    exact PolyTM.comp₂ h1 h2 PolyTM.natMax
  have hePolyArg : PolyTM (encProd eU encRawNormPoly) (encProd eU (encList encRawIntEdge))
      (fun p => ((), p.2.1)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawNormPoly)) vf_polyEdges)
  have hePoly1 := PolyTM.comp hePolyArg
    (PolyTM.listMap splitEncRawIntEdge
      (f := fun (_ : Unit) (e : RawIntEdge) =>
        max (max e.1.re.natAbs e.1.im.natAbs) (max e.2.re.natAbs e.2.im.natAbs))
      heItem)
  have hePoly : PolyTM (encProd eU encRawNormPoly) (encList encNat)
      (fun p => p.2.1.map fun e => max (max e.1.re.natAbs e.1.im.natAbs) (max e.2.re.natAbs e.2.im.natAbs)) :=
    PolyTM.of_eq (fun _ => rfl) hePoly1
  have heAll := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id _))
    (PolyTM.listFlatMap splitEncRawNormPoly
      (f := fun (_ : Unit) (P : RawNormPoly) =>
        P.1.map fun e => max (max e.1.re.natAbs e.1.im.natAbs) (max e.2.re.natAbs e.2.im.natAbs))
      hePoly)
  have htItem : PolyTM (encProd eU encRawIntTri) (encList encNat) (fun p =>
      [ max p.2.1.re.natAbs p.2.1.im.natAbs,
        max p.2.2.1.re.natAbs p.2.2.1.im.natAbs,
        max p.2.2.2.re.natAbs p.2.2.2.im.natAbs ]) := by
    have ht := PolyTM.snd (eb := eU) (ec := encRawIntTri)
    have hv0 := PolyTM.comp (PolyTM.comp ht vf_tV0) gIntMaxAbs_polyTM
    have htail := PolyTM.comp ht vf_tRest
    have hv1 := PolyTM.comp (PolyTM.comp htail vf_eFst) gIntMaxAbs_polyTM
    have hv2 := PolyTM.comp (PolyTM.comp htail vf_eSnd) gIntMaxAbs_polyTM
    exact PolyTM.comp₂ hv0
      (PolyTM.comp₂ hv1 (PolyTM.comp₂ hv2 (PolyTM.listNil _ encNat) (PolyTM.listCons encNat)) (PolyTM.listCons encNat))
      (PolyTM.listCons encNat)
  have htPolyArg : PolyTM (encProd eU encRawNormPoly) (encProd eU (encList encRawIntTri))
      (fun p => ((), p.2.2)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawNormPoly)) vf_polyTris)
  have htPoly1 := PolyTM.comp htPolyArg
    (PolyTM.listFlatMap splitEncRawIntTri
      (f := fun (_ : Unit) (t : RawIntTri) =>
        [ max t.1.re.natAbs t.1.im.natAbs,
          max t.2.1.re.natAbs t.2.1.im.natAbs,
          max t.2.2.re.natAbs t.2.2.im.natAbs ])
      htItem)
  have htPoly : PolyTM (encProd eU encRawNormPoly) (encList encNat)
      (fun p => p.2.2.flatMap fun t =>
        [ max t.1.re.natAbs t.1.im.natAbs,
          max t.2.1.re.natAbs t.2.1.im.natAbs,
          max t.2.2.re.natAbs t.2.2.im.natAbs ]) :=
    PolyTM.of_eq (fun _ => rfl) htPoly1
  have htAll := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id _))
    (PolyTM.listFlatMap splitEncRawNormPoly
      (f := fun (_ : Unit) (P : RawNormPoly) => P.2.flatMap fun t =>
        [ max t.1.re.natAbs t.1.im.natAbs,
          max t.2.1.re.natAbs t.2.1.im.natAbs,
          max t.2.2.re.natAbs t.2.2.im.natAbs ])
      htPoly)
  exact PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.const _ encNat 1) (PolyTM.comp heAll listNatMax_polyTM) PolyTM.natAdd)
    (PolyTM.comp₂ (PolyTM.const _ encNat 1) (PolyTM.comp htAll listNatMax_polyTM) PolyTM.natAdd)
    PolyTM.natMax

lemma rawGeomBound_polyTM : PolyTM (encList encRawNormPoly) encNat rawGeomBound := by
  let eU : Unit → List Bool := fun _ => []
  have heItem : PolyTM (encProd eU encRawIntEdge) encNat (fun p =>
      max (rawEdgeVec p.2).re.natAbs (rawEdgeVec p.2).im.natAbs) :=
    PolyTM.comp (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawIntEdge)) rawEdgeVec_polyTM) gIntMaxAbs_polyTM
  have hePolyArg : PolyTM (encProd eU encRawNormPoly) (encProd eU (encList encRawIntEdge))
      (fun p => ((), p.2.1)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawNormPoly)) vf_polyEdges)
  have hePoly1 := PolyTM.comp hePolyArg
    (PolyTM.listMap splitEncRawIntEdge
      (f := fun (_ : Unit) (e : RawIntEdge) =>
        max (rawEdgeVec e).re.natAbs (rawEdgeVec e).im.natAbs)
      heItem)
  have hePoly : PolyTM (encProd eU encRawNormPoly) (encList encNat)
      (fun p => p.2.1.map fun e => max (rawEdgeVec e).re.natAbs (rawEdgeVec e).im.natAbs) :=
    PolyTM.of_eq (fun _ => rfl) hePoly1
  have heAll := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id _))
    (PolyTM.listFlatMap splitEncRawNormPoly
      (f := fun (_ : Unit) (P : RawNormPoly) =>
        P.1.map fun e => max (rawEdgeVec e).re.natAbs (rawEdgeVec e).im.natAbs)
      hePoly)
  have htItem : PolyTM (encProd eU encRawIntTri) (encList encNat) (fun p =>
      [ max (p.2.2.1 - p.2.1).re.natAbs (p.2.2.1 - p.2.1).im.natAbs,
        max (p.2.2.2 - p.2.2.1).re.natAbs (p.2.2.2 - p.2.2.1).im.natAbs,
        max (p.2.1 - p.2.2.2).re.natAbs (p.2.1 - p.2.2.2).im.natAbs ]) := by
    have ht := PolyTM.snd (eb := eU) (ec := encRawIntTri)
    have hv0 := PolyTM.comp ht vf_tV0
    have htail := PolyTM.comp ht vf_tRest
    have hv1 := PolyTM.comp htail vf_eFst
    have hv2 := PolyTM.comp htail vf_eSnd
    have hs0 := PolyTM.comp (PolyTM.comp₂ hv1 hv0 PolyTM.gIntSub) gIntMaxAbs_polyTM
    have hs1 := PolyTM.comp (PolyTM.comp₂ hv2 hv1 PolyTM.gIntSub) gIntMaxAbs_polyTM
    have hs2 := PolyTM.comp (PolyTM.comp₂ hv0 hv2 PolyTM.gIntSub) gIntMaxAbs_polyTM
    exact PolyTM.comp₂ hs0
      (PolyTM.comp₂ hs1 (PolyTM.comp₂ hs2 (PolyTM.listNil _ encNat) (PolyTM.listCons encNat)) (PolyTM.listCons encNat))
      (PolyTM.listCons encNat)
  have htPolyArg : PolyTM (encProd eU encRawNormPoly) (encProd eU (encList encRawIntTri))
      (fun p => ((), p.2.2)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encRawNormPoly)) vf_polyTris)
  have htPoly1 := PolyTM.comp htPolyArg
    (PolyTM.listFlatMap splitEncRawIntTri
      (f := fun (_ : Unit) (t : RawIntTri) =>
        [ max (t.2.1 - t.1).re.natAbs (t.2.1 - t.1).im.natAbs,
          max (t.2.2 - t.2.1).re.natAbs (t.2.2 - t.2.1).im.natAbs,
          max (t.1 - t.2.2).re.natAbs (t.1 - t.2.2).im.natAbs ])
      htItem)
  have htPoly : PolyTM (encProd eU encRawNormPoly) (encList encNat)
      (fun p => p.2.2.flatMap fun t =>
        [ max (t.2.1 - t.1).re.natAbs (t.2.1 - t.1).im.natAbs,
          max (t.2.2 - t.2.1).re.natAbs (t.2.2 - t.2.1).im.natAbs,
          max (t.1 - t.2.2).re.natAbs (t.1 - t.2.2).im.natAbs ]) :=
    PolyTM.of_eq (fun _ => rfl) htPoly1
  have htAll := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.id _))
    (PolyTM.listFlatMap splitEncRawNormPoly
      (f := fun (_ : Unit) (P : RawNormPoly) => P.2.flatMap fun t =>
        [ max (t.2.1 - t.1).re.natAbs (t.2.1 - t.1).im.natAbs,
          max (t.2.2 - t.2.1).re.natAbs (t.2.2 - t.2.1).im.natAbs,
          max (t.1 - t.2.2).re.natAbs (t.1 - t.2.2).im.natAbs ])
      htPoly)
  exact PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.const _ encNat 1) (PolyTM.comp heAll listNatMax_polyTM) PolyTM.natAdd)
    (PolyTM.comp₂ (PolyTM.const _ encNat 1) (PolyTM.comp htAll listNatMax_polyTM) PolyTM.natAdd)
    PolyTM.natMax

def rawOwnerTable (polys : List RawNormPoly) : List ℕ :=
  polys.zipIdx.flatMap fun (P, i) => P.1.map fun _ => i

lemma rawOwnerTable_polyTM : PolyTM (encList encRawNormPoly) (encList encNat) rawOwnerTable := by
  let E := encCat encRawNormPoly encNat
  let eU : Unit → List Bool := fun _ => []
  have hzip := PolyTM.listZipIdx splitEncRawNormPoly
  have hsnd := PolyTM.snd (eb := eU) (ec := E)
  have hP1 : PolyTM (encProd eU E) (encList encRawIntEdge) (fun q => q.2.1.1) :=
    PolyTM.comp (PolyTM.comp hsnd (PolyTM.fst_cat splitEncRawNormPoly)) vf_polyEdges
  have hi : PolyTM (encProd eU E) encNat (fun q => q.2.2) :=
    PolyTM.comp hsnd (PolyTM.snd_cat splitEncRawNormPoly)
  have hmap1 := PolyTM.listMap splitEncRawIntEdge (f := fun (i : ℕ) (_ : RawIntEdge) => i)
    (PolyTM.fst (eb := encNat) (ec := encRawIntEdge))
  have hmap := PolyTM.comp (PolyTM.pair hi hP1) hmap1
  have hflat1 := PolyTM.listFlatMap (splitEncRawNormPoly.append splitEncNat)
    (f := fun (_ : Unit) (q : RawNormPoly × ℕ) => q.1.1.map fun _ => q.2) hmap
  have hflat := PolyTM.comp (PolyTM.pair (PolyTM.const _ eU ()) hzip) hflat1
  exact PolyTM.of_eq (fun _ => rfl) hflat

def rawPrefixSumsRec : ℕ → List ℕ → List ℕ
  | _, [] => []
  | acc, x :: xs => acc :: rawPrefixSumsRec (acc + x) xs

def rawPrefixSums (xs : List ℕ) : List ℕ :=
  (xs.foldl (fun (st : ℕ × List ℕ) x => (st.1 + x, st.1 :: st.2)) (0, [])).2.reverse

lemma vf_foldl_prefix (xs : List ℕ) (acc : ℕ) (rev : List ℕ) :
    (xs.foldl (fun (st : ℕ × List ℕ) x => (st.1 + x, st.1 :: st.2)) (acc, rev)).2.reverse =
      rev.reverse ++ rawPrefixSumsRec acc xs := by
  induction xs generalizing acc rev with
  | nil => simp [rawPrefixSumsRec]
  | cons x t ih =>
    simp only [List.foldl_cons, rawPrefixSumsRec]
    rw [ih (acc + x) (acc :: rev)]
    simp [List.append_assoc]

lemma rawPrefixSums_eq_rec (xs : List ℕ) : rawPrefixSums xs = rawPrefixSumsRec 0 xs := by
  unfold rawPrefixSums
  rw [vf_foldl_prefix]
  simp

lemma rawPrefixSums_polyTM : PolyTM (encList encNat) (encList encNat) rawPrefixSums := by
  let eU : Unit → List Bool := fun _ => []
  let S := ℕ × List ℕ
  let eS : S → List Bool := encProd encNat (encList encNat)
  let step : Unit × S × ℕ → S := fun t => (t.2.1.1 + t.2.2, t.2.1.1 :: t.2.1.2)
  have hstep : PolyTM (encProd eU (encProd eS encNat)) eS step := by
    have hacc : PolyTM (encProd eU (encProd eS encNat)) encNat (fun t => t.2.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hlist : PolyTM (encProd eU (encProd eS encNat)) (encList encNat) (fun t => t.2.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hx : PolyTM (encProd eU (encProd eS encNat)) encNat (fun t => t.2.2) :=
      PolyTM.snd_of PolyTM.snd
    exact PolyTM.pair (PolyTM.comp₂ hacc hx PolyTM.natAdd) (PolyTM.comp₂ hacc hlist (PolyTM.listCons encNat))
  have hfold := PolyTM.listFoldl splitEncNat hstep
    (Polynomial.C 6 * Polynomial.X * Polynomial.X + Polynomial.C 16 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      rcases s₀ with ⟨a₀, l₀⟩
      set N := (encProd eU (encProd eS (encList encNat)) (u, (a₀, l₀), l)).length
      have htake_len : (encList encNat (l.take k)).length ≤ (encList encNat l).length := by
        have h := encList_append_len encNat (l.take k) (l.drop k)
        rw [List.take_append_drop] at h
        have hge := encList_length_ge encNat (l.drop k)
        omega
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ (u, (a₀, l₀), l))
      have htake_l : (l.take k).length ≤ N := by
        have h1 := encList_length_ge encNat l
        simp only [List.length_take]; omega
      have ha0 : natBitLen a₀ ≤ N :=
        le_trans (natBitLen_le_encNat_length a₀)
          (le_trans (left_le_encProd_length encNat _ (a₀, l₀))
            (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ (u, (a₀, l₀), l))))
      have hl0 : (encList encNat l₀).length ≤ N :=
        le_trans (right_le_encProd_length encNat _ (a₀, l₀))
          (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length eU _ (u, (a₀, l₀), l)))
      have hgen : ∀ (xs : List ℕ) (a : ℕ) (acc : List ℕ),
          let r := xs.foldl (fun (s : ℕ × List ℕ) b => (s.1 + b, s.1 :: s.2)) (a, acc)
          natBitLen r.1 ≤ natBitLen a + (encList encNat xs).length + xs.length ∧
          (encList encNat r.2).length ≤ (encList encNat acc).length +
            xs.length * (2 * (natBitLen a + (encList encNat xs).length + xs.length) + 2) := by
        intro xs
        induction xs with
        | nil => intro a acc; simp
        | cons x t ih =>
          intro a acc
          simp only [List.foldl_cons, List.length_cons, encList, List.length_append]
          obtain ⟨h1, h2⟩ := ih (a + x) (a :: acc)
          have hx : natBitLen x ≤ (encNat x).length := natBitLen_le_encNat_length x
          have hax : natBitLen (a + x) ≤ natBitLen a + (encNat x).length + 1 :=
            le_trans (vf_natBitLen_add_le a x) (by omega)
          have ha_len : (encNat a).length ≤ 2 * natBitLen a + 1 := encNat_length_le a
          have hcons : (encList encNat (a :: acc)).length ≤
              (encList encNat acc).length + (2 * (natBitLen a + ((encNat x).length + (encList encNat t).length + 1) + (t.length + 1)) + 2) := by
            simp only [encList, List.length_cons, List.length_append]
            omega
          set M1 := 2 * (natBitLen (a + x) + (encList encNat t).length + t.length) + 2
          set M2 := 2 * (natBitLen a + ((encNat x).length + (encList encNat t).length + 1) + (t.length + 1)) + 2
          have hM : M1 ≤ M2 := by dsimp only [M1, M2]; omega
          have hmul1 : t.length * M1 ≤ t.length * M2 := Nat.mul_le_mul_left _ hM
          have hmul2 : (t.length + 1) * M2 = t.length * M2 + M2 := by ring
          exact ⟨by omega, by omega⟩
      have hfold_eq : (l.take k).foldl (fun s b => step (u, s, b)) (a₀, l₀) =
          (l.take k).foldl (fun (s : ℕ × List ℕ) b => (s.1 + b, s.1 :: s.2)) (a₀, l₀) := rfl
      rw [hfold_eq]
      obtain ⟨h1, h2⟩ := hgen (l.take k) a₀ l₀
      dsimp only [eS] at h1 h2 ⊢
      rw [encProd_length]
      have ha_end : (encNat ((l.take k).foldl (fun (s : ℕ × List ℕ) b => (s.1 + b, s.1 :: s.2)) (a₀, l₀)).1).length ≤
          6 * N + 1 := by
        have he := encNat_length_le ((l.take k).foldl (fun (s : ℕ × List ℕ) b => (s.1 + b, s.1 :: s.2)) (a₀, l₀)).1
        omega
      have hM : 2 * (natBitLen a₀ + (encList encNat (l.take k)).length + (l.take k).length) + 2 ≤ 6 * N + 2 := by
        omega
      have hmul : (l.take k).length * (2 * (natBitLen a₀ + (encList encNat (l.take k)).length + (l.take k).length) + 2) ≤
          N * (6 * N + 2) := Nat.mul_le_mul htake_l hM
      have h15 : N * (6 * N + 2) = 6 * (N * N) + 2 * N := by ring
      have h2_bd : (encList encNat ((l.take k).foldl (fun (s : ℕ × List ℕ) b => (s.1 + b, s.1 :: s.2)) (a₀, l₀)).2).length ≤
          N + (6 * (N * N) + 2 * N) := by
        rw [← h15]; omega
      have hrw : (6 * N) * N = 6 * (N * N) := by ring
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hprep : PolyTM (encList encNat) (encProd eU (encProd eS (encList encNat)))
      (fun l => ((), (0, []), l)) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.pair (PolyTM.const _ eS (0, [])) (PolyTM.id (encList encNat)))
  have h1 := PolyTM.comp hprep hfold
  have hres1 := PolyTM.snd_of h1
  have hres := PolyTM.comp hres1 (PolyTM.listReverse splitEncNat)
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawVarBlockSizesList (n numEdges triPairsLen refNumRows d W : ℕ) : List ℕ :=
  [ n,                                  -- 0: tau
    n * n,                              -- 1: parent
    n * n,                              -- 2: depth
    n * numEdges,                       -- 3: pEdge
    n * numEdges,                       -- 4: cEdge
    triPairsLen,                        -- 5: sideOwner
    triPairsLen * 3,                    -- 6: sideIdx
    5 * numEdges * numEdges * 3,        -- 7: signTable
    d * refNumRows,                     -- 8: selectI
    numEdges + 1,                       -- 9: cycLen
    numEdges * numEdges,                -- 10: cyc
    numEdges,                           -- 11: inCycPrefix
    numEdges * numEdges,                -- 12: expVar
    numEdges * numEdges,                -- 13: cycAdjVar
    n * W,                              -- 14: zRe
    n * W,                              -- 15: zIm
    n * W,                              -- 16: zMidRe
    n * W,                              -- 17: zMidIm
    n * n * W,                          -- 18: zProdRe
    n * n * W,                          -- 19: zProdIm
    (n + 1) * W,                        -- 20: prefNs
    (n + 1) * W,                        -- 21: suffNs
    n * W,                              -- 22: otherNs
    refNumRows * d * W,                 -- 23: A
    refNumRows * n * W,                 -- 24: B
    d * d * W,                          -- 25: AI
    d * n * W,                          -- 26: BI
    W,                                  -- 27: Delta
    d * d * W,                          -- 28: C
    d * n * W,                          -- 29: CB
    d * n * W,                          -- 30: X
    refNumRows * n * W,                 -- 31: DB
    refNumRows * n * W,                 -- 32: W
    n * (2 * (n - 1))                   -- 33: y
  ]

def rawTwoPows (w1Range : List ℕ) : List ℤ :=
  w1Range.map fun i => ((2 ^ min i w1Range.length : ℕ) : ℤ)

abbrev RawVFScalars1 := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev RawVFScalars2 := (ℕ × ℕ) × ((ℕ × ℕ) × (ℤ × ℤ))
abbrev RawVFTables1 := (List RawNormPoly × List RawIntEdge) × (List ℕ × List VFRawTriPair)
abbrev RawVFTables2 := List ℕ × (List ℕ × List ℤ)
abbrev RawVFRanges1 := (List ℕ × List ℕ) × (List ℕ × List ℕ)
abbrev RawVFRanges2 := (List ℕ × List ℕ) × (List ℕ × List ℕ)
abbrev RawVFRanges3 := (List ℕ × List ℕ) × List ℕ
abbrev RawVFParams :=
  (RawVFScalars1 × RawVFScalars2) × ((RawVFTables1 × RawVFTables2) × (RawVFRanges1 × (RawVFRanges2 × RawVFRanges3)))

def encRawVFScalars1 : RawVFScalars1 → List Bool :=
  encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encNat encNat))

lemma vf_natMul {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x * g x) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf hg PolyTM.natMul)

lemma vf_listCons {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {g : α → List β}
    (hf : PolyTM ea eb f) (hg : PolyTM ea (encList eb) g) :
    PolyTM ea (encList eb) (fun x => f x :: g x) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hf hg (PolyTM.listCons eb))

lemma rawVarBlockSizesList_polyTM :
    PolyTM (encProd encRawVFScalars1 encNat) (encList encNat)
      (fun q => rawVarBlockSizesList q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let E := encProd encRawVFScalars1 encNat
  have hsc : PolyTM E encRawVFScalars1 Prod.fst := PolyTM.fst
  have hn : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.1.1) := PolyTM.fst_of (PolyTM.fst_of hsc)
  have hm : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.1.2) := PolyTM.snd_of (PolyTM.fst_of hsc)
  have hp : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.2.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of hsc))
  have hrr : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of hsc))
  have hd : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of hsc))
  have hW : PolyTM E encNat Prod.snd := PolyTM.snd
  have hm2 := vf_natMul hm hm
  have hn2 := vf_natMul hn hn
  have hnm := vf_natMul hn hm
  have hnW := vf_natMul hn hW
  have hn2W := vf_natMul hn2 hW
  have hn1 : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.1.1 + 1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hn PolyTM.natSucc)
  have hn1W := vf_natMul hn1 hW
  have hrnW := vf_natMul (vf_natMul hrr hn) hW
  have hdnW := vf_natMul (vf_natMul hd hn) hW
  have hd2W := vf_natMul (vf_natMul hd hd) hW
  have hpred : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.1.1 - 1) :=
    PolyTM.of_eq (fun q => by simp [Nat.pred_eq_sub_one]) (PolyTM.comp hn PolyTM.natPred)
  have hT := vf_natMul (PolyTM.const E encNat 2) hpred
  have sz6 := vf_natMul hp (PolyTM.const E encNat 3)
  have sz7 := vf_natMul (vf_natMul (vf_natMul (PolyTM.const E encNat 5) hm) hm) (PolyTM.const E encNat 3)
  have sz8 := vf_natMul hd hrr
  have sz9 : PolyTM E encNat (fun (q : RawVFScalars1 × ℕ) => q.1.1.2 + 1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hm PolyTM.natSucc)
  have sz23 := vf_natMul (vf_natMul hrr hd) hW
  have sz33 := vf_natMul hn hT
  have l33 := vf_listCons sz33 (PolyTM.listNil E encNat)
  have l32 := vf_listCons hrnW l33
  have l31 := vf_listCons hrnW l32
  have l30 := vf_listCons hdnW l31
  have l29 := vf_listCons hdnW l30
  have l28 := vf_listCons hd2W l29
  have l27 := vf_listCons hW l28
  have l26 := vf_listCons hdnW l27
  have l25 := vf_listCons hd2W l26
  have l24 := vf_listCons hrnW l25
  have l23 := vf_listCons sz23 l24
  have l22 := vf_listCons hnW l23
  have l21 := vf_listCons hn1W l22
  have l20 := vf_listCons hn1W l21
  have l19 := vf_listCons hn2W l20
  have l18 := vf_listCons hn2W l19
  have l17 := vf_listCons hnW l18
  have l16 := vf_listCons hnW l17
  have l15 := vf_listCons hnW l16
  have l14 := vf_listCons hnW l15
  have l13 := vf_listCons hm2 l14
  have l12 := vf_listCons hm2 l13
  have l11 := vf_listCons hm l12
  have l10 := vf_listCons hm2 l11
  have l9 := vf_listCons sz9 l10
  have l8 := vf_listCons sz8 l9
  have l7 := vf_listCons sz7 l8
  have l6 := vf_listCons sz6 l7
  have l5 := vf_listCons hp l6
  have l4 := vf_listCons hnm l5
  have l3 := vf_listCons hnm l4
  have l2 := vf_listCons hn2 l3
  have l1 := vf_listCons hn2 l2
  have l0 := vf_listCons hn l1
  exact PolyTM.of_eq (fun _ => rfl) l0
def encRawVFScalars2 : RawVFScalars2 → List Bool :=
  encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encInt encInt))
def encRawVFTables1 : RawVFTables1 → List Bool :=
  encProd (encProd (encList encRawNormPoly) (encList encRawIntEdge)) (encProd (encList encNat) (encList encVFRawTriPair))
def encRawVFTables2 : RawVFTables2 → List Bool :=
  encProd (encList encNat) (encProd (encList encNat) (encList encInt))
def encRawVFRanges1 : RawVFRanges1 → List Bool :=
  encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))
def encRawVFRanges2 : RawVFRanges2 → List Bool := encRawVFRanges1
def encRawVFRanges3 : RawVFRanges3 → List Bool :=
  encProd (encProd (encList encNat) (encList encNat)) (encList encNat)
def encRawVFParams : RawVFParams → List Bool :=
  encProd (encProd encRawVFScalars1 encRawVFScalars2)
    (encProd (encProd encRawVFTables1 encRawVFTables2) (encProd encRawVFRanges1 (encProd encRawVFRanges2 encRawVFRanges3)))

-- Projections on RawVFParams
abbrev vfN (P : RawVFParams) : ℕ := P.1.1.1.1
abbrev vfM (P : RawVFParams) : ℕ := P.1.1.1.2
abbrev vfP (P : RawVFParams) : ℕ := P.1.1.2.1.1
abbrev vfPolyRows (P : RawVFParams) : ℕ := P.1.1.2.1.2
abbrev vfRefRows (P : RawVFParams) : ℕ := P.1.1.2.2.1
abbrev vfD (P : RawVFParams) : ℕ := P.1.1.2.2.2

abbrev vfW (P : RawVFParams) : ℕ := P.1.2.1.1
abbrev vfVarCount (P : RawVFParams) : ℕ := P.1.2.1.2
abbrev vfBoolCount (P : RawVFParams) : ℕ := P.1.2.2.1.1
abbrev vfT (P : RawVFParams) : ℕ := P.1.2.2.1.2
abbrev vfDetBnd (P : RawVFParams) : ℤ := P.1.2.2.2.1
abbrev vfTwoPowW (P : RawVFParams) : ℤ := P.1.2.2.2.2

abbrev vfPolys (P : RawVFParams) : List RawNormPoly := P.2.1.1.1.1
abbrev vfAllEdges (P : RawVFParams) : List RawIntEdge := P.2.1.1.1.2
abbrev vfEdgeOffs (P : RawVFParams) : List ℕ := P.2.1.1.2.1
abbrev vfTriPairs (P : RawVFParams) : List VFRawTriPair := P.2.1.1.2.2
abbrev vfBlockOffs (P : RawVFParams) : List ℕ := P.2.1.2.1
abbrev vfOwners (P : RawVFParams) : List ℕ := P.2.1.2.2.1
abbrev vfTwoPows (P : RawVFParams) : List ℤ := P.2.1.2.2.2

abbrev vfNRange (P : RawVFParams) : List ℕ := P.2.2.1.1.1
abbrev vfN1Range (P : RawVFParams) : List ℕ := P.2.2.1.1.2
abbrev vfERange (P : RawVFParams) : List ℕ := P.2.2.1.2.1
abbrev vfE1Range (P : RawVFParams) : List ℕ := P.2.2.1.2.2
abbrev vfPRange (P : RawVFParams) : List ℕ := P.2.2.2.1.1.1
abbrev vfDRange (P : RawVFParams) : List ℕ := P.2.2.2.1.1.2
abbrev vfRRange (P : RawVFParams) : List ℕ := P.2.2.2.1.2.1
abbrev vfW1Range (P : RawVFParams) : List ℕ := P.2.2.2.1.2.2
abbrev vfVarRange (P : RawVFParams) : List ℕ := P.2.2.2.2.1.1
abbrev vfBoolRange (P : RawVFParams) : List ℕ := P.2.2.2.2.1.2
abbrev vfTRange (P : RawVFParams) : List ℕ := P.2.2.2.2.2

-- PolyTM projections
lemma vfN_polyTM : PolyTM encRawVFParams encNat vfN := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
lemma vfM_polyTM : PolyTM encRawVFParams encNat vfM := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
lemma vfP_polyTM : PolyTM encRawVFParams encNat vfP := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
lemma vfPolyRows_polyTM : PolyTM encRawVFParams encNat vfPolyRows := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
lemma vfRefRows_polyTM : PolyTM encRawVFParams encNat vfRefRows := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
lemma vfD_polyTM : PolyTM encRawVFParams encNat vfD := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))

lemma vfW_polyTM : PolyTM encRawVFParams encNat vfW := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
lemma vfVarCount_polyTM : PolyTM encRawVFParams encNat vfVarCount := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
lemma vfBoolCount_polyTM : PolyTM encRawVFParams encNat vfBoolCount := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
lemma vfT_polyTM : PolyTM encRawVFParams encNat vfT := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
lemma vfDetBnd_polyTM : PolyTM encRawVFParams encInt vfDetBnd := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
lemma vfTwoPowW_polyTM : PolyTM encRawVFParams encInt vfTwoPowW := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))

lemma vfPolys_polyTM : PolyTM encRawVFParams (encList encRawNormPoly) vfPolys :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma vfAllEdges_polyTM : PolyTM encRawVFParams (encList encRawIntEdge) vfAllEdges :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma vfEdgeOffs_polyTM : PolyTM encRawVFParams (encList encNat) vfEdgeOffs :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma vfTriPairs_polyTM_field : PolyTM encRawVFParams (encList encVFRawTriPair) vfTriPairs :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma vfBlockOffs_polyTM : PolyTM encRawVFParams (encList encNat) vfBlockOffs :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
lemma vfOwners_polyTM : PolyTM encRawVFParams (encList encNat) vfOwners :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)))
lemma vfTwoPows_polyTM : PolyTM encRawVFParams (encList encInt) vfTwoPows :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)))

lemma vfNRange_polyTM : PolyTM encRawVFParams (encList encNat) vfNRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma vfN1Range_polyTM : PolyTM encRawVFParams (encList encNat) vfN1Range :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma vfERange_polyTM : PolyTM encRawVFParams (encList encNat) vfERange :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma vfE1Range_polyTM : PolyTM encRawVFParams (encList encNat) vfE1Range :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma vfPRange_polyTM : PolyTM encRawVFParams (encList encNat) vfPRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfDRange_polyTM : PolyTM encRawVFParams (encList encNat) vfDRange :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfRRange_polyTM : PolyTM encRawVFParams (encList encNat) vfRRange :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfW1Range_polyTM : PolyTM encRawVFParams (encList encNat) vfW1Range :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfVarRange_polyTM : PolyTM encRawVFParams (encList encNat) vfVarRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfBoolRange_polyTM : PolyTM encRawVFParams (encList encNat) vfBoolRange :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma vfTRange_polyTM : PolyTM encRawVFParams (encList encNat) vfTRange :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))

def buildRawVFParams (r : RawNormConn) : RawVFParams :=
  let polys := r.2
  let n := polys.length
  let nRange := List.range n
  let allEdges := vfAllEdgesList polys
  let numEdges := allEdges.length
  let triPairs := vfTriPairsList polys nRange
  let triPairsLen := triPairs.length
  let polyRows := 4 * (n - 1) + 3 * triPairsLen + 2
  let refRows := polyRows + 10 * numEdges ^ 2
  let d := 2 * n - 1
  let G := rawGeomBound polys
  let V := rawVertBound polys
  let B := 1 + 4 * ((4 * G ^ 2) ^ n) * G
  let bG := natBitLen G
  let bV := natBitLen V
  let bB := natBitLen B
  let bD := natBitLen d
  let W := 10 + (d + 2) * (bD + bB + 1) + (5 * n + 4) * (n * (bG + 1) + 1) + bG + bV
  let szs := rawVarBlockSizesList n numEdges triPairsLen refRows d W
  let blockOffs := rawPrefixSums szs
  let boolCount := blockOffs.getD 33 0
  let varCount := boolCount + szs.getD 33 0
  let T := 2 * (n - 1)
  let detBnd : ℤ := (((d * B) ^ d : ℕ) : ℤ)
  let twoPowW : ℤ := ((2 ^ (W - 1) : ℕ) : ℤ)
  let w1Range := List.range (W - 1)
  let twoPows := rawTwoPows w1Range
  let sc1 : RawVFScalars1 := ((n, numEdges), ((triPairsLen, polyRows), (refRows, d)))
  let sc2 : RawVFScalars2 := ((W, varCount), ((boolCount, T), (detBnd, twoPowW)))
  let tb1 : RawVFTables1 := ((polys, allEdges), (vfEdgeOffsets polys, triPairs))
  let tb2 : RawVFTables2 := (blockOffs, (rawOwnerTable polys, twoPows))
  let rg1 : RawVFRanges1 := ((nRange, List.range (n - 1)), (List.range numEdges, List.range (numEdges + 1)))
  let rg2 : RawVFRanges2 := ((List.range triPairsLen, List.range d), (List.range refRows, w1Range))
  let rg3 : RawVFRanges3 := ((List.range varCount, List.range boolCount), List.range T)
  ((sc1, sc2), ((tb1, tb2), (rg1, (rg2, rg3))))

lemma rawTwoPows_polyTM :
    PolyTM (encList encNat) (encList encInt) rawTwoPows := by
  let E := encProd (encList encNat) encNat
  have hfst : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
  have hsnd : PolyTM E encNat Prod.snd := PolyTM.snd
  have hlen := PolyTM.comp hfst (PolyTM.listLen splitEncNat)
  have hmin : PolyTM E encNat (fun p => min p.2 p.1.length) :=
    PolyTM.of_eq (fun p => by by_cases h : p.2 ≤ p.1.length <;> simp [h, Nat.min_def])
      (PolyTM.ite (PolyTM.comp₂ hsnd hlen PolyTM.natBle) hsnd hlen)
  have hpow := pow2_polyTM hmin Polynomial.X (fun p => by
    have h1 : min p.2 p.1.length ≤ p.1.length := Nat.min_le_right _ _
    have h2 := encList_length_ge encNat p.1
    have h3 : (encList encNat p.1).length ≤ (E p).length := left_le_encProd_length _ _ p
    simp only [Polynomial.eval_X]
    omega)
  have hmap := PolyTM.listMap splitEncNat (f := fun (l : List ℕ) (i : ℕ) => ((2 ^ min i l.length : ℕ) : ℤ))
    (PolyTM.comp hpow PolyTM.intOfNat)
  have hres1 := PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.id _)) hmap
  exact PolyTM.of_eq (fun _ => rfl) hres1

lemma rawVarCount_le_aux (n m p rr d W L rrB wB : ℕ)
    (hnL : n ≤ L) (hn_rr : n ≤ rrB + 1) (hm_le_rr : m ≤ rrB) (hpL : p ≤ rrB)
    (h10m : 10 * m ^ 2 ≤ rrB) (hrrL : rr ≤ rrB) (hdL : d ≤ 2 * L) (hd_rr : d ≤ rrB + 1)
    (hWL : W ≤ wB) :
    (rawPrefixSums (rawVarBlockSizesList n m p rr d W)).getD 33 0 +
      (rawVarBlockSizesList n m p rr d W).getD 33 0 ≤
      34 * ((rrB + 1) * (2 * L + 1) * (wB + 1) * 15 + 2 * L * L) := by
  set maxB := (rrB + 1) * (2 * L + 1) * (wB + 1) * 15 + 2 * L * L
  have hblock : ∀ a b c : ℕ, a ≤ rrB + 1 → b ≤ 2 * L + 1 → c ≤ wB + 1 →
      a * b * c ≤ maxB := by
    intro a b c ha hb hc
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have h2 : (rrB + 1) * (2 * L + 1) * (wB + 1) ≤ (rrB + 1) * (2 * L + 1) * (wB + 1) * 15 :=
      Nat.le_mul_of_pos_right _ (by decide)
    omega
  have hb0 : n ≤ maxB := by simpa only [mul_one] using hblock n 1 1 (by omega) (by omega) (by omega)
  have hb1 : n * n ≤ maxB := by simpa only [mul_one] using hblock n n 1 (by omega) (by omega) (by omega)
  have hb3 : n * m ≤ maxB := by
    rw [Nat.mul_comm n m]
    simpa only [mul_one] using hblock m n 1 (by omega) (by omega) (by omega)
  have hb5 : p ≤ maxB := by simpa only [mul_one] using hblock p 1 1 (by omega) (by omega) (by omega)
  have hb6 : p * 3 ≤ maxB := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (by omega : p ≤ rrB + 1) (by omega : 1 ≤ 2 * L + 1)) (by omega : 1 ≤ wB + 1)
    have h2 : p * 3 ≤ p * 15 := Nat.mul_le_mul_left p (by decide)
    have h3 : (rrB + 1) * 1 * 1 * 15 ≤ maxB := by
      have : (rrB + 1) * 1 * 1 ≤ (rrB + 1) * (2 * L + 1) * (wB + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      have := Nat.mul_le_mul_right 15 this
      omega
    have h4 : p * 15 ≤ (rrB + 1) * 1 * 1 * 15 := by
      simpa only [mul_one] using Nat.mul_le_mul_right 15 (by omega : p ≤ rrB + 1)
    omega
  have hb7 : 5 * m * m * 3 ≤ maxB := by
    have hm2 : m * m ≤ rrB := by
      have : m ^ 2 = m * m := sq m
      omega
    have h1 : 5 * m * m * 3 = m * m * 15 := by ring
    have h2 : m * m * 15 ≤ (rrB + 1) * (2 * L + 1) * (wB + 1) * 15 := by
      have ha : m * m ≤ (rrB + 1) * (2 * L + 1) * (wB + 1) := by
        have hpos : 1 ≤ (2 * L + 1) * (wB + 1) := by nlinarith
        have h' : m * m ≤ rrB * 1 := by omega
        have h'' : rrB * 1 ≤ (rrB + 1) * ((2 * L + 1) * (wB + 1)) := Nat.mul_le_mul (by omega) hpos
        nlinarith
      exact Nat.mul_le_mul_right 15 ha
    omega
  have hb8 : d * rr ≤ maxB := by
    have h1 : rr * d ≤ (rrB + 1) * (2 * L + 1) * (wB + 1) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : rr ≤ rrB + 1) (by omega : d ≤ 2 * L + 1)) (by omega : 1 ≤ wB + 1)
      simpa only [mul_one] using this
    have h2 := hblock rr d 1 (by omega) (by omega) (by omega)
    rw [mul_one] at h2
    rw [Nat.mul_comm d rr]; exact h2
  have hb9 : m + 1 ≤ maxB := by
    simpa only [mul_one] using hblock (m + 1) 1 1 (by omega) (by omega) (by omega)
  have hb11 : m ≤ maxB := by omega
  have hb10 : m * m ≤ maxB := by
    have : m * m ≤ 5 * m * m * 3 := by nlinarith
    omega
  have hb14 : n * W ≤ maxB := by
    simpa only [one_mul] using hblock 1 n W (by omega) (by omega) (by omega)
  have hb18 : n * n * W ≤ maxB := hblock n n W (by omega) (by omega) (by omega)
  have hb20 : (n + 1) * W ≤ maxB := by
    simpa only [one_mul] using hblock 1 (n + 1) W (by omega) (by omega) (by omega)
  have hb23 : rr * d * W ≤ maxB := hblock rr d W (by omega) (by omega) (by omega)
  have hb24 : rr * n * W ≤ maxB := hblock rr n W (by omega) (by omega) (by omega)
  have hb25 : d * d * W ≤ maxB := hblock d d W hd_rr (by omega) (by omega)
  have hb26 : d * n * W ≤ maxB := hblock d n W hd_rr (by omega) (by omega)
  have hb27 : W ≤ maxB := by
    simpa only [one_mul] using hblock 1 1 W (by omega) (by omega) (by omega)
  have hb33 : n * (2 * (n - 1)) ≤ maxB := by
    have h1 : n * (2 * (n - 1)) ≤ 2 * L * L := by
      have : 2 * (n - 1) ≤ 2 * L := by omega
      calc n * (2 * (n - 1)) ≤ L * (2 * L) := Nat.mul_le_mul hnL this
        _ = 2 * L * L := by ring
    omega
  have hMem : ∀ x ∈ rawVarBlockSizesList n m p rr d W, x ≤ maxB := by
    intro x hx
    simp only [rawVarBlockSizesList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> assumption
  have hSum : ∀ (acc : ℕ) (xs : List ℕ), (∀ x ∈ xs, x ≤ maxB) →
      ∀ i < xs.length, (rawPrefixSumsRec acc xs).getD i 0 + xs.getD i 0 ≤ acc + (i + 1) * maxB := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _ i hi; cases hi
    | cons y ys ih =>
      intro hy i hi
      cases i with
      | zero =>
        have := hy y (by simp)
        simp [rawPrefixSumsRec]
        omega
      | succ k =>
        have hk := ih (acc + y) (fun z hz => hy z (by simp [hz])) k (by simpa using hi)
        have := hy y (by simp)
        simp only [rawPrefixSumsRec, List.getD, List.getElem?_cons_succ] at hk ⊢
        have hm1 : (k + 1 + 1) * maxB = (k + 1) * maxB + maxB := by ring
        omega
  rw [rawPrefixSums_eq_rec]
  have h33 := hSum 0 (rawVarBlockSizesList n m p rr d W) hMem 33 (by simp [rawVarBlockSizesList])
  omega

lemma buildRawVFParams_polyTM : PolyTM encRawNormConn encRawVFParams buildRawVFParams := by
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) Prod.snd :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have hn : PolyTM encRawNormConn encNat (fun r => r.2.length) :=
    PolyTM.comp hpolys (PolyTM.listLen splitEncRawNormPoly)
  have hn_le : ∀ r : RawNormConn, r.2.length ≤ (encRawNormConn r).length := fun r => by
    have h1 := encList_length_ge encRawNormPoly r.2
    have h2 : (encList encRawNormPoly r.2).length ≤ (encRawNormConn r).length := by
      unfold encRawNormConn; rw [List.length_append]; omega
    omega
  have hnRange : PolyTM encRawNormConn (encList encNat) (fun r => List.range r.2.length) :=
    PolyTM.listRange hn Polynomial.X (fun r => by simpa using hn_le r)
  have hn1Range : PolyTM encRawNormConn (encList encNat) (fun r => List.range (r.2.length - 1)) :=
    PolyTM.listRange (PolyTM.comp hn PolyTM.natPred) Polynomial.X (fun r => by
      simp only [Polynomial.eval_X]; have := hn_le r; omega)
  have hallEdges : PolyTM encRawNormConn (encList encRawIntEdge) (fun r => vfAllEdgesList r.2) :=
    PolyTM.comp hpolys vfAllEdgesList_polyTM
  have hm : PolyTM encRawNormConn encNat (fun r => (vfAllEdgesList r.2).length) :=
    PolyTM.comp hallEdges (PolyTM.listLen splitEncRawIntEdge)
  have hm_le : ∀ r : RawNormConn, (vfAllEdgesList r.2).length ≤ (encRawNormConn r).length := fun r => by
    have h1 : (vfAllEdgesList r.2).length ≤ (encList encRawNormPoly r.2).length := by
      unfold vfAllEdgesList
      induction r.2 with
      | nil => simp
      | cons P t ih =>
        simp only [List.flatMap_cons, List.length_append, encList, List.length_cons]
        have hP : P.1.length ≤ (encRawNormPoly P).length := by
          have := encList_length_ge encRawIntEdge P.1
          unfold encRawNormPoly; rw [List.length_append]; omega
        omega
    have h2 : (encList encRawNormPoly r.2).length ≤ (encRawNormConn r).length := by
      unfold encRawNormConn; rw [List.length_append]; omega
    omega
  have heRange := PolyTM.listRange hm Polynomial.X (fun r => by simpa using hm_le r)
  have he1Range := PolyTM.listRange (PolyTM.comp hm PolyTM.natSucc) (Polynomial.X + Polynomial.C 1) (fun r => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Function.comp_apply, Nat.succ_eq_add_one]
    have := hm_le r; omega)
  have htriPairs1 := PolyTM.comp (PolyTM.pair hpolys hnRange) vfTriPairsList_polyTM
  have htriPairs : PolyTM encRawNormConn (encList encVFRawTriPair) (fun r => vfTriPairsList r.2 (List.range r.2.length)) :=
    PolyTM.of_eq (fun _ => rfl) htriPairs1
  have hp : PolyTM encRawNormConn encNat (fun r => (vfTriPairsList r.2 (List.range r.2.length)).length) :=
    PolyTM.comp htriPairs (PolyTM.listLen splitEncVFRawTriPair)
  obtain ⟨Qp, hQp⟩ := PolyTM.output_poly htriPairs
  have hp_le : ∀ r : RawNormConn, (vfTriPairsList r.2 (List.range r.2.length)).length ≤ Qp.eval (encRawNormConn r).length := fun r => by
    have h1 := encList_length_ge encVFRawTriPair (vfTriPairsList r.2 (List.range r.2.length))
    have h2 := hQp r
    omega
  have hpRange := PolyTM.listRange hp Qp hp_le
  have hpolyRows := PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 4) (PolyTM.comp hn PolyTM.natPred) PolyTM.natMul)
      (PolyTM.comp₂ (PolyTM.const _ encNat 3) hp PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hrefRows := PolyTM.comp₂ hpolyRows
    (PolyTM.comp₂ (PolyTM.const _ encNat 10) (PolyTM.comp₂ hm hm PolyTM.natMul) PolyTM.natMul) PolyTM.natAdd
  have hrefRows_le : ∀ r : RawNormConn,
      (4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2 +
        10 * (vfAllEdgesList r.2).length ^ 2) ≤
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Qp + Polynomial.C 2 +
        Polynomial.C 10 * Polynomial.X ^ 2).eval (encRawNormConn r).length := fun r => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := hn_le r; have h2 := hp_le r; have h3 := hm_le r
    have h3sq : (vfAllEdgesList r.2).length ^ 2 ≤ (encRawNormConn r).length ^ 2 := Nat.pow_le_pow_left h3 2
    omega
  have hrefRows' : PolyTM encRawNormConn encNat (fun r =>
      4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2 +
        10 * (vfAllEdgesList r.2).length ^ 2) :=
    PolyTM.of_eq (fun r => by
      dsimp only [Function.comp_apply, Nat.pred_eq_sub_one]
      ring) hrefRows
  have hrRange := PolyTM.listRange hrefRows' _ hrefRows_le
  have hd : PolyTM encRawNormConn encNat (fun r => 2 * r.2.length - 1) :=
    PolyTM.comp (PolyTM.comp₂ (PolyTM.const _ encNat 2) hn PolyTM.natMul) PolyTM.natPred
  have hd_le : ∀ r : RawNormConn, 2 * r.2.length - 1 ≤ (Polynomial.C 2 * Polynomial.X).eval (encRawNormConn r).length := by
    intro r; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; have := hn_le r; omega
  have hdRange := PolyTM.listRange hd (Polynomial.C 2 * Polynomial.X) hd_le
  have hG := PolyTM.comp hpolys rawGeomBound_polyTM
  have hV := PolyTM.comp hpolys rawVertBound_polyTM
  have h4G2 := PolyTM.comp₂ (PolyTM.const _ encNat 4) (PolyTM.comp₂ hG hG PolyTM.natMul) PolyTM.natMul
  have h4G2n : PolyTM encRawNormConn encNat (fun r => (4 * rawGeomBound r.2 ^ 2) ^ r.2.length) :=
    PolyTM.of_eq (fun r => by simp [sq]) (PolyTM.natPow_on h4G2 hn Polynomial.X (fun r => by simpa using hn_le r))
  have hB : PolyTM encRawNormConn encNat (fun r => 1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2) :=
    PolyTM.comp₂ (PolyTM.const _ encNat 1)
      (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 4) h4G2n PolyTM.natMul) hG PolyTM.natMul) PolyTM.natAdd
  have hbG := PolyTM.comp hG PolyTM.natBitLen
  have hbV := PolyTM.comp hV PolyTM.natBitLen
  have hbB := PolyTM.comp hB PolyTM.natBitLen
  have hbD := PolyTM.comp hd PolyTM.natBitLen
  obtain ⟨Qg, hQg⟩ := PolyTM.output_poly hG
  obtain ⟨Qv, hQv⟩ := PolyTM.output_poly hV
  obtain ⟨Qb, hQb⟩ := PolyTM.output_poly hB
  have hbG_le : ∀ r, natBitLen (rawGeomBound r.2) ≤ Qg.eval (encRawNormConn r).length := fun r =>
    le_trans (natBitLen_le_encNat_length _) (hQg r)
  have hbV_le : ∀ r, natBitLen (rawVertBound r.2) ≤ Qv.eval (encRawNormConn r).length := fun r =>
    le_trans (natBitLen_le_encNat_length _) (hQv r)
  have hbB_le : ∀ r, natBitLen (1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2) ≤
      Qb.eval (encRawNormConn r).length := fun r =>
    le_trans (natBitLen_le_encNat_length _) (hQb r)
  have hbD_le : ∀ r, natBitLen (2 * r.2.length - 1) ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval (encRawNormConn r).length := by
    intro r
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := hn_le r
    unfold natBitLen; have := Nat.log_le_self 2 (2 * r.2.length - 1); omega
  have hW : PolyTM encRawNormConn encNat (fun r =>
      let n := r.2.length
      let d := 2 * n - 1
      let G := rawGeomBound r.2
      let V := rawVertBound r.2
      let B := 1 + 4 * ((4 * G ^ 2) ^ n) * G
      10 + (d + 2) * (natBitLen d + natBitLen B + 1) +
        (5 * n + 4) * (n * (natBitLen G + 1) + 1) + natBitLen G + natBitLen V) :=
    PolyTM.comp₂
      (PolyTM.comp₂
        (PolyTM.comp₂
          (PolyTM.comp₂ (PolyTM.const _ encNat 10)
            (PolyTM.comp₂ (PolyTM.comp₂ hd (PolyTM.const _ encNat 2) PolyTM.natAdd)
              (PolyTM.comp₂ (PolyTM.comp₂ hbD hbB PolyTM.natAdd) (PolyTM.const _ encNat 1) PolyTM.natAdd)
              PolyTM.natMul)
            PolyTM.natAdd)
          (PolyTM.comp₂
            (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 5) hn PolyTM.natMul) (PolyTM.const _ encNat 4) PolyTM.natAdd)
            (PolyTM.comp₂ (PolyTM.comp₂ hn (PolyTM.comp₂ hbG (PolyTM.const _ encNat 1) PolyTM.natAdd) PolyTM.natMul)
              (PolyTM.const _ encNat 1) PolyTM.natAdd)
            PolyTM.natMul)
          PolyTM.natAdd)
        hbG PolyTM.natAdd)
      hbV PolyTM.natAdd
  let PW : Polynomial ℕ :=
    Polynomial.C 10 +
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) * ((Polynomial.C 2 * Polynomial.X + Polynomial.C 1) + Qb + Polynomial.C 1) +
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 4) * (Polynomial.X * (Qg + Polynomial.C 1) + Polynomial.C 1) +
      Qg + Qv
  have hW_le : ∀ r : RawNormConn,
      (let n := r.2.length
       let d := 2 * n - 1
       let G := rawGeomBound r.2
       let V := rawVertBound r.2
       let B := 1 + 4 * ((4 * G ^ 2) ^ n) * G
       10 + (d + 2) * (natBitLen d + natBitLen B + 1) +
         (5 * n + 4) * (n * (natBitLen G + 1) + 1) + natBitLen G + natBitLen V) ≤
      PW.eval (encRawNormConn r).length := by
    intro r
    dsimp only
    have h1 := hn_le r; have h2 := hd_le r; have h3 := hbD_le r
    have h4 := hbB_le r; have h5 := hbG_le r; have h6 := hbV_le r
    set L := (encRawNormConn r).length
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3
    change natBitLen (rawGeomBound r.2) ≤ Qg.eval L at h5
    change natBitLen (rawVertBound r.2) ≤ Qv.eval L at h6
    change natBitLen (1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2) ≤ Qb.eval L at h4
    change r.2.length ≤ L at h1
    change 2 * r.2.length - 1 ≤ 2 * L at h2
    change natBitLen (2 * r.2.length - 1) ≤ 2 * L + 1 at h3
    have hm1 : (2 * r.2.length - 1 + 2) * (natBitLen (2 * r.2.length - 1) +
        natBitLen (1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2) + 1) ≤
        (2 * L + 2) * (2 * L + 1 + Qb.eval L + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm2 : r.2.length * (natBitLen (rawGeomBound r.2) + 1) + 1 ≤ L * (Qg.eval L + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul h1 (by omega)) 1
    have hm3 : (5 * r.2.length + 4) * (r.2.length * (natBitLen (rawGeomBound r.2) + 1) + 1) ≤
        (5 * L + 4) * (L * (Qg.eval L + 1) + 1) :=
      Nat.mul_le_mul (by omega) hm2
    simp only [PW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hw1Range := PolyTM.listRange (PolyTM.comp hW PolyTM.natPred) PW (fun r => by
    have := hW_le r
    simp only [Function.comp_apply, Nat.pred_eq_sub_one]
    exact le_trans (Nat.sub_le _ 1) this)
  have hpowW := pow2_polyTM (PolyTM.comp hW PolyTM.natPred) PW (fun r => by
    have := hW_le r
    dsimp only [Function.comp_apply, Nat.pred_eq_sub_one]
    exact le_trans (Nat.sub_le _ 1) this)
  have htwoPowW : PolyTM encRawNormConn encInt (fun r =>
      ((2 ^ ((10 + ((2 * r.2.length - 1) + 2) * (natBitLen (2 * r.2.length - 1) +
        natBitLen (1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2) + 1) +
        (5 * r.2.length + 4) * (r.2.length * (natBitLen (rawGeomBound r.2) + 1) + 1) +
        natBitLen (rawGeomBound r.2) + natBitLen (rawVertBound r.2)) - 1) : ℕ) : ℤ)) :=
    PolyTM.comp hpowW PolyTM.intOfNat
  have htwoPows := PolyTM.comp hw1Range rawTwoPows_polyTM
  have hdetBnd : PolyTM encRawNormConn encInt (fun r =>
      ((((2 * r.2.length - 1) * (1 + 4 * ((4 * rawGeomBound r.2 ^ 2) ^ r.2.length) * rawGeomBound r.2)) ^
        (2 * r.2.length - 1) : ℕ) : ℤ)) :=
    PolyTM.comp (PolyTM.natPow_on (PolyTM.comp₂ hd hB PolyTM.natMul) hd (Polynomial.C 2 * Polynomial.X) hd_le)
      PolyTM.intOfNat
  have hT : PolyTM encRawNormConn encNat (fun r => 2 * (r.2.length - 1)) :=
    PolyTM.comp₂ (PolyTM.const _ encNat 2) (PolyTM.comp hn PolyTM.natPred) PolyTM.natMul
  have hT_le : ∀ r : RawNormConn, 2 * (r.2.length - 1) ≤ (Polynomial.C 2 * Polynomial.X).eval (encRawNormConn r).length := by
    intro r; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; have := hn_le r; omega
  have htRange := PolyTM.listRange hT (Polynomial.C 2 * Polynomial.X) hT_le
  have hpolyRows' : PolyTM encRawNormConn encNat (fun r =>
      4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2) :=
    PolyTM.of_eq (fun _ => rfl) hpolyRows
  have hsc1 : PolyTM encRawNormConn encRawVFScalars1 (fun r => (buildRawVFParams r).1.1) :=
    PolyTM.pair (PolyTM.pair hn hm) (PolyTM.pair (PolyTM.pair hp hpolyRows') (PolyTM.pair hrefRows' hd))
  have hszs1 := PolyTM.comp (PolyTM.pair hsc1 hW) rawVarBlockSizesList_polyTM
  have hszs : PolyTM encRawNormConn (encList encNat) (fun r =>
      let polys := r.2; let n := polys.length; let numEdges := (vfAllEdgesList polys).length
      let triPairsLen := (vfTriPairsList polys (List.range n)).length
      let polyRows := 4 * (n - 1) + 3 * triPairsLen + 2
      let refRows := polyRows + 10 * numEdges ^ 2; let d := 2 * n - 1
      let G := rawGeomBound polys; let V := rawVertBound polys
      let B := 1 + 4 * ((4 * G ^ 2) ^ n) * G
      let W := 10 + (d + 2) * (natBitLen d + natBitLen B + 1) +
        (5 * n + 4) * (n * (natBitLen G + 1) + 1) + natBitLen G + natBitLen V
      rawVarBlockSizesList n numEdges triPairsLen refRows d W) :=
    PolyTM.of_eq (fun r => by
      dsimp only [Function.comp_apply, buildRawVFParams]) hszs1
  have hblockOffs := PolyTM.comp hszs rawPrefixSums_polyTM
  have hboolCount := PolyTM.comp₂ hblockOffs (PolyTM.const _ encNat 33) (PolyTM.listGetD splitEncNat 0)
  have hsz33 := PolyTM.comp₂ hszs (PolyTM.const _ encNat 33) (PolyTM.listGetD splitEncNat 0)
  have hvarCount := PolyTM.comp₂ hboolCount hsz33 PolyTM.natAdd
  let PRR : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Qp + Polynomial.C 2 + Polynomial.C 10 * Polynomial.X ^ 2
  let PMaxBlock : Polynomial ℕ :=
    (PRR + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) * (PW + Polynomial.C 1) * (Polynomial.C 15) +
    Polynomial.C 2 * Polynomial.X * Polynomial.X
  let Pvc : Polynomial ℕ := Polynomial.C 34 * PMaxBlock
  have hvc_le : ∀ r : RawNormConn,
      (buildRawVFParams r).1.2.1.2 ≤ Pvc.eval (encRawNormConn r).length := fun r => by
    have hrr : 4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2 +
        10 * (vfAllEdgesList r.2).length ^ 2 ≤ PRR.eval (encRawNormConn r).length := hrefRows_le r
    have hW := hW_le r
    have hn := hn_le r
    have hm := hm_le r
    have hp := hp_le r
    dsimp only [PRR] at hrr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hrr
    have h10m : 10 * (vfAllEdgesList r.2).length ^ 2 ≤ PRR.eval (encRawNormConn r).length := by
      dsimp only [PRR]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega
    have hm_rr : (vfAllEdgesList r.2).length ≤ PRR.eval (encRawNormConn r).length := by
      have : (vfAllEdgesList r.2).length ≤ (vfAllEdgesList r.2).length ^ 2 := Nat.le_self_pow (by decide) _
      dsimp only [PRR]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega
    have hp_rr : (vfTriPairsList r.2 (List.range r.2.length)).length ≤ PRR.eval (encRawNormConn r).length := by
      dsimp only [PRR]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega
    have hd_rr : 2 * r.2.length - 1 ≤ PRR.eval (encRawNormConn r).length + 1 := by
      dsimp only [PRR]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hrr' : 4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2 +
        10 * (vfAllEdgesList r.2).length ^ 2 ≤ PRR.eval (encRawNormConn r).length := hrefRows_le r
    have hn_rr : r.2.length ≤ PRR.eval (encRawNormConn r).length + 1 := by
      dsimp only [PRR]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have haux := rawVarCount_le_aux r.2.length (vfAllEdgesList r.2).length
      (vfTriPairsList r.2 (List.range r.2.length)).length
      (4 * (r.2.length - 1) + 3 * (vfTriPairsList r.2 (List.range r.2.length)).length + 2 +
        10 * (vfAllEdgesList r.2).length ^ 2)
      (2 * r.2.length - 1) _ (encRawNormConn r).length
      (PRR.eval (encRawNormConn r).length) (PW.eval (encRawNormConn r).length)
      hn hn_rr hm_rr hp_rr h10m hrr' (by omega) hd_rr hW
    simp only [Pvc, PMaxBlock, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [buildRawVFParams]
    exact haux
  have hvarCount' : PolyTM encRawNormConn encNat (fun r => (buildRawVFParams r).1.2.1.2) :=
    PolyTM.of_eq (fun _ => rfl) hvarCount
  have hboolCount' : PolyTM encRawNormConn encNat (fun r => (buildRawVFParams r).1.2.2.1.1) :=
    PolyTM.of_eq (fun _ => rfl) hboolCount
  have hvarRange := PolyTM.listRange hvarCount' Pvc hvc_le
  have hboolRange := PolyTM.listRange hboolCount' Pvc (fun r => by
    have h1 := hvc_le r
    have h2 : (buildRawVFParams r).1.2.2.1.1 ≤ (buildRawVFParams r).1.2.1.2 := by
      dsimp only [buildRawVFParams]
      omega
    exact le_trans h2 h1)
  have hsc2 : PolyTM encRawNormConn encRawVFScalars2 (fun r => (buildRawVFParams r).1.2) :=
    PolyTM.pair (PolyTM.pair hW hvarCount') (PolyTM.pair (PolyTM.pair hboolCount' hT) (PolyTM.pair hdetBnd htwoPowW))
  have hedOffs1 := PolyTM.comp hpolys vfEdgeOffsets_polyTM
  have hedOffs : PolyTM encRawNormConn (encList encNat) (fun r => vfEdgeOffsets r.2) :=
    PolyTM.of_eq (fun _ => rfl) hedOffs1
  have hownTbl1 := PolyTM.comp hpolys rawOwnerTable_polyTM
  have hownTbl : PolyTM encRawNormConn (encList encNat) (fun r => rawOwnerTable r.2) :=
    PolyTM.of_eq (fun _ => rfl) hownTbl1
  have htb1 : PolyTM encRawNormConn encRawVFTables1 (fun r => (buildRawVFParams r).2.1.1) :=
    PolyTM.pair (PolyTM.pair hpolys hallEdges) (PolyTM.pair hedOffs htriPairs)
  have htb2 : PolyTM encRawNormConn encRawVFTables2 (fun r => (buildRawVFParams r).2.1.2) :=
    PolyTM.pair hblockOffs (PolyTM.pair hownTbl htwoPows)
  have hrg1 : PolyTM encRawNormConn encRawVFRanges1 (fun r => (buildRawVFParams r).2.2.1) :=
    PolyTM.pair (PolyTM.pair hnRange hn1Range) (PolyTM.pair heRange he1Range)
  have hrg2 : PolyTM encRawNormConn encRawVFRanges2 (fun r => (buildRawVFParams r).2.2.2.1) :=
    PolyTM.pair (PolyTM.pair hpRange hdRange) (PolyTM.pair hrRange hw1Range)
  have hrg3 : PolyTM encRawNormConn encRawVFRanges3 (fun r => (buildRawVFParams r).2.2.2.2) :=
    PolyTM.pair (PolyTM.pair hvarRange hboolRange) htRange
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.pair hsc1 hsc2) (PolyTM.pair (PolyTM.pair htb1 htb2) (PolyTM.pair hrg1 (PolyTM.pair hrg2 hrg3))))

end RawParamsBundle

/-! ## Section 3: Variable Accessors, Slot & Row Formula Helpers -/

section SlotAndRowHelpers

def vfOff (b : ℕ) (P : RawVFParams) : ℕ := (vfBlockOffs P).getD b 0

lemma vfOff_polyTM (b : ℕ) : PolyTM encRawVFParams encNat (vfOff b) := by
  have h := PolyTM.comp₂ vfBlockOffs_polyTM (PolyTM.const _ encNat b) (PolyTM.listGetD splitEncNat 0)
  exact PolyTM.of_eq (fun _ => rfl) h

def rawTauVar (P : RawVFParams) (i : ℕ) : ℕ := vfOff 0 P + i
def rawParentVar (P : RawVFParams) (j p : ℕ) : ℕ := vfOff 1 P + (j * vfN P + p)
def rawDepthVar (P : RawVFParams) (j d : ℕ) : ℕ := vfOff 2 P + (j * vfN P + d)
def rawPEdgeVar (P : RawVFParams) (j α : ℕ) : ℕ := vfOff 3 P + (j * vfM P + α)
def rawCEdgeVar (P : RawVFParams) (j α : ℕ) : ℕ := vfOff 4 P + (j * vfM P + α)
def rawSideOwnerVar (P : RawVFParams) (pIdx : ℕ) : ℕ := vfOff 5 P + pIdx
def rawSideIdxVar (P : RawVFParams) (pIdx s : ℕ) : ℕ := vfOff 6 P + (pIdx * 3 + s)
def rawSignVar (P : RawVFParams) (tag α β s : ℕ) : ℕ :=
  vfOff 7 P + (((tag * vfM P + α) * vfM P + β) * 3 + s)
def rawSelectIVar (P : RawVFParams) (k r : ℕ) : ℕ := vfOff 8 P + (k * vfRefRows P + r)
def rawCycLenVar (P : RawVFParams) (ℓ : ℕ) : ℕ := vfOff 9 P + ℓ
def rawCycVar (P : RawVFParams) (k α : ℕ) : ℕ := vfOff 10 P + (k * vfM P + α)
def rawInCycPrefixVar (P : RawVFParams) (k : ℕ) : ℕ := vfOff 11 P + k
def rawExpVar (P : RawVFParams) (α δ : ℕ) : ℕ := vfOff 12 P + (α * vfM P + δ)
def rawCycAdjVar (P : RawVFParams) (γ₁ γ₂ : ℕ) : ℕ := vfOff 13 P + (γ₁ * vfM P + γ₂)

def rawZReBase (P : RawVFParams) (j : ℕ) : ℕ := vfOff 14 P + j * vfW P
def rawZImBase (P : RawVFParams) (j : ℕ) : ℕ := vfOff 15 P + j * vfW P
def rawZMidReBase (P : RawVFParams) (j : ℕ) : ℕ := vfOff 16 P + j * vfW P
def rawZMidImBase (P : RawVFParams) (j : ℕ) : ℕ := vfOff 17 P + j * vfW P
def rawZProdReBase (P : RawVFParams) (i j : ℕ) : ℕ := vfOff 18 P + (i * vfN P + j) * vfW P
def rawZProdImBase (P : RawVFParams) (i j : ℕ) : ℕ := vfOff 19 P + (i * vfN P + j) * vfW P
def rawPrefNsBase (P : RawVFParams) (k : ℕ) : ℕ := vfOff 20 P + k * vfW P
def rawSuffNsBase (P : RawVFParams) (k : ℕ) : ℕ := vfOff 21 P + k * vfW P
def rawOtherNsBase (P : RawVFParams) (m : ℕ) : ℕ := vfOff 22 P + m * vfW P
def rawABase (P : RawVFParams) (r k : ℕ) : ℕ := vfOff 23 P + (r * vfD P + k) * vfW P
def rawBBase (P : RawVFParams) (r m : ℕ) : ℕ := vfOff 24 P + (r * vfN P + m) * vfW P
def rawAIBase (P : RawVFParams) (k l : ℕ) : ℕ := vfOff 25 P + (k * vfD P + l) * vfW P
def rawBIBase (P : RawVFParams) (k m : ℕ) : ℕ := vfOff 26 P + (k * vfN P + m) * vfW P
def rawDeltaBase (P : RawVFParams) : ℕ := vfOff 27 P
def rawCBase (P : RawVFParams) (k l : ℕ) : ℕ := vfOff 28 P + (k * vfD P + l) * vfW P
def rawCBBase (P : RawVFParams) (k m : ℕ) : ℕ := vfOff 29 P + (k * vfN P + m) * vfW P
def rawXBase (P : RawVFParams) (k m : ℕ) : ℕ := vfOff 30 P + (k * vfN P + m) * vfW P
def rawDBBase (P : RawVFParams) (r m : ℕ) : ℕ := vfOff 31 P + (r * vfN P + m) * vfW P
def rawWBase (P : RawVFParams) (r m : ℕ) : ℕ := vfOff 32 P + (r * vfN P + m) * vfW P
def rawYVar (P : RawVFParams) (m t : ℕ) : ℕ := vfOff 33 P + (m * vfT P + t)

-- Generic PolyTM builders for 1-arg, 2-arg, 4-arg index formulas
lemma vfOff_add1_polyTM (b : ℕ) :
    PolyTM (encProd encRawVFParams encNat) encNat (fun q => vfOff b q.1 + q.2) :=
  PolyTM.comp₂ (PolyTM.comp PolyTM.fst (vfOff_polyTM b)) PolyTM.snd PolyTM.natAdd

lemma vfOff_add1_mul_polyTM (b : ℕ) {stride : RawVFParams → ℕ}
    (hs : PolyTM encRawVFParams encNat stride) :
    PolyTM (encProd encRawVFParams encNat) encNat (fun q => vfOff b q.1 + q.2 * stride q.1) :=
  PolyTM.comp₂ (PolyTM.comp PolyTM.fst (vfOff_polyTM b))
    (PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst hs) PolyTM.natMul) PolyTM.natAdd

lemma vfOff_add2_polyTM (b : ℕ) {stride : RawVFParams → ℕ}
    (hs : PolyTM encRawVFParams encNat stride) :
    PolyTM (encProd encRawVFParams (encProd encNat encNat)) encNat
      (fun q => vfOff b q.1 + (q.2.1 * stride q.1 + q.2.2)) :=
  PolyTM.comp₂ (PolyTM.comp PolyTM.fst (vfOff_polyTM b))
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp PolyTM.fst hs) PolyTM.natMul)
      (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd)
    PolyTM.natAdd

lemma vfOff_add2_mulW_polyTM (b : ℕ) {stride : RawVFParams → ℕ}
    (hs : PolyTM encRawVFParams encNat stride) :
    PolyTM (encProd encRawVFParams (encProd encNat encNat)) encNat
      (fun q => vfOff b q.1 + (q.2.1 * stride q.1 + q.2.2) * vfW q.1) :=
  PolyTM.comp₂ (PolyTM.comp PolyTM.fst (vfOff_polyTM b))
    (PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp PolyTM.fst hs) PolyTM.natMul)
        (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd)
      (PolyTM.comp PolyTM.fst vfW_polyTM) PolyTM.natMul)
    PolyTM.natAdd

lemma rawSignVar_polyTM :
    PolyTM (encProd encRawVFParams (encProd (encProd encNat encNat) (encProd encNat encNat))) encNat
      (fun q => rawSignVar q.1 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd (encProd encNat encNat) (encProd encNat encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hM := PolyTM.comp hP vfM_polyTM
  have htag : PolyTM E encNat (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hα : PolyTM E encNat (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hβ : PolyTM E encNat (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hs : PolyTM E encNat (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hi1 := PolyTM.comp₂ (PolyTM.comp₂ htag hM PolyTM.natMul) hα PolyTM.natAdd
  have hi2 := PolyTM.comp₂ (PolyTM.comp₂ hi1 hM PolyTM.natMul) hβ PolyTM.natAdd
  have hi3 := PolyTM.comp₂ (PolyTM.comp₂ hi2 (PolyTM.const E encNat 3) PolyTM.natMul) hs PolyTM.natAdd
  exact PolyTM.comp₂ (PolyTM.comp hP (vfOff_polyTM 7)) hi3 PolyTM.natAdd

def rawTwoIntPolyP (P : RawVFParams) (slotBase : ℕ) : List RawMonomial :=
  ((vfW1Range P).map fun i => rawSmLinearR (vfVarRange P) ((vfTwoPows P).getD i 0) (slotBase + i)) ++
  [ rawSmLinearR (vfVarRange P) (-(vfTwoPowW P)) (slotBase + (vfW P - 1)),
    rawSmConstR (vfVarRange P) (-1) ]

lemma rawTwoIntPolyP_polyTM :
    PolyTM (encProd encRawVFParams encNat) (encList encRawMonomial)
      (fun q => rawTwoIntPolyP q.1 q.2) := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hBase : PolyTM E encNat Prod.snd := PolyTM.snd
  have hstep : PolyTM (encProd E encNat) encRawMonomial (fun t =>
      rawSmLinearR (vfVarRange t.1.1) ((vfTwoPows t.1.1).getD t.2 0) (t.1.2 + t.2)) := by
    let E2 := encProd E encNat
    have hE2_fst : PolyTM E2 E Prod.fst := PolyTM.fst
    have hE2_snd : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hP2 : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.comp hE2_fst hP
    have hvr := PolyTM.comp hP2 vfVarRange_polyTM
    have hc := PolyTM.comp₂ (PolyTM.comp hP2 vfTwoPows_polyTM) hE2_snd (PolyTM.listGetD splitEncInt 0)
    have hv := PolyTM.comp₂ (PolyTM.comp hE2_fst hBase) hE2_snd PolyTM.natAdd
    exact PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hc hv)) rawSmLinearR_polyTM
  have hmap := PolyTM.comp₂ (PolyTM.id E) (PolyTM.comp hP vfW1Range_polyTM)
    (PolyTM.listMap (f := fun (q : RawVFParams × ℕ) i =>
      rawSmLinearR (vfVarRange q.1) ((vfTwoPows q.1).getD i 0) (q.2 + i)) splitEncNat hstep)
  have hvr := PolyTM.comp hP vfVarRange_polyTM
  have hmsbC := PolyTM.comp (PolyTM.comp hP vfTwoPowW_polyTM) PolyTM.intNeg
  have hmsbV := PolyTM.comp₂ hBase (PolyTM.comp (PolyTM.comp hP vfW_polyTM) PolyTM.natPred) PolyTM.natAdd
  have hmsb := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hmsbC hmsbV)) rawSmLinearR_polyTM
  have hconst := PolyTM.comp (PolyTM.pair hvr (PolyTM.const E encInt (-1))) rawSmConstR_polyTM
  have htail := PolyTM.comp₂ hmsb
    (PolyTM.comp₂ hconst (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
    (PolyTM.listCons encRawMonomial)
  have hres := PolyTM.comp₂ hmap htail (PolyTM.listAppend encRawMonomial)
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawSlotLinEqP (P : RawVFParams) (lhsBase : ℕ) (terms : List (ℤ × ℕ)) (c0 : ℤ) : List Bool :=
  let rhs : List RawMonomial :=
    rawPolySum (terms.map fun (c, s) => rawPolyScale c (rawTwoIntPolyP P s)) ++
    [rawSmConstR (vfVarRange P) (2 * c0)]
  rawAtomEqZeroBits (rawPolySub (rawTwoIntPolyP P lhsBase) rhs)

lemma rawSlotLinEqP_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat (encProd (encList (encProd encInt encNat)) encInt))) encBits
      (fun q => rawSlotLinEqP q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd encNat (encProd (encList (encProd encInt encNat)) encInt))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hlhsBase : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hterms : PolyTM E (encList (encProd encInt encNat)) (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hc0 : PolyTM E encInt (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hlhs := PolyTM.comp (PolyTM.pair hP hlhsBase) rawTwoIntPolyP_polyTM
  have htstep : PolyTM (encProd encRawVFParams (encProd encInt encNat)) (encList encRawMonomial)
      (fun t => rawPolyScale t.2.1 (rawTwoIntPolyP t.1 t.2.2)) := by
    let ET := encProd encRawVFParams (encProd encInt encNat)
    have htP : PolyTM ET encRawVFParams Prod.fst := PolyTM.fst
    have htsnd : PolyTM ET (encProd encInt encNat) Prod.snd := PolyTM.snd
    have h := PolyTM.comp (PolyTM.pair (PolyTM.fst_of htsnd)
      (PolyTM.comp (PolyTM.pair htP (PolyTM.snd_of htsnd)) rawTwoIntPolyP_polyTM)) rawPolyScale_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hts := PolyTM.comp₂ hP hterms
    (PolyTM.listMap (f := fun P (p : ℤ × ℕ) => rawPolyScale p.1 (rawTwoIntPolyP P p.2))
      (HasPolySplitter.prod splitEncNat) htstep)
  have hsum := PolyTM.comp hts rawPolySum_polyTM
  have hconst := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
    (PolyTM.comp₂ (PolyTM.const E encInt 2) hc0 PolyTM.intMul)) rawSmConstR_polyTM
  have hrhs := PolyTM.comp₂ hsum
    (PolyTM.comp₂ hconst (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
    (PolyTM.listAppend encRawMonomial)
  have hres := PolyTM.comp (PolyTM.comp (PolyTM.pair hlhs hrhs) rawPolySub_polyTM) rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawIntMulEqP (P : RawVFParams) (aBase bBase cBase : ℕ) : List Bool :=
  rawAtomEqZeroBits (rawPolySub
    (rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P aBase) (rawTwoIntPolyP P bBase))
    (rawPolyScale 2 (rawTwoIntPolyP P cBase)))

lemma rawIntMulEqP_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat (encProd encNat encNat))) encBits
      (fun q => rawIntMulEqP q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd encNat (encProd encNat encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have ha := PolyTM.comp (PolyTM.pair hP (PolyTM.fst_of PolyTM.snd)) rawTwoIntPolyP_polyTM
  have hb := PolyTM.comp (PolyTM.pair hP (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))) rawTwoIntPolyP_polyTM
  have hc := PolyTM.comp (PolyTM.pair hP (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))) rawTwoIntPolyP_polyTM
  have hmul := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM) (PolyTM.pair ha hb)) rawPolyMulR_polyTM
  have hrhs := PolyTM.comp (PolyTM.pair (PolyTM.const E encInt 2) hc) rawPolyScale_polyTM
  have hres := PolyTM.comp (PolyTM.comp (PolyTM.pair hmul hrhs) rawPolySub_polyTM) rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawIntSumMulEqP (P : RawVFParams) (pairs : List (ℕ × ℕ)) (posSign : Bool) (rhsBase : ℕ) : List Bool :=
  let lhs := rawPolySum (pairs.map fun (sA, sB) =>
    rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P sA) (rawTwoIntPolyP P sB))
  let rhs := rawPolyScale (if posSign then 2 else -2) (rawTwoIntPolyP P rhsBase)
  rawAtomEqZeroBits (rawPolySub lhs rhs)

lemma rawIntSumMulEqP_polyTM :
    PolyTM (encProd encRawVFParams (encProd (encList (encProd encNat encNat)) (encProd encBool encNat))) encBits
      (fun q => rawIntSumMulEqP q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd (encList (encProd encNat encNat)) (encProd encBool encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hpairs : PolyTM E (encList (encProd encNat encNat)) (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hpos : PolyTM E encBool (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hrhsBase : PolyTM E encNat (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hpstep : PolyTM (encProd encRawVFParams (encProd encNat encNat)) (encList encRawMonomial)
      (fun t => rawPolyMulR (vfVarRange t.1) (rawTwoIntPolyP t.1 t.2.1) (rawTwoIntPolyP t.1 t.2.2)) := by
    let ET := encProd encRawVFParams (encProd encNat encNat)
    have htP : PolyTM ET encRawVFParams Prod.fst := PolyTM.fst
    have htsnd : PolyTM ET (encProd encNat encNat) Prod.snd := PolyTM.snd
    have h := PolyTM.comp (PolyTM.pair (PolyTM.comp htP vfVarRange_polyTM)
      (PolyTM.pair
        (PolyTM.comp (PolyTM.pair htP (PolyTM.fst_of htsnd)) rawTwoIntPolyP_polyTM)
        (PolyTM.comp (PolyTM.pair htP (PolyTM.snd_of htsnd)) rawTwoIntPolyP_polyTM)))
      rawPolyMulR_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hlhs := PolyTM.comp (PolyTM.comp₂ hP hpairs
    (PolyTM.listMap (f := fun P (p : ℕ × ℕ) =>
      rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P p.1) (rawTwoIntPolyP P p.2))
      (HasPolySplitter.prod splitEncNat) hpstep))
    rawPolySum_polyTM
  have hsgn := PolyTM.ite hpos (PolyTM.const E encInt 2) (PolyTM.const E encInt (-2))
  have hrhs := PolyTM.comp (PolyTM.pair hsgn (PolyTM.comp (PolyTM.pair hP hrhsBase) rawTwoIntPolyP_polyTM))
    rawPolyScale_polyTM
  have hres := PolyTM.comp (PolyTM.comp (PolyTM.pair hlhs hrhs) rawPolySub_polyTM) rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawIntSumMulSubProdEqP (P : RawVFParams) (pairs : List (ℕ × ℕ)) (mulABase mulBBase rhsBase : ℕ) : List Bool :=
  let lhs := rawPolySum (pairs.map fun (sA, sB) =>
    rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P sA) (rawTwoIntPolyP P sB))
  let rhs := rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P mulABase) (rawTwoIntPolyP P mulBBase) ++
    rawPolyScale 2 (rawTwoIntPolyP P rhsBase)
  rawAtomEqZeroBits (rawPolySub lhs rhs)

lemma rawIntSumMulSubProdEqP_polyTM :
    PolyTM (encProd encRawVFParams (encProd (encList (encProd encNat encNat)) (encProd encNat (encProd encNat encNat)))) encBits
      (fun q => rawIntSumMulSubProdEqP q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let E := encProd encRawVFParams (encProd (encList (encProd encNat encNat)) (encProd encNat (encProd encNat encNat)))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hpairs : PolyTM E (encList (encProd encNat encNat)) (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hmA : PolyTM E encNat (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hmB : PolyTM E encNat (fun q => q.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hrhsB : PolyTM E encNat (fun q => q.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  have hpstep : PolyTM (encProd encRawVFParams (encProd encNat encNat)) (encList encRawMonomial)
      (fun t => rawPolyMulR (vfVarRange t.1) (rawTwoIntPolyP t.1 t.2.1) (rawTwoIntPolyP t.1 t.2.2)) := by
    let ET := encProd encRawVFParams (encProd encNat encNat)
    have htP : PolyTM ET encRawVFParams Prod.fst := PolyTM.fst
    have htsnd : PolyTM ET (encProd encNat encNat) Prod.snd := PolyTM.snd
    have h := PolyTM.comp (PolyTM.pair (PolyTM.comp htP vfVarRange_polyTM)
      (PolyTM.pair
        (PolyTM.comp (PolyTM.pair htP (PolyTM.fst_of htsnd)) rawTwoIntPolyP_polyTM)
        (PolyTM.comp (PolyTM.pair htP (PolyTM.snd_of htsnd)) rawTwoIntPolyP_polyTM)))
      rawPolyMulR_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hlhs := PolyTM.comp (PolyTM.comp₂ hP hpairs
    (PolyTM.listMap (f := fun P (p : ℕ × ℕ) =>
      rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P p.1) (rawTwoIntPolyP P p.2))
      (HasPolySplitter.prod splitEncNat) hpstep))
    rawPolySum_polyTM
  have hmAB := PolyTM.comp (PolyTM.pair (PolyTM.comp hP vfVarRange_polyTM)
    (PolyTM.pair (PolyTM.comp (PolyTM.pair hP hmA) rawTwoIntPolyP_polyTM)
      (PolyTM.comp (PolyTM.pair hP hmB) rawTwoIntPolyP_polyTM))) rawPolyMulR_polyTM
  have hrhsSc := PolyTM.comp (PolyTM.pair (PolyTM.const E encInt 2)
    (PolyTM.comp (PolyTM.pair hP hrhsB) rawTwoIntPolyP_polyTM)) rawPolyScale_polyTM
  have hrhs := PolyTM.comp₂ hmAB hrhsSc (PolyTM.listAppend encRawMonomial)
  have hres := PolyTM.comp (PolyTM.comp (PolyTM.pair hlhs hrhs) rawPolySub_polyTM) rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawIntBoundsP (P : RawVFParams) (lo hi : ℤ) (slotBase : ℕ) : List Bool :=
  let sp := rawTwoIntPolyP P slotBase
  let cLo := [rawSmConstR (vfVarRange P) (2 * lo)]
  let cHi := [rawSmConstR (vfVarRange P) (2 * hi)]
  rawAndBits (rawAtomGeZeroBits (rawPolySub sp cLo)) (rawAtomGeZeroBits (rawPolySub cHi sp))

lemma rawIntBoundsP_polyTM :
    PolyTM (encProd encRawVFParams (encProd (encProd encInt encInt) encNat)) encBits
      (fun q => rawIntBoundsP q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  let E := encProd encRawVFParams (encProd (encProd encInt encInt) encNat)
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hlo : PolyTM E encInt (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hhi : PolyTM E encInt (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hslot : PolyTM E encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
  have hsp := PolyTM.comp (PolyTM.pair hP hslot) rawTwoIntPolyP_polyTM
  have hvr := PolyTM.comp hP vfVarRange_polyTM
  have hcLo := PolyTM.comp₂ (PolyTM.comp (PolyTM.pair hvr (PolyTM.comp₂ (PolyTM.const E encInt 2) hlo PolyTM.intMul))
    rawSmConstR_polyTM) (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial)
  have hcHi := PolyTM.comp₂ (PolyTM.comp (PolyTM.pair hvr (PolyTM.comp₂ (PolyTM.const E encInt 2) hhi PolyTM.intMul))
    rawSmConstR_polyTM) (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial)
  have hf1 := PolyTM.comp (PolyTM.comp (PolyTM.pair hsp hcLo) rawPolySub_polyTM) rawAtomGeZeroBits_polyTM
  have hf2 := PolyTM.comp (PolyTM.comp (PolyTM.pair hcHi hsp) rawPolySub_polyTM) rawAtomGeZeroBits_polyTM
  have hres := PolyTM.comp (PolyTM.pair hf1 hf2) rawAndBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

abbrev RawDiffDotArg := (ℕ × GaussianInt) × ((ℕ × GaussianInt) × ((ℕ × GaussianInt) × ℤ))
def encRawDiffDotArg : RawDiffDotArg → List Bool :=
  encProd (encProd encNat encGaussianInt)
    (encProd (encProd encNat encGaussianInt) (encProd (encProd encNat encGaussianInt) encInt))

def rawDiffDotRowConstsEqP (P : RawVFParams) (arg : RawDiffDotArg) : List Bool :=
  let r := arg.1.1
  let g := arg.1.2
  let i₁ := arg.2.1.1
  let p₁ := arg.2.1.2
  let i₂ := arg.2.2.1.1
  let p₂ := arg.2.2.1.2
  let cζ := arg.2.2.2
  let d := vfD P
  let aFs := (vfDRange P).map fun k =>
    let aVal : ℤ :=
      (if k == d - 1 then cζ else 0) +
      (if (i₁ != 0) && (k == 2 * (i₁ - 1)) then g.re else 0) +
      (if (i₁ != 0) && (k == 2 * (i₁ - 1) + 1) then g.im else 0) -
      (if (i₂ != 0) && (k == 2 * (i₂ - 1)) then g.re else 0) -
      (if (i₂ != 0) && (k == 2 * (i₂ - 1) + 1) then g.im else 0)
    rawSlotLinEqP P (rawABase P r k) [] aVal
  let u₁ := g.conj * p₁
  let u₂ := g.conj * p₂
  let bFs := (vfNRange P).map fun m =>
    let t2 : List (ℤ × ℕ) :=
      if m == i₂ then [(u₂.re, rawZReBase P i₂), (-u₂.im, rawZImBase P i₂)] else []
    let t1 : List (ℤ × ℕ) :=
      if m == i₁ then [(-u₁.re, rawZReBase P i₁), (u₁.im, rawZImBase P i₁)] else []
    rawSlotLinEqP P (rawBBase P r m) (t2 ++ t1) 0
  rawBigAndBits (aFs ++ bFs)

lemma rawDiffDotRowConstsEqP_polyTM :
    PolyTM (encProd encRawVFParams encRawDiffDotArg) encBits
      (fun q => rawDiffDotRowConstsEqP q.1 q.2) := by
  let E := encProd encRawVFParams encRawDiffDotArg
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hr : PolyTM E encNat (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hg : PolyTM E encGaussianInt (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hi₁ : PolyTM E encNat (fun q => q.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))
  have hp₁ : PolyTM E encGaussianInt (fun q => q.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))
  have hi₂ : PolyTM E encNat (fun q => q.2.2.2.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hp₂ : PolyTM E encGaussianInt (fun q => q.2.2.2.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hcζ : PolyTM E encInt (fun q => q.2.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))
  -- aFs
  have haStep : PolyTM (encProd E encNat) encBits (fun t =>
      let P := t.1.1
      let arg := t.1.2
      let k := t.2
      let aVal : ℤ :=
        (if k == vfD P - 1 then arg.2.2.2 else 0) +
        (if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1)) then arg.1.2.re else 0) +
        (if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1) + 1) then arg.1.2.im else 0) -
        (if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1)) then arg.1.2.re else 0) -
        (if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1) + 1) then arg.1.2.im else 0)
      rawSlotLinEqP P (rawABase P arg.1.1 k) [] aVal) := by
    let EA := encProd E encNat
    have qFst : PolyTM EA E Prod.fst := PolyTM.fst
    have qP : PolyTM EA encRawVFParams (fun t => t.1.1) := PolyTM.comp qFst hP
    have qr := PolyTM.comp qFst hr
    have qg := PolyTM.comp qFst hg
    have qi₁ := PolyTM.comp qFst hi₁
    have qi₂ := PolyTM.comp qFst hi₂
    have qcζ := PolyTM.comp qFst hcζ
    have qk : PolyTM EA encNat Prod.snd := PolyTM.snd
    have qgre := PolyTM.comp qg gIntRe_polyTM
    have qgim := PolyTM.comp qg gIntIm_polyTM
    have qd1 := PolyTM.comp (PolyTM.comp qP vfD_polyTM) PolyTM.natPred
    have qt0 := PolyTM.ite (PolyTM.comp₂ qk qd1 PolyTM.natBeq) qcζ (PolyTM.const EA encInt 0)
    have qi1nz := PolyTM.comp (PolyTM.comp₂ qi₁ (PolyTM.const EA encNat 0) PolyTM.natBeq) PolyTM.bnot
    have qi1two := PolyTM.comp₂ (PolyTM.const EA encNat 2) (PolyTM.comp qi₁ PolyTM.natPred) PolyTM.natMul
    have qc1 := PolyTM.comp₂ qi1nz (PolyTM.comp₂ qk qi1two PolyTM.natBeq) PolyTM.band
    have qc2 := PolyTM.comp₂ qi1nz (PolyTM.comp₂ qk (PolyTM.comp qi1two PolyTM.natSucc) PolyTM.natBeq) PolyTM.band
    have qt1 := PolyTM.ite qc1 qgre (PolyTM.const EA encInt 0)
    have qt2 := PolyTM.ite qc2 qgim (PolyTM.const EA encInt 0)
    have qi2nz := PolyTM.comp (PolyTM.comp₂ qi₂ (PolyTM.const EA encNat 0) PolyTM.natBeq) PolyTM.bnot
    have qi2two := PolyTM.comp₂ (PolyTM.const EA encNat 2) (PolyTM.comp qi₂ PolyTM.natPred) PolyTM.natMul
    have qc3 := PolyTM.comp₂ qi2nz (PolyTM.comp₂ qk qi2two PolyTM.natBeq) PolyTM.band
    have qc4 := PolyTM.comp₂ qi2nz (PolyTM.comp₂ qk (PolyTM.comp qi2two PolyTM.natSucc) PolyTM.natBeq) PolyTM.band
    have qt3 := PolyTM.ite qc3 qgre (PolyTM.const EA encInt 0)
    have qt4 := PolyTM.ite qc4 qgim (PolyTM.const EA encInt 0)
    have qaVal := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ qt0 qt1 PolyTM.intAdd) qt2 PolyTM.intAdd)
      qt3 PolyTM.intSub) qt4 PolyTM.intSub
    have qlhs := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qr qk)) (vfOff_add2_mulW_polyTM 23 vfD_polyTM)
    have hnil := PolyTM.listNil EA (encProd encInt encNat)
    have hres := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qlhs (PolyTM.pair hnil qaVal))) rawSlotLinEqP_polyTM
    exact PolyTM.of_eq (fun t => by simp [rawABase, bne]) hres
  have haFs := PolyTM.comp₂ (PolyTM.id E) (PolyTM.comp hP vfDRange_polyTM)
    (PolyTM.listMap splitEncNat (f := fun (q : RawVFParams × RawDiffDotArg) k =>
      let P := q.1; let arg := q.2
      let aVal : ℤ :=
        (if k == vfD P - 1 then arg.2.2.2 else 0) +
        (if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1)) then arg.1.2.re else 0) +
        (if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1) + 1) then arg.1.2.im else 0) -
        (if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1)) then arg.1.2.re else 0) -
        (if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1) + 1) then arg.1.2.im else 0)
      rawSlotLinEqP P (rawABase P arg.1.1 k) [] aVal) haStep)
  -- bFs
  have hu1 := PolyTM.comp₂ (PolyTM.comp hg PolyTM.gIntConj) hp₁ PolyTM.gIntMul
  have hu2 := PolyTM.comp₂ (PolyTM.comp hg PolyTM.gIntConj) hp₂ PolyTM.gIntMul
  have hbStep : PolyTM (encProd (encProd E (encProd encGaussianInt encGaussianInt)) encNat) encBits (fun t =>
      let P := t.1.1.1
      let arg := t.1.1.2
      let u₁ := t.1.2.1
      let u₂ := t.1.2.2
      let m := t.2
      let t2 : List (ℤ × ℕ) :=
        if m == arg.2.2.1.1 then [(u₂.re, rawZReBase P arg.2.2.1.1), (-u₂.im, rawZImBase P arg.2.2.1.1)] else []
      let t1 : List (ℤ × ℕ) :=
        if m == arg.2.1.1 then [(-u₁.re, rawZReBase P arg.2.1.1), (u₁.im, rawZImBase P arg.2.1.1)] else []
      rawSlotLinEqP P (rawBBase P arg.1.1 m) (t2 ++ t1) 0) := by
    let EB := encProd (encProd E (encProd encGaussianInt encGaussianInt)) encNat
    have qEB_fst : PolyTM EB (encProd E (encProd encGaussianInt encGaussianInt)) Prod.fst :=
      @PolyTM.fst _ _ (encProd E (encProd encGaussianInt encGaussianInt)) encNat
    have qEFst : PolyTM EB E (fun t => t.1.1) :=
      PolyTM.comp qEB_fst (@PolyTM.fst _ _ E (encProd encGaussianInt encGaussianInt))
    have qGs : PolyTM EB (encProd encGaussianInt encGaussianInt) (fun t => t.1.2) :=
      PolyTM.comp qEB_fst (@PolyTM.snd _ _ E (encProd encGaussianInt encGaussianInt))
    have qP := PolyTM.comp qEFst hP
    have qr := PolyTM.comp qEFst hr
    have qi₁ := PolyTM.comp qEFst hi₁
    have qi₂ := PolyTM.comp qEFst hi₂
    have qu₁ : PolyTM EB encGaussianInt (fun t => t.1.2.1) :=
      PolyTM.comp qGs (@PolyTM.fst _ _ encGaussianInt encGaussianInt)
    have qu₂ : PolyTM EB encGaussianInt (fun t => t.1.2.2) :=
      PolyTM.comp qGs (@PolyTM.snd _ _ encGaussianInt encGaussianInt)
    have qm : PolyTM EB encNat Prod.snd := PolyTM.snd
    have qzRe1 := PolyTM.comp (PolyTM.pair qP qi₁) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
    have qzIm1 := PolyTM.comp (PolyTM.pair qP qi₁) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
    have qzRe2 := PolyTM.comp (PolyTM.pair qP qi₂) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
    have qzIm2 := PolyTM.comp (PolyTM.pair qP qi₂) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
    have qt2List := PolyTM.comp₂
      (PolyTM.pair (PolyTM.comp qu₂ gIntRe_polyTM) qzRe2)
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp (PolyTM.comp qu₂ gIntIm_polyTM) PolyTM.intNeg) qzIm2)
        (PolyTM.listNil EB (encProd encInt encNat)) (PolyTM.listCons (encProd encInt encNat)))
      (PolyTM.listCons (encProd encInt encNat))
    have qt1List := PolyTM.comp₂
      (PolyTM.pair (PolyTM.comp (PolyTM.comp qu₁ gIntRe_polyTM) PolyTM.intNeg) qzRe1)
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp qu₁ gIntIm_polyTM) qzIm1)
        (PolyTM.listNil EB (encProd encInt encNat)) (PolyTM.listCons (encProd encInt encNat)))
      (PolyTM.listCons (encProd encInt encNat))
    have qt2 := PolyTM.ite (PolyTM.comp₂ qm qi₂ PolyTM.natBeq) qt2List (PolyTM.listNil EB (encProd encInt encNat))
    have qt1 := PolyTM.ite (PolyTM.comp₂ qm qi₁ PolyTM.natBeq) qt1List (PolyTM.listNil EB (encProd encInt encNat))
    have qlhs := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qr qm)) (vfOff_add2_mulW_polyTM 24 vfN_polyTM)
    have hres := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qlhs (PolyTM.pair (PolyTM.comp₂ qt2 qt1 (PolyTM.listAppend _))
      (PolyTM.const EB encInt 0)))) rawSlotLinEqP_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hres
  have hbFs := PolyTM.comp₂ (PolyTM.pair (PolyTM.id E) (PolyTM.pair hu1 hu2)) (PolyTM.comp hP vfNRange_polyTM)
    (PolyTM.listMap splitEncNat (f := fun (q : (RawVFParams × RawDiffDotArg) × (GaussianInt × GaussianInt)) m =>
      let P := q.1.1; let arg := q.1.2; let u₁ := q.2.1; let u₂ := q.2.2
      let t2 : List (ℤ × ℕ) :=
        if m == arg.2.2.1.1 then [(u₂.re, rawZReBase P arg.2.2.1.1), (-u₂.im, rawZImBase P arg.2.2.1.1)] else []
      let t1 : List (ℤ × ℕ) :=
        if m == arg.2.1.1 then [(-u₁.re, rawZReBase P arg.2.1.1), (u₁.im, rawZImBase P arg.2.1.1)] else []
      rawSlotLinEqP P (rawBBase P arg.1.1 m) (t2 ++ t1) 0) hbStep)
  have hres := PolyTM.comp (PolyTM.comp₂ haFs hbFs (PolyTM.listAppend encBits)) rawBigAndBitsE_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawDiffDotRowLinEqP (P : RawVFParams) (ig : ℕ) (arg : RawDiffDotArg) : List Bool :=
  let r := arg.1.1
  let gc := arg.1.2
  let i₁ := arg.2.1.1
  let p₁ := arg.2.1.2
  let i₂ := arg.2.2.1.1
  let p₂ := arg.2.2.1.2
  let cζ := arg.2.2.2
  let d := vfD P
  let aFs := (vfDRange P).map fun k =>
    let c0 : ℤ := if k == d - 1 then cζ else 0
    let t1re : List (ℤ × ℕ) :=
      if (i₁ != 0) && (k == 2 * (i₁ - 1)) then [(gc.re, rawZReBase P ig), (-gc.im, rawZImBase P ig)] else []
    let t1im : List (ℤ × ℕ) :=
      if (i₁ != 0) && (k == 2 * (i₁ - 1) + 1) then [(gc.re, rawZImBase P ig), (gc.im, rawZReBase P ig)] else []
    let t2re : List (ℤ × ℕ) :=
      if (i₂ != 0) && (k == 2 * (i₂ - 1)) then [(-gc.re, rawZReBase P ig), (gc.im, rawZImBase P ig)] else []
    let t2im : List (ℤ × ℕ) :=
      if (i₂ != 0) && (k == 2 * (i₂ - 1) + 1) then [(-gc.re, rawZImBase P ig), (-gc.im, rawZReBase P ig)] else []
    rawSlotLinEqP P (rawABase P r k) (t1re ++ t1im ++ t2re ++ t2im) c0
  let u₁ := gc.conj * p₁
  let u₂ := gc.conj * p₂
  let bFs := (vfNRange P).map fun m =>
    let t2 : List (ℤ × ℕ) :=
      if m == i₂ then [(u₂.re, rawZProdReBase P ig i₂), (-u₂.im, rawZProdImBase P ig i₂)] else []
    let t1 : List (ℤ × ℕ) :=
      if m == i₁ then [(-u₁.re, rawZProdReBase P ig i₁), (u₁.im, rawZProdImBase P ig i₁)] else []
    rawSlotLinEqP P (rawBBase P r m) (t2 ++ t1) 0
  rawBigAndBits (aFs ++ bFs)

lemma rawDiffDotRowLinEqP_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat encRawDiffDotArg)) encBits
      (fun q => rawDiffDotRowLinEqP q.1 q.2.1 q.2.2) := by
  let E := encProd encRawVFParams (encProd encNat encRawDiffDotArg)
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hig : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have harg : PolyTM E encRawDiffDotArg (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
  have hr : PolyTM E encNat (fun q => q.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of harg)
  have hgc : PolyTM E encGaussianInt (fun q => q.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of harg)
  have hi₁ : PolyTM E encNat (fun q => q.2.2.2.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of harg))
  have hp₁ : PolyTM E encGaussianInt (fun q => q.2.2.2.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of harg))
  have hi₂ : PolyTM E encNat (fun q => q.2.2.2.2.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of harg)))
  have hp₂ : PolyTM E encGaussianInt (fun q => q.2.2.2.2.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of harg)))
  have hcζ : PolyTM E encInt (fun q => q.2.2.2.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of harg))
  -- aFs
  have haStep : PolyTM (encProd E encNat) encBits (fun t =>
      let P := t.1.1
      let ig := t.1.2.1
      let arg := t.1.2.2
      let k := t.2
      let c0 : ℤ := if k == vfD P - 1 then arg.2.2.2 else 0
      let t1re : List (ℤ × ℕ) :=
        if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1)) then [(arg.1.2.re, rawZReBase P ig), (-arg.1.2.im, rawZImBase P ig)] else []
      let t1im : List (ℤ × ℕ) :=
        if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1) + 1) then [(arg.1.2.re, rawZImBase P ig), (arg.1.2.im, rawZReBase P ig)] else []
      let t2re : List (ℤ × ℕ) :=
        if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1)) then [(-arg.1.2.re, rawZReBase P ig), (arg.1.2.im, rawZImBase P ig)] else []
      let t2im : List (ℤ × ℕ) :=
        if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1) + 1) then [(-arg.1.2.re, rawZImBase P ig), (-arg.1.2.im, rawZReBase P ig)] else []
      rawSlotLinEqP P (rawABase P arg.1.1 k) (t1re ++ t1im ++ t2re ++ t2im) c0) := by
    let EA := encProd E encNat
    have qFst : PolyTM EA E Prod.fst := PolyTM.fst
    have qP : PolyTM EA encRawVFParams (fun t => t.1.1) := PolyTM.comp qFst hP
    have qig := PolyTM.comp qFst hig
    have qr := PolyTM.comp qFst hr
    have qgc := PolyTM.comp qFst hgc
    have qi₁ := PolyTM.comp qFst hi₁
    have qi₂ := PolyTM.comp qFst hi₂
    have qcζ := PolyTM.comp qFst hcζ
    have qk : PolyTM EA encNat Prod.snd := PolyTM.snd
    have qre := PolyTM.comp qgc gIntRe_polyTM
    have qim := PolyTM.comp qgc gIntIm_polyTM
    have qnre := PolyTM.comp qre PolyTM.intNeg
    have qnim := PolyTM.comp qim PolyTM.intNeg
    have qzRe := PolyTM.comp (PolyTM.pair qP qig) (vfOff_add1_mul_polyTM 14 vfW_polyTM)
    have qzIm := PolyTM.comp (PolyTM.pair qP qig) (vfOff_add1_mul_polyTM 15 vfW_polyTM)
    let mk2 : {f1 : _ → ℤ} → {v1 : _ → ℕ} → {f2 : _ → ℤ} → {v2 : _ → ℕ} →
        PolyTM EA encInt f1 → PolyTM EA encNat v1 → PolyTM EA encInt f2 → PolyTM EA encNat v2 →
        PolyTM EA (encList (encProd encInt encNat)) (fun a => [(f1 a, v1 a), (f2 a, v2 a)]) := fun c1 v1 c2 v2 =>
      PolyTM.comp₂ (PolyTM.pair c1 v1)
        (PolyTM.comp₂ (PolyTM.pair c2 v2) (PolyTM.listNil EA (encProd encInt encNat)) (PolyTM.listCons _))
        (PolyTM.listCons _)
    have qd1 := PolyTM.comp (PolyTM.comp qP vfD_polyTM) PolyTM.natPred
    have qc0 := PolyTM.ite (PolyTM.comp₂ qk qd1 PolyTM.natBeq) qcζ (PolyTM.const EA encInt 0)
    have qi1nz := PolyTM.comp (PolyTM.comp₂ qi₁ (PolyTM.const EA encNat 0) PolyTM.natBeq) PolyTM.bnot
    have qi1two := PolyTM.comp₂ (PolyTM.const EA encNat 2) (PolyTM.comp qi₁ PolyTM.natPred) PolyTM.natMul
    have qc1a := PolyTM.comp₂ qi1nz (PolyTM.comp₂ qk qi1two PolyTM.natBeq) PolyTM.band
    have qc1b := PolyTM.comp₂ qi1nz (PolyTM.comp₂ qk (PolyTM.comp qi1two PolyTM.natSucc) PolyTM.natBeq) PolyTM.band
    have qi2nz := PolyTM.comp (PolyTM.comp₂ qi₂ (PolyTM.const EA encNat 0) PolyTM.natBeq) PolyTM.bnot
    have qi2two := PolyTM.comp₂ (PolyTM.const EA encNat 2) (PolyTM.comp qi₂ PolyTM.natPred) PolyTM.natMul
    have qc2a := PolyTM.comp₂ qi2nz (PolyTM.comp₂ qk qi2two PolyTM.natBeq) PolyTM.band
    have qc2b := PolyTM.comp₂ qi2nz (PolyTM.comp₂ qk (PolyTM.comp qi2two PolyTM.natSucc) PolyTM.natBeq) PolyTM.band
    have qt1re := PolyTM.ite qc1a (mk2 qre qzRe qnim qzIm) (PolyTM.listNil EA (encProd encInt encNat))
    have qt1im := PolyTM.ite qc1b (mk2 qre qzIm qim qzRe) (PolyTM.listNil EA (encProd encInt encNat))
    have qt2re := PolyTM.ite qc2a (mk2 qnre qzRe qim qzIm) (PolyTM.listNil EA (encProd encInt encNat))
    have qt2im := PolyTM.ite qc2b (mk2 qnre qzIm qnim qzRe) (PolyTM.listNil EA (encProd encInt encNat))
    have qterms := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ qt1re qt1im (PolyTM.listAppend _)) qt2re (PolyTM.listAppend _))
      qt2im (PolyTM.listAppend _)
    have qlhs := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qr qk)) (vfOff_add2_mulW_polyTM 23 vfD_polyTM)
    have hres := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qlhs (PolyTM.pair qterms qc0))) rawSlotLinEqP_polyTM
    exact PolyTM.of_eq (fun t => by simp [rawABase, rawZReBase, rawZImBase, bne]) hres
  have haFs := PolyTM.comp₂ (PolyTM.id E) (PolyTM.comp hP vfDRange_polyTM)
    (PolyTM.listMap splitEncNat (f := fun (q : RawVFParams × ℕ × RawDiffDotArg) k =>
      let P := q.1; let ig := q.2.1; let arg := q.2.2
      let c0 : ℤ := if k == vfD P - 1 then arg.2.2.2 else 0
      let t1re : List (ℤ × ℕ) :=
        if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1)) then [(arg.1.2.re, rawZReBase P ig), (-arg.1.2.im, rawZImBase P ig)] else []
      let t1im : List (ℤ × ℕ) :=
        if (arg.2.1.1 != 0) && (k == 2 * (arg.2.1.1 - 1) + 1) then [(arg.1.2.re, rawZImBase P ig), (arg.1.2.im, rawZReBase P ig)] else []
      let t2re : List (ℤ × ℕ) :=
        if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1)) then [(-arg.1.2.re, rawZReBase P ig), (arg.1.2.im, rawZImBase P ig)] else []
      let t2im : List (ℤ × ℕ) :=
        if (arg.2.2.1.1 != 0) && (k == 2 * (arg.2.2.1.1 - 1) + 1) then [(-arg.1.2.re, rawZImBase P ig), (-arg.1.2.im, rawZReBase P ig)] else []
      rawSlotLinEqP P (rawABase P arg.1.1 k) (t1re ++ t1im ++ t2re ++ t2im) c0) haStep)
  -- bFs
  have hu1 := PolyTM.comp₂ (PolyTM.comp hgc PolyTM.gIntConj) hp₁ PolyTM.gIntMul
  have hu2 := PolyTM.comp₂ (PolyTM.comp hgc PolyTM.gIntConj) hp₂ PolyTM.gIntMul
  have hbStep : PolyTM (encProd (encProd E (encProd encGaussianInt encGaussianInt)) encNat) encBits (fun t =>
      let P := t.1.1.1
      let ig := t.1.1.2.1
      let arg := t.1.1.2.2
      let u₁ := t.1.2.1
      let u₂ := t.1.2.2
      let m := t.2
      let t2 : List (ℤ × ℕ) :=
        if m == arg.2.2.1.1 then [(u₂.re, rawZProdReBase P ig arg.2.2.1.1), (-u₂.im, rawZProdImBase P ig arg.2.2.1.1)] else []
      let t1 : List (ℤ × ℕ) :=
        if m == arg.2.1.1 then [(-u₁.re, rawZProdReBase P ig arg.2.1.1), (u₁.im, rawZProdImBase P ig arg.2.1.1)] else []
      rawSlotLinEqP P (rawBBase P arg.1.1 m) (t2 ++ t1) 0) := by
    let EB := encProd (encProd E (encProd encGaussianInt encGaussianInt)) encNat
    have qEB_fst : PolyTM EB (encProd E (encProd encGaussianInt encGaussianInt)) Prod.fst :=
      @PolyTM.fst _ _ (encProd E (encProd encGaussianInt encGaussianInt)) encNat
    have qEFst : PolyTM EB E (fun t => t.1.1) :=
      PolyTM.comp qEB_fst (@PolyTM.fst _ _ E (encProd encGaussianInt encGaussianInt))
    have qGs : PolyTM EB (encProd encGaussianInt encGaussianInt) (fun t => t.1.2) :=
      PolyTM.comp qEB_fst (@PolyTM.snd _ _ E (encProd encGaussianInt encGaussianInt))
    have qP := PolyTM.comp qEFst hP
    have qig := PolyTM.comp qEFst hig
    have qr := PolyTM.comp qEFst hr
    have qi₁ := PolyTM.comp qEFst hi₁
    have qi₂ := PolyTM.comp qEFst hi₂
    have qu₁ : PolyTM EB encGaussianInt (fun t => t.1.2.1) :=
      PolyTM.comp qGs (@PolyTM.fst _ _ encGaussianInt encGaussianInt)
    have qu₂ : PolyTM EB encGaussianInt (fun t => t.1.2.2) :=
      PolyTM.comp qGs (@PolyTM.snd _ _ encGaussianInt encGaussianInt)
    have qm : PolyTM EB encNat Prod.snd := PolyTM.snd
    have qzPRe1 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qig qi₁)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
    have qzPIm1 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qig qi₁)) (vfOff_add2_mulW_polyTM 19 vfN_polyTM)
    have qzPRe2 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qig qi₂)) (vfOff_add2_mulW_polyTM 18 vfN_polyTM)
    have qzPIm2 := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qig qi₂)) (vfOff_add2_mulW_polyTM 19 vfN_polyTM)
    have qt2List := PolyTM.comp₂
      (PolyTM.pair (PolyTM.comp qu₂ gIntRe_polyTM) qzPRe2)
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp (PolyTM.comp qu₂ gIntIm_polyTM) PolyTM.intNeg) qzPIm2)
        (PolyTM.listNil EB (encProd encInt encNat)) (PolyTM.listCons (encProd encInt encNat)))
      (PolyTM.listCons (encProd encInt encNat))
    have qt1List := PolyTM.comp₂
      (PolyTM.pair (PolyTM.comp (PolyTM.comp qu₁ gIntRe_polyTM) PolyTM.intNeg) qzPRe1)
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp qu₁ gIntIm_polyTM) qzPIm1)
        (PolyTM.listNil EB (encProd encInt encNat)) (PolyTM.listCons (encProd encInt encNat)))
      (PolyTM.listCons (encProd encInt encNat))
    have qt2 := PolyTM.ite (PolyTM.comp₂ qm qi₂ PolyTM.natBeq) qt2List (PolyTM.listNil EB (encProd encInt encNat))
    have qt1 := PolyTM.ite (PolyTM.comp₂ qm qi₁ PolyTM.natBeq) qt1List (PolyTM.listNil EB (encProd encInt encNat))
    have qlhs := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qr qm)) (vfOff_add2_mulW_polyTM 24 vfN_polyTM)
    have hres := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qlhs (PolyTM.pair (PolyTM.comp₂ qt2 qt1 (PolyTM.listAppend _))
      (PolyTM.const EB encInt 0)))) rawSlotLinEqP_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hres
  have hbFs := PolyTM.comp₂ (PolyTM.pair (PolyTM.id E) (PolyTM.pair hu1 hu2)) (PolyTM.comp hP vfNRange_polyTM)
    (PolyTM.listMap splitEncNat (f := fun (q : (RawVFParams × ℕ × RawDiffDotArg) × (GaussianInt × GaussianInt)) m =>
      let P := q.1.1; let ig := q.1.2.1; let arg := q.1.2.2; let u₁ := q.2.1; let u₂ := q.2.2
      let t2 : List (ℤ × ℕ) :=
        if m == arg.2.2.1.1 then [(u₂.re, rawZProdReBase P ig arg.2.2.1.1), (-u₂.im, rawZProdImBase P ig arg.2.2.1.1)] else []
      let t1 : List (ℤ × ℕ) :=
        if m == arg.2.1.1 then [(-u₁.re, rawZProdReBase P ig arg.2.1.1), (u₁.im, rawZProdImBase P ig arg.2.1.1)] else []
      rawSlotLinEqP P (rawBBase P arg.1.1 m) (t2 ++ t1) 0) hbStep)
  have hres := PolyTM.comp (PolyTM.comp₂ haFs hbFs (PolyTM.listAppend encBits)) rawBigAndBitsE_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hres

def rawRowLenProdPolyP (P : RawVFParams) (base0 : ℕ) : List RawMonomial :=
  (vfNRange P).flatMap fun m =>
    let yExps : List ℕ := (vfVarRange P).map fun v =>
      ((vfTRange P).map fun t => if v == rawYVar P m t then 1 else 0).sum
    (rawTwoIntPolyP P (base0 + m * vfW P)).map fun mon =>
      (mon.1, (vfVarRange P).map fun v => mon.2.getD v 0 + yExps.getD v 0)

lemma rawRowLenProdPolyP_polyTM :
    PolyTM (encProd encRawVFParams encNat) (encList encRawMonomial)
      (fun q => rawRowLenProdPolyP q.1 q.2) := by
  let E := encProd encRawVFParams encNat
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hyExps : PolyTM (encProd E encNat) (encList encUnary) (fun q =>
      (vfVarRange q.1.1).map fun v =>
        ((vfTRange q.1.1).map fun t => if v == rawYVar q.1.1 q.2 t then 1 else 0).sum) := by
    let EY := encProd (encProd E encNat) encNat
    have qEY_fst : PolyTM EY (encProd E encNat) Prod.fst := @PolyTM.fst _ _ (encProd E encNat) encNat
    have qEY_E : PolyTM EY E (fun q => q.1.1) := PolyTM.comp qEY_fst (@PolyTM.fst _ _ E encNat)
    have qEY_P := PolyTM.comp qEY_E hP
    have hyItem : PolyTM (encProd EY encNat) encNat (fun u =>
        if u.1.2 == rawYVar u.1.1.1.1 u.1.1.2 u.2 then 1 else 0) := by
      let EYT := encProd EY encNat
      have uFst : PolyTM EYT EY Prod.fst := @PolyTM.fst _ _ EY encNat
      have uP := PolyTM.comp uFst qEY_P
      have um : PolyTM EYT encNat (fun u => u.1.1.2) :=
        PolyTM.comp (PolyTM.comp uFst qEY_fst) (@PolyTM.snd _ _ E encNat)
      have uv : PolyTM EYT encNat (fun u => u.1.2) :=
        PolyTM.comp uFst (@PolyTM.snd _ _ (encProd E encNat) encNat)
      have ut : PolyTM EYT encNat Prod.snd := @PolyTM.snd _ _ EY encNat
      have uy := PolyTM.comp (PolyTM.pair uP (PolyTM.pair um ut)) (vfOff_add2_polyTM 33 vfT_polyTM)
      exact PolyTM.ite (PolyTM.comp₂ uv uy PolyTM.natBeq) (PolyTM.const EYT encNat 1) (PolyTM.const EYT encNat 0)
    have hySumNatList := PolyTM.comp₂ (PolyTM.id EY) (PolyTM.comp qEY_P vfTRange_polyTM)
      (PolyTM.listMap splitEncNat (f := fun (q : ((RawVFParams × ℕ) × ℕ) × ℕ) t =>
        if q.2 == rawYVar q.1.1.1 q.1.2 t then 1 else 0) hyItem)
    have hySumNat : PolyTM EY encNat (fun q =>
        ((vfTRange q.1.1.1).map fun t => if q.2 == rawYVar q.1.1.1 q.1.2 t then 1 else 0).sum) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hySumNatList PolyTM.listSumNat)
    have hySum : PolyTM EY encUnary (fun q =>
        ((vfTRange q.1.1.1).map fun t => if q.2 == rawYVar q.1.1.1 q.1.2 t then 1 else 0).sum) := by
      obtain ⟨Qt, hQt⟩ := PolyTM.output_poly (PolyTM.comp qEY_P vfTRange_polyTM)
      refine PolyTM.natToUnary hySumNat Qt (fun q => ?_)
      have hle : ((vfTRange q.1.1.1).map fun t => if q.2 == rawYVar q.1.1.1 q.1.2 t then 1 else 0).sum ≤
          (vfTRange q.1.1.1).length := by
        induction (vfTRange q.1.1.1) with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          split_ifs <;> omega
      have hlen := encList_length_ge encNat (vfTRange q.1.1.1)
      have hq := hQt q
      dsimp only [Function.comp_apply] at hq
      omega
    exact PolyTM.comp₂ (PolyTM.id (encProd E encNat))
      (PolyTM.comp (PolyTM.comp (@PolyTM.fst _ _ E encNat) hP) vfVarRange_polyTM)
      (PolyTM.listMap splitEncNat (f := fun (q : (RawVFParams × ℕ) × ℕ) v =>
        ((vfTRange q.1.1).map fun t => if v == rawYVar q.1.1 q.2 t then 1 else 0).sum) hySum)
  have hmStep : PolyTM (encProd E encNat) (encList encRawMonomial) (fun q =>
      let yExps : List ℕ := (vfVarRange q.1.1).map fun v =>
        ((vfTRange q.1.1).map fun t => if v == rawYVar q.1.1 q.2 t then 1 else 0).sum
      (rawTwoIntPolyP q.1.1 (q.1.2 + q.2 * vfW q.1.1)).map fun mon =>
        (mon.1, (vfVarRange q.1.1).map fun v => mon.2.getD v 0 + yExps.getD v 0)) := by
    let EM := encProd E encNat
    have qP : PolyTM EM encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
    have qBase : PolyTM EM encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have qm : PolyTM EM encNat Prod.snd := PolyTM.snd
    have qSlot := PolyTM.comp₂ qBase (PolyTM.comp₂ qm (PolyTM.comp qP vfW_polyTM) PolyTM.natMul) PolyTM.natAdd
    have qPoly := PolyTM.comp (PolyTM.pair qP qSlot) rawTwoIntPolyP_polyTM
    let ECtx := encProd (encList encNat) (encList encUnary)
    let EMon := encProd ECtx encRawMonomial
    have hmonStep : PolyTM EMon encRawMonomial (fun t =>
        (t.2.1, t.1.1.map fun v => t.2.2.getD v 0 + t.1.2.getD v 0)) := by
      have hEMon_fst : PolyTM EMon ECtx Prod.fst := PolyTM.fst
      have hEMon_snd : PolyTM EMon encRawMonomial Prod.snd := PolyTM.snd
      have hc : PolyTM EMon encInt (fun t => t.2.1) :=
        PolyTM.comp hEMon_snd (splitEncInt.fst_concat (eb := encList encUnary))
      let EV := encProd (encProd (encList encUnary) (encList encUnary)) encNat
      have hvStep : PolyTM EV encUnary (fun u => u.1.1.getD u.2 0 + u.1.2.getD u.2 0) := by
        have hvFst : PolyTM EV (encProd (encList encUnary) (encList encUnary)) Prod.fst := PolyTM.fst
        have hv1 : PolyTM EV (encList encUnary) (fun u => u.1.1) := PolyTM.fst_of hvFst
        have hv2 : PolyTM EV (encList encUnary) (fun u => u.1.2) := PolyTM.snd_of hvFst
        have hvSnd : PolyTM EV encNat Prod.snd := PolyTM.snd
        have h1 := PolyTM.comp (PolyTM.comp₂ hv1 hvSnd (PolyTM.listGetD splitEncUnary 0)) PolyTM.unaryToNat
        have h2 := PolyTM.comp (PolyTM.comp₂ hv2 hvSnd (PolyTM.listGetD splitEncUnary 0)) PolyTM.unaryToNat
        have hsum := PolyTM.comp₂ h1 h2 PolyTM.natAdd
        exact PolyTM.natToUnary hsum Polynomial.X (fun u => by
          simp only [Polynomial.eval_X]
          have ha := unary_getD_le_encList u.1.1 u.2
          have hb := unary_getD_le_encList u.1.2 u.2
          have hlen : (encList encUnary u.1.1).length + (encList encUnary u.1.2).length ≤ (EV u).length := by
            dsimp only [EV]
            rw [encProd_length, encProd_length]
            omega
          omega)
      have hexpsArg : PolyTM EMon (encProd (encProd (encList encUnary) (encList encUnary)) (encList encNat))
          (fun t => ((t.2.2, t.1.2), t.1.1)) :=
        PolyTM.pair (PolyTM.pair (PolyTM.comp hEMon_snd (splitEncInt.snd_concat (eb := encList encUnary)))
          (PolyTM.snd_of hEMon_fst)) (PolyTM.fst_of hEMon_fst)
      have hexpsMap := PolyTM.listMap splitEncNat (f := fun (ctx : List ℕ × List ℕ) v =>
        ctx.1.getD v 0 + ctx.2.getD v 0) hvStep
      have hexps := PolyTM.comp hexpsArg hexpsMap
      exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hc hexps)
    have hmap := PolyTM.comp₂ (PolyTM.pair (PolyTM.comp qP vfVarRange_polyTM) hyExps) qPoly
      (PolyTM.listMap splitEncRawMonomial (f := fun (ctx : List ℕ × List ℕ) (mon : RawMonomial) =>
        (mon.1, ctx.1.map fun v => mon.2.getD v 0 + ctx.2.getD v 0)) hmonStep)
    exact PolyTM.of_eq (fun _ => rfl) hmap
  have hres := PolyTM.comp₂ (PolyTM.id E) (PolyTM.comp hP vfNRange_polyTM)
    (PolyTM.listFlatMap splitEncNat (f := fun (q : RawVFParams × ℕ) (m : ℕ) =>
      let yExps : List ℕ := (vfVarRange q.1).map fun v =>
        ((vfTRange q.1).map fun t => if v == rawYVar q.1 m t then 1 else 0).sum
      (rawTwoIntPolyP q.1 (q.2 + m * vfW q.1)).map fun mon =>
        (mon.1, (vfVarRange q.1).map fun v => mon.2.getD v 0 + yExps.getD v 0)) hmStep)
  exact PolyTM.of_eq (fun _ => rfl) hres

end SlotAndRowHelpers


end ConnLean
