import ConnLean.Variants.VariantUpperTM2Base

/-!
# Polynomial-Time `TM2` Builders for `certLinearFs`, `yTreeFs`, `ineqFs`, and `cycleFs`

Defines raw bit-level builders on `RawVFParams` matching `certLinearFs`, `yTreeFs`, `ineqFs`,
`signIsF`..`exposedElemF`, and `cycleFs` from `VariantUpperFormula`, and proves their `PolyTM`
computability lemmas.
-/

namespace ConnLean

/-! ## Section 0: Local `PolyTM` Combinator Helpers -/

section Helpers

private lemma fb_natAdd {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x + g x) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_natSub {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x - g x) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natSub
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_natMod {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun x => f x % g x) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natMod
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_natBeq {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun x => f x == g x) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natBeq
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_natBne {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun x => decide (f x ≠ g x)) := by
  have h := PolyTM.comp (fb_natBeq hf hg) PolyTM.bnot
  exact PolyTM.of_eq (fun x => by by_cases hx : f x = g x <;> simp [hx]) h

private lemma fb_natBlt {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun x => decide (f x < g x)) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natBlt
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_natBle {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun x => decide (f x ≤ g x)) := by
  have h := PolyTM.comp₂ hf hg PolyTM.natBle
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_listAppend {α β : Type} {ea : α → List Bool} (eb : β → List Bool)
    {f g : α → List β} (hf : PolyTM ea (encList eb) f) (hg : PolyTM ea (encList eb) g) :
    PolyTM ea (encList eb) (fun x => f x ++ g x) := by
  have h := PolyTM.comp₂ hf hg (PolyTM.listAppend eb)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_listSing {α β : Type} {ea : α → List Bool} (eb : β → List Bool)
    {f : α → β} (hf : PolyTM ea eb f) :
    PolyTM ea (encList eb) (fun x => [f x]) :=
  vf_listCons hf (PolyTM.listNil ea eb)

private lemma fb_listMap {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} (hB : HasPolySplitter eb) {xs : α → List β} {f : α × β → γ}
    (hxs : PolyTM ea (encList eb) xs) (hf : PolyTM (encProd ea eb) ec f) :
    PolyTM ea (encList ec) (fun x => (xs x).map (fun y => f (x, y))) := by
  have h := PolyTM.comp₂ (PolyTM.id ea) hxs (PolyTM.listMap (f := fun a b => f (a, b)) hB hf)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_listFlatMap {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} (hB : HasPolySplitter eb) {xs : α → List β} {f : α × β → List γ}
    (hxs : PolyTM ea (encList eb) xs) (hf : PolyTM (encProd ea eb) (encList ec) f) :
    PolyTM ea (encList ec) (fun x => (xs x).flatMap (fun y => f (x, y))) := by
  have h := PolyTM.comp₂ (PolyTM.id ea) hxs (PolyTM.listFlatMap (f := fun a b => f (a, b)) hB hf)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_listFilter {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (hB : HasPolySplitter eb) {xs : α → List β} {pred : α × β → Bool}
    (hxs : PolyTM ea (encList eb) xs) (hp : PolyTM (encProd ea eb) encBool pred) :
    PolyTM ea (encList eb) (fun x => (xs x).filter (fun y => pred (x, y))) := by
  have h := PolyTM.comp₂ (PolyTM.id ea) hxs (PolyTM.listFilter (pred := fun a b => pred (a, b)) hB hp)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawConst {α : Type} {ea : α → List Bool} {b : α → Bool}
    (hb : PolyTM ea encBool b) : PolyTM ea encBits (fun x => rawConstBits (b x)) := by
  have h := PolyTM.comp hb rawConstBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawNot {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (hf : PolyTM ea encBits f) : PolyTM ea encBits (fun x => rawNotBits (f x)) := by
  have h := PolyTM.comp hf rawNotBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawAnd {α : Type} {ea : α → List Bool} {f g : α → List Bool}
    (hf : PolyTM ea encBits f) (hg : PolyTM ea encBits g) :
    PolyTM ea encBits (fun x => rawAndBits (f x) (g x)) := by
  have h := PolyTM.comp (PolyTM.pair hf hg) rawAndBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawOr {α : Type} {ea : α → List Bool} {f g : α → List Bool}
    (hf : PolyTM ea encBits f) (hg : PolyTM ea encBits g) :
    PolyTM ea encBits (fun x => rawOrBits (f x) (g x)) := by
  have h := PolyTM.comp (PolyTM.pair hf hg) rawOrBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawBigAnd {α : Type} {ea : α → List Bool} {fs : α → List (List Bool)}
    (hfs : PolyTM ea (encList encBits) fs) :
    PolyTM ea encBits (fun x => rawBigAndBits (fs x)) := by
  have h := PolyTM.comp hfs rawBigAndBitsE_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawBigOr {α : Type} {ea : α → List Bool} {fs : α → List (List Bool)}
    (hfs : PolyTM ea (encList encBits) fs) :
    PolyTM ea encBits (fun x => vfRawBigOrBits (fs x)) := by
  have h := PolyTM.comp hfs vfRawBigOrBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawAtomEqZero {α : Type} {ea : α → List Bool} {p : α → List RawMonomial}
    (hp : PolyTM ea (encList encRawMonomial) p) :
    PolyTM ea encBits (fun x => rawAtomEqZeroBits (p x)) := by
  have h := PolyTM.comp hp rawAtomEqZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawAtomGeZero {α : Type} {ea : α → List Bool} {p : α → List RawMonomial}
    (hp : PolyTM ea (encList encRawMonomial) p) :
    PolyTM ea encBits (fun x => rawAtomGeZeroBits (p x)) := by
  have h := PolyTM.comp hp rawAtomGeZeroBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfVarRange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfVarRange (fP x)) := by
  have h := PolyTM.comp hP vfVarRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfNRange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfNRange (fP x)) := by
  have h := PolyTM.comp hP vfNRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfN1Range {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfN1Range (fP x)) := by
  have h := PolyTM.comp hP vfN1Range_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfERange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfERange (fP x)) := by
  have h := PolyTM.comp hP vfERange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfE1Range {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfE1Range (fP x)) := by
  have h := PolyTM.comp hP vfE1Range_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfDRange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfDRange (fP x)) := by
  have h := PolyTM.comp hP vfDRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfRRange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfRRange (fP x)) := by
  have h := PolyTM.comp hP vfRRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfTRange {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfTRange (fP x)) := by
  have h := PolyTM.comp hP vfTRange_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfDetBnd {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea encInt (fun x => vfDetBnd (fP x)) := by
  have h := PolyTM.comp hP vfDetBnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfN {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea encNat (fun x => vfN (fP x)) := by
  have h := PolyTM.comp hP vfN_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfW {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea encNat (fun x => vfW (fP x)) := by
  have h := PolyTM.comp hP vfW_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfD {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea encNat (fun x => vfD (fP x)) := by
  have h := PolyTM.comp hP vfD_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOwners {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encNat) (fun x => vfOwners (fP x)) := by
  have h := PolyTM.comp hP vfOwners_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfAllEdges {α : Type} {ea : α → List Bool} {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea (encList encRawIntEdge) (fun x => vfAllEdges (fP x)) := by
  have h := PolyTM.comp hP vfAllEdges_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOff {α : Type} {ea : α → List Bool} (b : ℕ) {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) :
    PolyTM ea encNat (fun x => vfOff b (fP x)) := by
  have h := PolyTM.comp hP (vfOff_polyTM b)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOff1 {α : Type} {ea : α → List Bool} (b : ℕ) {fP : α → RawVFParams}
    (hP : PolyTM ea encRawVFParams fP) {fi : α → ℕ} (hi : PolyTM ea encNat fi) :
    PolyTM ea encNat (fun x => vfOff b (fP x) + fi x) := by
  have h := PolyTM.comp (PolyTM.pair hP hi) (vfOff_add1_polyTM b)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOff1Mul {α : Type} {ea : α → List Bool} (b : ℕ)
    {stride : RawVFParams → ℕ} (hs : PolyTM encRawVFParams encNat stride)
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP) {fi : α → ℕ} (hi : PolyTM ea encNat fi) :
    PolyTM ea encNat (fun x => vfOff b (fP x) + fi x * stride (fP x)) := by
  have h := PolyTM.comp (PolyTM.pair hP hi) (vfOff_add1_mul_polyTM b hs)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOff2 {α : Type} {ea : α → List Bool} (b : ℕ)
    {stride : RawVFParams → ℕ} (hs : PolyTM encRawVFParams encNat stride)
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fi fj : α → ℕ} (hi : PolyTM ea encNat fi) (hj : PolyTM ea encNat fj) :
    PolyTM ea encNat (fun x => vfOff b (fP x) + (fi x * stride (fP x) + fj x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hi hj)) (vfOff_add2_polyTM b hs)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_vfOff2MulW {α : Type} {ea : α → List Bool} (b : ℕ)
    {stride : RawVFParams → ℕ} (hs : PolyTM encRawVFParams encNat stride)
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fi fj : α → ℕ} (hi : PolyTM ea encNat fi) (hj : PolyTM ea encNat fj) :
    PolyTM ea encNat (fun x => vfOff b (fP x) + (fi x * stride (fP x) + fj x) * vfW (fP x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hi hj)) (vfOff_add2_mulW_polyTM b hs)
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawSmConst {α : Type} {ea : α → List Bool} {vr : α → List ℕ} {c : α → ℤ}
    (hvr : PolyTM ea (encList encNat) vr) (hc : PolyTM ea encInt c) :
    PolyTM ea encRawMonomial (fun x => rawSmConstR (vr x) (c x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr hc) rawSmConstR_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawSmLinear {α : Type} {ea : α → List Bool} {vr : α → List ℕ}
    {c : α → ℤ} {v : α → ℕ}
    (hvr : PolyTM ea (encList encNat) vr) (hc : PolyTM ea encInt c) (hv : PolyTM ea encNat v) :
    PolyTM ea encRawMonomial (fun x => rawSmLinearR (vr x) (c x) (v x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hc hv)) rawSmLinearR_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawSmSq {α : Type} {ea : α → List Bool} {vr : α → List ℕ}
    {c : α → ℤ} {v : α → ℕ}
    (hvr : PolyTM ea (encList encNat) vr) (hc : PolyTM ea encInt c) (hv : PolyTM ea encNat v) :
    PolyTM ea encRawMonomial (fun x => rawSmSqR (vr x) (c x) (v x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hc hv)) rawSmSqR_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawVarEqBool {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} {v : α → ℕ} {b : α → Bool}
    (hvr : PolyTM ea (encList encNat) vr) (hv : PolyTM ea encNat v) (hb : PolyTM ea encBool b) :
    PolyTM ea encBits (fun x => rawVarEqBool (vr x) (v x) (b x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hv hb)) rawVarEqBool_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawImp1 {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} {v : α → ℕ} {b : α → Bool} {φ : α → List Bool}
    (hvr : PolyTM ea (encList encNat) vr) (hv : PolyTM ea encNat v)
    (hb : PolyTM ea encBool b) (hφ : PolyTM ea encBits φ) :
    PolyTM ea encBits (fun x => rawImp1Bits (vr x) (v x) (b x) (φ x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair (PolyTM.pair hv hb) hφ)) rawImp1Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawImp2 {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} {v₁ : α → ℕ} {b₁ : α → Bool} {v₂ : α → ℕ} {b₂ : α → Bool} {φ : α → List Bool}
    (hvr : PolyTM ea (encList encNat) vr)
    (hv₁ : PolyTM ea encNat v₁) (hb₁ : PolyTM ea encBool b₁)
    (hv₂ : PolyTM ea encNat v₂) (hb₂ : PolyTM ea encBool b₂)
    (hφ : PolyTM ea encBits φ) :
    PolyTM ea encBits (fun x => rawImp2Bits (vr x) (v₁ x) (b₁ x) (v₂ x) (b₂ x) (φ x)) := by
  have h := PolyTM.comp
    (PolyTM.pair hvr (PolyTM.pair (PolyTM.pair hv₁ hb₁) (PolyTM.pair (PolyTM.pair hv₂ hb₂) hφ)))
    rawImp2Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawImp3 {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} {v₁ : α → ℕ} {b₁ : α → Bool} {v₂ : α → ℕ} {b₂ : α → Bool}
    {v₃ : α → ℕ} {b₃ : α → Bool} {φ : α → List Bool}
    (hvr : PolyTM ea (encList encNat) vr)
    (hv₁ : PolyTM ea encNat v₁) (hb₁ : PolyTM ea encBool b₁)
    (hv₂ : PolyTM ea encNat v₂) (hb₂ : PolyTM ea encBool b₂)
    (hv₃ : PolyTM ea encNat v₃) (hb₃ : PolyTM ea encBool b₃)
    (hφ : PolyTM ea encBits φ) :
    PolyTM ea encBits (fun x => rawImp3Bits (vr x) (v₁ x) (b₁ x) (v₂ x) (b₂ x) (v₃ x) (b₃ x) (φ x)) := by
  have h := PolyTM.comp
    (PolyTM.pair hvr (PolyTM.pair (PolyTM.pair hv₁ hb₁)
      (PolyTM.pair (PolyTM.pair hv₂ hb₂) (PolyTM.pair (PolyTM.pair hv₃ hb₃) hφ))))
    rawImp3Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawImp4 {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} {v₁ : α → ℕ} {b₁ : α → Bool} {v₂ : α → ℕ} {b₂ : α → Bool}
    {v₃ : α → ℕ} {b₃ : α → Bool} {v₄ : α → ℕ} {b₄ : α → Bool} {φ : α → List Bool}
    (hvr : PolyTM ea (encList encNat) vr)
    (hv₁ : PolyTM ea encNat v₁) (hb₁ : PolyTM ea encBool b₁)
    (hv₂ : PolyTM ea encNat v₂) (hb₂ : PolyTM ea encBool b₂)
    (hv₃ : PolyTM ea encNat v₃) (hb₃ : PolyTM ea encBool b₃)
    (hv₄ : PolyTM ea encNat v₄) (hb₄ : PolyTM ea encBool b₄)
    (hφ : PolyTM ea encBits φ) :
    PolyTM ea encBits (fun x =>
      rawImp4Bits (vr x) (v₁ x) (b₁ x) (v₂ x) (b₂ x) (v₃ x) (b₃ x) (v₄ x) (b₄ x) (φ x)) := by
  have h := PolyTM.comp
    (PolyTM.pair hvr (PolyTM.pair (PolyTM.pair hv₁ hb₁)
      (PolyTM.pair (PolyTM.pair hv₂ hb₂) (PolyTM.pair (PolyTM.pair hv₃ hb₃)
        (PolyTM.pair (PolyTM.pair hv₄ hb₄) hφ)))))
    rawImp4Bits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawTwoIntPolyP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fs : α → ℕ} (hs : PolyTM ea encNat fs) :
    PolyTM ea (encList encRawMonomial) (fun x => rawTwoIntPolyP (fP x) (fs x)) := by
  have h := PolyTM.comp (PolyTM.pair hP hs) rawTwoIntPolyP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawPolyMulR {α : Type} {ea : α → List Bool}
    {vr : α → List ℕ} (hvr : PolyTM ea (encList encNat) vr)
    {fp fq : α → List RawMonomial} (hp : PolyTM ea (encList encRawMonomial) fp)
    (hq : PolyTM ea (encList encRawMonomial) fq) :
    PolyTM ea (encList encRawMonomial) (fun x => rawPolyMulR (vr x) (fp x) (fq x)) := by
  have h := PolyTM.comp (PolyTM.pair hvr (PolyTM.pair hp hq)) rawPolyMulR_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawPolySum {α : Type} {ea : α → List Bool}
    {fps : α → List (List RawMonomial)} (hps : PolyTM ea (encList (encList encRawMonomial)) fps) :
    PolyTM ea (encList encRawMonomial) (fun x => rawPolySum (fps x)) := by
  have h := PolyTM.comp hps rawPolySum_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawSlotLinEqP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fl : α → ℕ} (hl : PolyTM ea encNat fl)
    {ft : α → List (ℤ × ℕ)} (ht : PolyTM ea (encList (encProd encInt encNat)) ft)
    {fc : α → ℤ} (hc : PolyTM ea encInt fc) :
    PolyTM ea encBits (fun x => rawSlotLinEqP (fP x) (fl x) (ft x) (fc x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hl (PolyTM.pair ht hc))) rawSlotLinEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawIntMulEqP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fa fb fc : α → ℕ} (ha : PolyTM ea encNat fa) (hb : PolyTM ea encNat fb) (hc : PolyTM ea encNat fc) :
    PolyTM ea encBits (fun x => rawIntMulEqP (fP x) (fa x) (fb x) (fc x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair ha (PolyTM.pair hb hc))) rawIntMulEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawIntSumMulEqP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fp : α → List (ℕ × ℕ)} (hp : PolyTM ea (encList (encProd encNat encNat)) fp)
    {fs : α → Bool} (hs : PolyTM ea encBool fs)
    {fr : α → ℕ} (hr : PolyTM ea encNat fr) :
    PolyTM ea encBits (fun x => rawIntSumMulEqP (fP x) (fp x) (fs x) (fr x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hp (PolyTM.pair hs hr))) rawIntSumMulEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawIntSumMulSubProdEqP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fp : α → List (ℕ × ℕ)} (hp : PolyTM ea (encList (encProd encNat encNat)) fp)
    {fa fb fr : α → ℕ} (ha : PolyTM ea encNat fa) (hb : PolyTM ea encNat fb) (hr : PolyTM ea encNat fr) :
    PolyTM ea encBits (fun x => rawIntSumMulSubProdEqP (fP x) (fp x) (fa x) (fb x) (fr x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hp (PolyTM.pair ha (PolyTM.pair hb hr))))
    rawIntSumMulSubProdEqP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawIntBoundsP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {flo fhi : α → ℤ} (hlo : PolyTM ea encInt flo) (hhi : PolyTM ea encInt fhi)
    {fs : α → ℕ} (hs : PolyTM ea encNat fs) :
    PolyTM ea encBits (fun x => rawIntBoundsP (fP x) (flo x) (fhi x) (fs x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair (PolyTM.pair hlo hhi) hs)) rawIntBoundsP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma fb_rawRowLenProdPolyP {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fb : α → ℕ} (hb : PolyTM ea encNat fb) :
    PolyTM ea (encList encRawMonomial) (fun x => rawRowLenProdPolyP (fP x) (fb x)) := by
  have h := PolyTM.comp (PolyTM.pair hP hb) rawRowLenProdPolyP_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

end Helpers

/-! ## Section 1: `rawCertLinearFs` -/

section CertLinear

def rawCertLinearFs (P : RawVFParams) : List (List Bool) :=
  let detBnd := vfDetBnd P
  let aiFs := (vfDRange P).flatMap fun k =>
    (vfDRange P).flatMap fun l =>
      (vfRRange P).map fun r =>
        rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
          (rawSlotLinEqP P (rawAIBase P k l) [(1, rawABase P r l)] 0)
  let biFs := (vfDRange P).flatMap fun k =>
    (vfNRange P).flatMap fun m =>
      (vfRRange P).map fun r =>
        rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
          (rawSlotLinEqP P (rawBIBase P k m) [(1, rawBBase P r m)] 0)
  let deltaBndF := [rawIntBoundsP P 1 detBnd (rawDeltaBase P)]
  let cBndFs := (vfDRange P).flatMap fun k =>
    (vfDRange P).map fun l =>
      rawIntBoundsP P (-detBnd) detBnd (rawCBase P k l)
  let cAiFs := (vfDRange P).flatMap fun k =>
    (vfDRange P).map fun l =>
      let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawAIBase P s l)
      if k == l then rawIntSumMulEqP P pairs true (rawDeltaBase P)
      else
        let lhs := rawPolySum (pairs.map fun (sA, sB) =>
          rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P sA) (rawTwoIntPolyP P sB))
        rawAtomEqZeroBits lhs
  let cbFs := (vfDRange P).flatMap fun k =>
    (vfNRange P).map fun m =>
      let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawBIBase P s m)
      rawIntSumMulEqP P pairs true (rawCBBase P k m)
  let xFs := (vfDRange P).flatMap fun k =>
    (vfNRange P).map fun m =>
      rawIntMulEqP P (rawCBBase P k m) (rawOtherNsBase P m) (rawXBase P k m)
  let dbFs := (vfRRange P).flatMap fun r =>
    (vfNRange P).map fun m =>
      rawIntMulEqP P (rawDeltaBase P) (rawBBase P r m) (rawDBBase P r m)
  let wFs := (vfRRange P).flatMap fun r =>
    (vfNRange P).map fun m =>
      let pairs := (vfDRange P).map fun k => (rawABase P r k, rawXBase P k m)
      rawIntSumMulSubProdEqP P pairs (rawDBBase P r m) (rawOtherNsBase P m) (rawWBase P r m)
  aiFs ++ biFs ++ deltaBndF ++ cBndFs ++ cAiFs ++ cbFs ++ xFs ++ dbFs ++ wFs

private lemma certLinear_aiFs_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfDRange P).flatMap fun k =>
        (vfDRange P).flatMap fun l =>
          (vfRRange P).map fun r =>
            rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
              (rawSlotLinEqP P (rawAIBase P k l) [(1, rawABase P r l)] 0)) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hrStep : PolyTM E3 encBits (fun t =>
      let P := t.1.1.1; let k := t.1.1.2; let l := t.1.2; let r := t.2
      rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
        (rawSlotLinEqP P (rawAIBase P k l) [(1, rawABase P r l)] 0)) := by
    have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hk : PolyTM E3 encNat (fun t => t.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hl : PolyTM E3 encNat (fun t => t.1.2) :=
      PolyTM.snd_of PolyTM.fst
    have hr : PolyTM E3 encNat Prod.snd := PolyTM.snd
    have hsel := fb_vfOff2 8 vfRefRows_polyTM hP hk hr
    have hai := fb_vfOff2MulW 25 vfD_polyTM hP hk hl
    have ha := fb_vfOff2MulW 23 vfD_polyTM hP hr hl
    have hterms := fb_listSing (encProd encInt encNat) (PolyTM.pair (PolyTM.const E3 encInt 1) ha)
    exact fb_rawImp1 (fb_vfVarRange hP) hsel (PolyTM.const E3 encBool true)
      (fb_rawSlotLinEqP hP hai hterms (PolyTM.const E3 encInt 0))
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hlStep := fb_listMap splitEncNat (fb_vfRRange hP2) hrStep
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hkStep := fb_listFlatMap splitEncNat (fb_vfDRange hP1) hlStep
  exact fb_listFlatMap splitEncNat vfDRange_polyTM hkStep

private lemma certLinear_biFs_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfDRange P).flatMap fun k =>
        (vfNRange P).flatMap fun m =>
          (vfRRange P).map fun r =>
            rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
              (rawSlotLinEqP P (rawBIBase P k m) [(1, rawBBase P r m)] 0)) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hrStep : PolyTM E3 encBits (fun t =>
      let P := t.1.1.1; let k := t.1.1.2; let m := t.1.2; let r := t.2
      rawImp1Bits (vfVarRange P) (rawSelectIVar P k r) true
        (rawSlotLinEqP P (rawBIBase P k m) [(1, rawBBase P r m)] 0)) := by
    have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hk : PolyTM E3 encNat (fun t => t.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hm : PolyTM E3 encNat (fun t => t.1.2) :=
      PolyTM.snd_of PolyTM.fst
    have hr : PolyTM E3 encNat Prod.snd := PolyTM.snd
    have hsel := fb_vfOff2 8 vfRefRows_polyTM hP hk hr
    have hbi := fb_vfOff2MulW 26 vfN_polyTM hP hk hm
    have hb := fb_vfOff2MulW 24 vfN_polyTM hP hr hm
    have hterms := fb_listSing (encProd encInt encNat) (PolyTM.pair (PolyTM.const E3 encInt 1) hb)
    exact fb_rawImp1 (fb_vfVarRange hP) hsel (PolyTM.const E3 encBool true)
      (fb_rawSlotLinEqP hP hbi hterms (PolyTM.const E3 encInt 0))
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hmStep := fb_listMap splitEncNat (fb_vfRRange hP2) hrStep
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hkStep := fb_listFlatMap splitEncNat (fb_vfNRange hP1) hmStep
  exact fb_listFlatMap splitEncNat vfDRange_polyTM hkStep

private lemma certLinear_deltaCBndFs_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      [rawIntBoundsP P 1 (vfDetBnd P) (rawDeltaBase P)] ++
      ((vfDRange P).flatMap fun k =>
        (vfDRange P).map fun l =>
          rawIntBoundsP P (-(vfDetBnd P)) (vfDetBnd P) (rawCBase P k l))) := by
  have hdelta := fb_listSing encBits
    (fb_rawIntBoundsP (PolyTM.id _) (PolyTM.const _ encInt 1) vfDetBnd_polyTM (vfOff_polyTM 27))
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  have hlStep : PolyTM E2 encBits (fun t =>
      rawIntBoundsP t.1.1 (-(vfDetBnd t.1.1)) (vfDetBnd t.1.1) (rawCBase t.1.1 t.1.2 t.2)) := by
    have hP : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hk : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hl : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hdet := fb_vfDetBnd hP
    have hnegDet : PolyTM E2 encInt (fun t => -(vfDetBnd t.1.1)) := by
      have h := PolyTM.comp hdet PolyTM.intNeg
      exact PolyTM.of_eq (fun _ => rfl) h
    have hc := fb_vfOff2MulW 28 vfD_polyTM hP hk hl
    exact fb_rawIntBoundsP hP hnegDet hdet hc
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hkStep := fb_listMap splitEncNat (fb_vfDRange hP1) hlStep
  have hcBnd := fb_listFlatMap splitEncNat vfDRange_polyTM hkStep
  exact fb_listAppend encBits hdelta hcBnd

private lemma certLinear_cAiFs_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfDRange P).flatMap fun k =>
        (vfDRange P).map fun l =>
          let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawAIBase P s l)
          if k == l then rawIntSumMulEqP P pairs true (rawDeltaBase P)
          else
            let lhs := rawPolySum (pairs.map fun (sA, sB) =>
              rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P sA) (rawTwoIntPolyP P sB))
            rawAtomEqZeroBits lhs) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hpairsStep : PolyTM E3 (encProd encNat encNat) (fun t =>
      (rawCBase t.1.1.1 t.1.1.2 t.2, rawAIBase t.1.1.1 t.2 t.1.2)) := by
    have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hk : PolyTM E3 encNat (fun t => t.1.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hl : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hs : PolyTM E3 encNat Prod.snd := PolyTM.snd
    exact PolyTM.pair (fb_vfOff2MulW 28 vfD_polyTM hP hk hs) (fb_vfOff2MulW 25 vfD_polyTM hP hs hl)
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hpairs : PolyTM E2 (encList (encProd encNat encNat)) (fun q =>
      (vfDRange q.1.1).map fun s => (rawCBase q.1.1 q.1.2 s, rawAIBase q.1.1 s q.2)) :=
    fb_listMap splitEncNat (fb_vfDRange hP2) hpairsStep
  have hlStep : PolyTM E2 encBits (fun q =>
      let P := q.1.1; let k := q.1.2; let l := q.2
      let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawAIBase P s l)
      if k == l then rawIntSumMulEqP P pairs true (rawDeltaBase P)
      else
        let lhs := rawPolySum (pairs.map fun (sA, sB) =>
          rawPolyMulR (vfVarRange P) (rawTwoIntPolyP P sA) (rawTwoIntPolyP P sB))
        rawAtomEqZeroBits lhs) := by
    have hk : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have hl : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hthen := fb_rawIntSumMulEqP hP2 hpairs (PolyTM.const E2 encBool true) (fb_vfOff 27 hP2)
    let EM := encProd E2 (encProd encNat encNat)
    have hmulStep : PolyTM EM (encList encRawMonomial) (fun t =>
        rawPolyMulR (vfVarRange t.1.1.1) (rawTwoIntPolyP t.1.1.1 t.2.1) (rawTwoIntPolyP t.1.1.1 t.2.2)) := by
      have qFst : PolyTM EM E2 Prod.fst := PolyTM.fst
      have qP : PolyTM EM encRawVFParams (fun t => t.1.1.1) := by
        have h := PolyTM.comp qFst hP2
        exact PolyTM.of_eq (fun _ => rfl) h
      have qA : PolyTM EM encNat (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
      have qB : PolyTM EM encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
      exact fb_rawPolyMulR (fb_vfVarRange qP) (fb_rawTwoIntPolyP qP qA) (fb_rawTwoIntPolyP qP qB)
    have hmap := fb_listMap (HasPolySplitter.prod splitEncNat) hpairs hmulStep
    have helse := fb_rawAtomEqZero (fb_rawPolySum hmap)
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite (fb_natBeq hk hl) hthen helse)
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hkStep := fb_listMap splitEncNat (fb_vfDRange hP1) hlStep
  exact fb_listFlatMap splitEncNat vfDRange_polyTM hkStep

private lemma certLinear_cbXDbWFs_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfDRange P).flatMap fun k =>
        (vfNRange P).map fun m =>
          let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawBIBase P s m)
          rawIntSumMulEqP P pairs true (rawCBBase P k m)) ++
      ((vfDRange P).flatMap fun k =>
        (vfNRange P).map fun m =>
          rawIntMulEqP P (rawCBBase P k m) (rawOtherNsBase P m) (rawXBase P k m)) ++
      ((vfRRange P).flatMap fun r =>
        (vfNRange P).map fun m =>
          rawIntMulEqP P (rawDeltaBase P) (rawBBase P r m) (rawDBBase P r m)) ++
      ((vfRRange P).flatMap fun r =>
        (vfNRange P).map fun m =>
          let pairs := (vfDRange P).map fun k => (rawABase P r k, rawXBase P k m)
          rawIntSumMulSubProdEqP P pairs (rawDBBase P r m) (rawOtherNsBase P m) (rawWBase P r m))) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hcb : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfDRange P).flatMap fun k =>
        (vfNRange P).map fun m =>
          let pairs := (vfDRange P).map fun s => (rawCBase P k s, rawBIBase P s m)
          rawIntSumMulEqP P pairs true (rawCBBase P k m)) := by
    have hpStep : PolyTM E3 (encProd encNat encNat) (fun t =>
        (rawCBase t.1.1.1 t.1.1.2 t.2, rawBIBase t.1.1.1 t.2 t.1.2)) := by
      have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hk : PolyTM E3 encNat (fun t => t.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hm : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hs : PolyTM E3 encNat Prod.snd := PolyTM.snd
      exact PolyTM.pair (fb_vfOff2MulW 28 vfD_polyTM hP hk hs) (fb_vfOff2MulW 26 vfN_polyTM hP hs hm)
    have hmStep : PolyTM E2 encBits (fun q =>
        let pairs := (vfDRange q.1.1).map fun s => (rawCBase q.1.1 q.1.2 s, rawBIBase q.1.1 s q.2)
        rawIntSumMulEqP q.1.1 pairs true (rawCBBase q.1.1 q.1.2 q.2)) := by
      have hk : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
      have hm : PolyTM E2 encNat Prod.snd := PolyTM.snd
      have hpairs := fb_listMap splitEncNat (fb_vfDRange hP2) hpStep
      have hcbSlot := fb_vfOff2MulW 29 vfN_polyTM hP2 hk hm
      exact fb_rawIntSumMulEqP hP2 hpairs (PolyTM.const E2 encBool true) hcbSlot
    exact fb_listFlatMap splitEncNat vfDRange_polyTM (fb_listMap splitEncNat (fb_vfNRange hP1) hmStep)
  have hx : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfDRange P).flatMap fun k =>
        (vfNRange P).map fun m =>
          rawIntMulEqP P (rawCBBase P k m) (rawOtherNsBase P m) (rawXBase P k m)) := by
    have hmStep : PolyTM E2 encBits (fun q =>
        rawIntMulEqP q.1.1 (rawCBBase q.1.1 q.1.2 q.2) (rawOtherNsBase q.1.1 q.2) (rawXBase q.1.1 q.1.2 q.2)) := by
      have hk : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
      have hm : PolyTM E2 encNat Prod.snd := PolyTM.snd
      exact fb_rawIntMulEqP hP2
        (fb_vfOff2MulW 29 vfN_polyTM hP2 hk hm)
        (fb_vfOff1Mul 22 vfW_polyTM hP2 hm)
        (fb_vfOff2MulW 30 vfN_polyTM hP2 hk hm)
    exact fb_listFlatMap splitEncNat vfDRange_polyTM (fb_listMap splitEncNat (fb_vfNRange hP1) hmStep)
  have hdb : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfRRange P).flatMap fun r =>
        (vfNRange P).map fun m =>
          rawIntMulEqP P (rawDeltaBase P) (rawBBase P r m) (rawDBBase P r m)) := by
    have hmStep : PolyTM E2 encBits (fun q =>
        rawIntMulEqP q.1.1 (rawDeltaBase q.1.1) (rawBBase q.1.1 q.1.2 q.2) (rawDBBase q.1.1 q.1.2 q.2)) := by
      have hr : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
      have hm : PolyTM E2 encNat Prod.snd := PolyTM.snd
      exact fb_rawIntMulEqP hP2
        (fb_vfOff 27 hP2)
        (fb_vfOff2MulW 24 vfN_polyTM hP2 hr hm)
        (fb_vfOff2MulW 31 vfN_polyTM hP2 hr hm)
    exact fb_listFlatMap splitEncNat vfRRange_polyTM (fb_listMap splitEncNat (fb_vfNRange hP1) hmStep)
  have hw : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfRRange P).flatMap fun r =>
        (vfNRange P).map fun m =>
          let pairs := (vfDRange P).map fun k => (rawABase P r k, rawXBase P k m)
          rawIntSumMulSubProdEqP P pairs (rawDBBase P r m) (rawOtherNsBase P m) (rawWBase P r m)) := by
    have hpStep : PolyTM E3 (encProd encNat encNat) (fun t =>
        (rawABase t.1.1.1 t.1.1.2 t.2, rawXBase t.1.1.1 t.2 t.1.2)) := by
      have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hr : PolyTM E3 encNat (fun t => t.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hm : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hk : PolyTM E3 encNat Prod.snd := PolyTM.snd
      exact PolyTM.pair (fb_vfOff2MulW 23 vfD_polyTM hP hr hk) (fb_vfOff2MulW 30 vfN_polyTM hP hk hm)
    have hmStep : PolyTM E2 encBits (fun q =>
        let pairs := (vfDRange q.1.1).map fun k => (rawABase q.1.1 q.1.2 k, rawXBase q.1.1 k q.2)
        rawIntSumMulSubProdEqP q.1.1 pairs (rawDBBase q.1.1 q.1.2 q.2) (rawOtherNsBase q.1.1 q.2)
          (rawWBase q.1.1 q.1.2 q.2)) := by
      have hr : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
      have hm : PolyTM E2 encNat Prod.snd := PolyTM.snd
      have hpairs := fb_listMap splitEncNat (fb_vfDRange hP2) hpStep
      exact fb_rawIntSumMulSubProdEqP hP2 hpairs
        (fb_vfOff2MulW 31 vfN_polyTM hP2 hr hm)
        (fb_vfOff1Mul 22 vfW_polyTM hP2 hm)
        (fb_vfOff2MulW 32 vfN_polyTM hP2 hr hm)
    exact fb_listFlatMap splitEncNat vfRRange_polyTM (fb_listMap splitEncNat (fb_vfNRange hP1) hmStep)
  exact fb_listAppend encBits (fb_listAppend encBits (fb_listAppend encBits hcb hx) hdb) hw

lemma rawCertLinearFs_polyTM : PolyTM encRawVFParams (encList encBits) rawCertLinearFs := by
  have h1 := fb_listAppend encBits certLinear_aiFs_polyTM certLinear_biFs_polyTM
  have h2 := fb_listAppend encBits h1 certLinear_deltaCBndFs_polyTM
  have h3 := fb_listAppend encBits h2 certLinear_cAiFs_polyTM
  have h4 := fb_listAppend encBits h3 certLinear_cbXDbWFs_polyTM
  exact PolyTM.of_eq (fun P => by simp only [rawCertLinearFs, List.append_assoc]) h4

end CertLinear

/-! ## Section 2: `rawYTreeFs` -/

section YTree

def rawYTreeFs (P : RawVFParams) : List (List Bool) :=
  let nonnegFs := (vfNRange P).flatMap fun m =>
    (vfTRange P).map fun t =>
      rawAtomGeZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t)]
  let rootFs := (vfTRange P).map fun t =>
    rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P 0 t), rawSmConstR (vfVarRange P) (-1)]
  let nonRootFs := ((vfNRange P).filter fun m => decide (m ≠ 0)).flatMap fun m =>
    [rawVarEqBool (vfVarRange P) (rawDepthVar P m 0) false] ++
    ((vfN1Range P).flatMap fun k =>
      let dVal := k + 1
      let prefixFs := ((vfTRange P).filter fun t => decide (t < 2 * k)).flatMap fun t =>
        (vfNRange P).map fun p =>
          rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawParentVar P m p) true
            (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
              rawSmLinearR (vfVarRange P) (-1) (rawYVar P p t)])
      let pEdgeFs := (vfERange P).map fun αp =>
        let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αp (0, 0))).normSq : ℤ)
        rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawPEdgeVar P m αp) true
          (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k)),
            rawSmConstR (vfVarRange P) (-nsq)])
      let cEdgeFs := (vfERange P).map fun αc =>
        let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αc (0, 0))).normSq : ℤ)
        rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawCEdgeVar P m αc) true
          (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k + 1)),
            rawSmConstR (vfVarRange P) (-nsq)])
      let suffixFs := ((vfTRange P).filter fun t => decide (2 * k + 2 ≤ t)).map fun t =>
        rawImp1Bits (vfVarRange P) (rawDepthVar P m dVal) true
          (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
            rawSmConstR (vfVarRange P) (-1)])
      prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs)
  nonnegFs ++ rootFs ++ nonRootFs

private lemma yTree_nonnegRoot_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfNRange P).flatMap fun m =>
        (vfTRange P).map fun t =>
          rawAtomGeZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t)]) ++
      ((vfTRange P).map fun t =>
        rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P 0 t), rawSmConstR (vfVarRange P) (-1)])) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have htStep : PolyTM E2 encBits (fun t =>
      rawAtomGeZeroBits [rawSmLinearR (vfVarRange t.1.1) 1 (rawYVar t.1.1 t.1.2 t.2)]) := by
    have hP : PolyTM E2 encRawVFParams (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hm : PolyTM E2 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have ht : PolyTM E2 encNat Prod.snd := PolyTM.snd
    have hy := fb_vfOff2 33 vfT_polyTM hP hm ht
    exact fb_rawAtomGeZero (fb_listSing encRawMonomial
      (fb_rawSmLinear (fb_vfVarRange hP) (PolyTM.const E2 encInt 1) hy))
  have hnonneg := fb_listFlatMap splitEncNat vfNRange_polyTM (fb_listMap splitEncNat (fb_vfTRange hP1) htStep)
  have hrootStep : PolyTM E1 encBits (fun q =>
      rawAtomEqZeroBits [rawSmLinearR (vfVarRange q.1) 1 (rawYVar q.1 0 q.2), rawSmConstR (vfVarRange q.1) (-1)]) := by
    have ht : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hvr := fb_vfVarRange hP1
    have hy := fb_vfOff2 33 vfT_polyTM hP1 (PolyTM.const E1 encNat 0) ht
    have hm1 := fb_rawSmLinear hvr (PolyTM.const E1 encInt 1) hy
    have hm2 := fb_rawSmConst hvr (PolyTM.const E1 encInt (-1))
    exact fb_rawAtomEqZero (vf_listCons hm1 (fb_listSing encRawMonomial hm2))
  have hroot := fb_listMap splitEncNat vfTRange_polyTM hrootStep
  exact fb_listAppend encBits hnonneg hroot

private lemma yTree_edgeSq_polyTM (isChild : Bool) :
    PolyTM (encProd (encProd encRawVFParams encNat) encNat) (encList encBits) (fun q =>
      let P := q.1.1; let m := q.1.2; let k := q.2; let dVal := k + 1
      (vfERange P).map fun α =>
        let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD α (0, 0))).normSq : ℤ)
        rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true
          (if isChild then rawCEdgeVar P m α else rawPEdgeVar P m α) true
          (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (if isChild then 2 * k + 1 else 2 * k)),
            rawSmConstR (vfVarRange P) (-nsq)])) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hαStep : PolyTM E3 encBits (fun t =>
      let P := t.1.1.1; let m := t.1.1.2; let k := t.1.2; let dVal := k + 1; let α := t.2
      let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD α (0, 0))).normSq : ℤ)
      rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true
        (if isChild then rawCEdgeVar P m α else rawPEdgeVar P m α) true
        (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (if isChild then 2 * k + 1 else 2 * k)),
          rawSmConstR (vfVarRange P) (-nsq)])) := by
    have hP : PolyTM E3 encRawVFParams (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hm : PolyTM E3 encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hk : PolyTM E3 encNat (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hα : PolyTM E3 encNat Prod.snd := PolyTM.snd
    have hdVal := fb_natAdd hk (PolyTM.const E3 encNat 1)
    have hvr := fb_vfVarRange hP
    have hdep := fb_vfOff2 2 vfN_polyTM hP hm hdVal
    have hedge := fb_vfOff2 (if isChild then 4 else 3) vfM_polyTM hP hm hα
    have h2k : PolyTM E3 encNat (fun t => 2 * t.1.2) := by
      have h := PolyTM.comp₂ (PolyTM.const E3 encNat 2) hk PolyTM.natMul
      exact PolyTM.of_eq (fun _ => rfl) h
    have htIdx : PolyTM E3 encNat (fun t => if isChild then 2 * t.1.2 + 1 else 2 * t.1.2) := by
      cases isChild
      · exact h2k
      · exact fb_natAdd h2k (PolyTM.const E3 encNat 1)
    have hy := fb_vfOff2 33 vfT_polyTM hP hm htIdx
    have hrawE : PolyTM E3 encRawIntEdge (fun t => (vfAllEdges t.1.1.1).getD t.2 (0, 0)) := by
      have h := PolyTM.comp₂ (fb_vfAllEdges hP) hα (PolyTM.listGetD splitEncRawIntEdge (0, 0))
      exact PolyTM.of_eq (fun _ => rfl) h
    have hnsq : PolyTM E3 encInt (fun t => ((rawEdgeVec ((vfAllEdges t.1.1.1).getD t.2 (0, 0))).normSq : ℤ)) := by
      have h := PolyTM.comp (PolyTM.comp (PolyTM.comp hrawE rawEdgeVec_polyTM) PolyTM.gIntNormSq) PolyTM.intOfNat
      exact PolyTM.of_eq (fun _ => rfl) h
    have hnegNsq : PolyTM E3 encInt (fun t => -((rawEdgeVec ((vfAllEdges t.1.1.1).getD t.2 (0, 0))).normSq : ℤ)) := by
      have h := PolyTM.comp hnsq PolyTM.intNeg
      exact PolyTM.of_eq (fun _ => rfl) h
    have hsqM := fb_rawSmSq hvr (PolyTM.const E3 encInt 1) hy
    have hcM := fb_rawSmConst hvr hnegNsq
    have hatom := fb_rawAtomEqZero (vf_listCons hsqM (fb_listSing encRawMonomial hcM))
    have hres := fb_rawImp2 hvr hdep (PolyTM.const E3 encBool true) hedge (PolyTM.const E3 encBool true) hatom
    refine PolyTM.of_eq (fun t => ?_) hres
    cases isChild <;> rfl
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  exact fb_listMap splitEncNat (fb_vfERange hP2) hαStep

private lemma yTree_nonRoot_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfNRange P).filter fun m => decide (m ≠ 0)).flatMap fun m =>
        [rawVarEqBool (vfVarRange P) (rawDepthVar P m 0) false] ++
        ((vfN1Range P).flatMap fun k =>
          let dVal := k + 1
          let prefixFs := ((vfTRange P).filter fun t => decide (t < 2 * k)).flatMap fun t =>
            (vfNRange P).map fun p =>
              rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawParentVar P m p) true
                (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
                  rawSmLinearR (vfVarRange P) (-1) (rawYVar P p t)])
          let pEdgeFs := (vfERange P).map fun αp =>
            let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αp (0, 0))).normSq : ℤ)
            rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawPEdgeVar P m αp) true
              (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k)),
                rawSmConstR (vfVarRange P) (-nsq)])
          let cEdgeFs := (vfERange P).map fun αc =>
            let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αc (0, 0))).normSq : ℤ)
            rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawCEdgeVar P m αc) true
              (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k + 1)),
                rawSmConstR (vfVarRange P) (-nsq)])
          let suffixFs := ((vfTRange P).filter fun t => decide (2 * k + 2 ≤ t)).map fun t =>
            rawImp1Bits (vfVarRange P) (rawDepthVar P m dVal) true
              (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
                rawSmConstR (vfVarRange P) (-1)])
          prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs)) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  let E4 := encProd E3 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hP3 : PolyTM E3 encRawVFParams (fun u => u.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hprefixFs : PolyTM E2 (encList encBits) (fun q =>
      let P := q.1.1; let m := q.1.2; let k := q.2; let dVal := k + 1
      ((vfTRange P).filter fun t => decide (t < 2 * k)).flatMap fun t =>
        (vfNRange P).map fun p =>
          rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawParentVar P m p) true
            (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
              rawSmLinearR (vfVarRange P) (-1) (rawYVar P p t)])) := by
    have hpStep : PolyTM E4 encBits (fun u =>
        let P := u.1.1.1.1; let m := u.1.1.1.2; let k := u.1.1.2; let t := u.1.2; let p := u.2
        rawImp2Bits (vfVarRange P) (rawDepthVar P m (k + 1)) true (rawParentVar P m p) true
          (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
            rawSmLinearR (vfVarRange P) (-1) (rawYVar P p t)])) := by
      have hP : PolyTM E4 encRawVFParams (fun u => u.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hm : PolyTM E4 encNat (fun u => u.1.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hk : PolyTM E4 encNat (fun u => u.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have ht : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have hp : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hvr := fb_vfVarRange hP
      have hdep := fb_vfOff2 2 vfN_polyTM hP hm (fb_natAdd hk (PolyTM.const E4 encNat 1))
      have hpar := fb_vfOff2 1 vfN_polyTM hP hm hp
      have hym := fb_vfOff2 33 vfT_polyTM hP hm ht
      have hyp := fb_vfOff2 33 vfT_polyTM hP hp ht
      have hatom := fb_rawAtomEqZero (vf_listCons (fb_rawSmLinear hvr (PolyTM.const E4 encInt 1) hym)
        (fb_listSing encRawMonomial (fb_rawSmLinear hvr (PolyTM.const E4 encInt (-1)) hyp)))
      exact fb_rawImp2 hvr hdep (PolyTM.const E4 encBool true) hpar (PolyTM.const E4 encBool true) hatom
    have htStep := fb_listMap splitEncNat (fb_vfNRange hP3) hpStep
    have hk3 : PolyTM E3 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
    have ht3 : PolyTM E3 encNat Prod.snd := PolyTM.snd
    have h2k3 : PolyTM E3 encNat (fun u => 2 * u.1.2) := by
      have h := PolyTM.comp₂ (PolyTM.const E3 encNat 2) hk3 PolyTM.natMul
      exact PolyTM.of_eq (fun _ => rfl) h
    have htFilt := fb_listFilter splitEncNat (fb_vfTRange hP2) (fb_natBlt ht3 h2k3)
    exact fb_listFlatMap splitEncNat htFilt htStep
  have hsuffixFs : PolyTM E2 (encList encBits) (fun q =>
      let P := q.1.1; let m := q.1.2; let k := q.2; let dVal := k + 1
      ((vfTRange P).filter fun t => decide (2 * k + 2 ≤ t)).map fun t =>
        rawImp1Bits (vfVarRange P) (rawDepthVar P m dVal) true
          (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
            rawSmConstR (vfVarRange P) (-1)])) := by
    have htStep : PolyTM E3 encBits (fun u =>
        let P := u.1.1.1; let m := u.1.1.2; let k := u.1.2; let t := u.2
        rawImp1Bits (vfVarRange P) (rawDepthVar P m (k + 1)) true
          (rawAtomEqZeroBits [rawSmLinearR (vfVarRange P) 1 (rawYVar P m t),
            rawSmConstR (vfVarRange P) (-1)])) := by
      have hm : PolyTM E3 encNat (fun u => u.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hk : PolyTM E3 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have ht : PolyTM E3 encNat Prod.snd := PolyTM.snd
      have hvr := fb_vfVarRange hP3
      have hdep := fb_vfOff2 2 vfN_polyTM hP3 hm (fb_natAdd hk (PolyTM.const E3 encNat 1))
      have hym := fb_vfOff2 33 vfT_polyTM hP3 hm ht
      have hatom := fb_rawAtomEqZero (vf_listCons (fb_rawSmLinear hvr (PolyTM.const E3 encInt 1) hym)
        (fb_listSing encRawMonomial (fb_rawSmConst hvr (PolyTM.const E3 encInt (-1)))))
      exact fb_rawImp1 hvr hdep (PolyTM.const E3 encBool true) hatom
    have hk3 : PolyTM E3 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
    have ht3 : PolyTM E3 encNat Prod.snd := PolyTM.snd
    have h2k3 : PolyTM E3 encNat (fun u => 2 * u.1.2) := by
      have h := PolyTM.comp₂ (PolyTM.const E3 encNat 2) hk3 PolyTM.natMul
      exact PolyTM.of_eq (fun _ => rfl) h
    have htFilt := fb_listFilter splitEncNat (fb_vfTRange hP2)
      (fb_natBle (fb_natAdd h2k3 (PolyTM.const E3 encNat 2)) ht3)
    exact fb_listMap splitEncNat htFilt htStep
  have hpEdgeFs : PolyTM E2 (encList encBits) (fun q =>
      let P := q.1.1; let m := q.1.2; let k := q.2; let dVal := k + 1
      (vfERange P).map fun αp =>
        let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αp (0, 0))).normSq : ℤ)
        rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawPEdgeVar P m αp) true
          (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k)),
            rawSmConstR (vfVarRange P) (-nsq)])) :=
    PolyTM.of_eq (fun _ => rfl) (yTree_edgeSq_polyTM false)
  have hcEdgeFs : PolyTM E2 (encList encBits) (fun q =>
      let P := q.1.1; let m := q.1.2; let k := q.2; let dVal := k + 1
      (vfERange P).map fun αc =>
        let nsq : ℤ := ((rawEdgeVec ((vfAllEdges P).getD αc (0, 0))).normSq : ℤ)
        rawImp2Bits (vfVarRange P) (rawDepthVar P m dVal) true (rawCEdgeVar P m αc) true
          (rawAtomEqZeroBits [rawSmSqR (vfVarRange P) 1 (rawYVar P m (2 * k + 1)),
            rawSmConstR (vfVarRange P) (-nsq)])) :=
    PolyTM.of_eq (fun _ => rfl) (yTree_edgeSq_polyTM true)
  have hkStep := fb_listAppend encBits
    (fb_listAppend encBits (fb_listAppend encBits hprefixFs hpEdgeFs) hcEdgeFs) hsuffixFs
  have hmStep : PolyTM E1 (encList encBits) (fun q =>
      [rawVarEqBool (vfVarRange q.1) (rawDepthVar q.1 q.2 0) false] ++
      ((vfN1Range q.1).flatMap fun k =>
        let dVal := k + 1
        let prefixFs := ((vfTRange q.1).filter fun t => decide (t < 2 * k)).flatMap fun t =>
          (vfNRange q.1).map fun p =>
            rawImp2Bits (vfVarRange q.1) (rawDepthVar q.1 q.2 dVal) true (rawParentVar q.1 q.2 p) true
              (rawAtomEqZeroBits [rawSmLinearR (vfVarRange q.1) 1 (rawYVar q.1 q.2 t),
                rawSmLinearR (vfVarRange q.1) (-1) (rawYVar q.1 p t)])
        let pEdgeFs := (vfERange q.1).map fun αp =>
          let nsq : ℤ := ((rawEdgeVec ((vfAllEdges q.1).getD αp (0, 0))).normSq : ℤ)
          rawImp2Bits (vfVarRange q.1) (rawDepthVar q.1 q.2 dVal) true (rawPEdgeVar q.1 q.2 αp) true
            (rawAtomEqZeroBits [rawSmSqR (vfVarRange q.1) 1 (rawYVar q.1 q.2 (2 * k)),
              rawSmConstR (vfVarRange q.1) (-nsq)])
        let cEdgeFs := (vfERange q.1).map fun αc =>
          let nsq : ℤ := ((rawEdgeVec ((vfAllEdges q.1).getD αc (0, 0))).normSq : ℤ)
          rawImp2Bits (vfVarRange q.1) (rawDepthVar q.1 q.2 dVal) true (rawCEdgeVar q.1 q.2 αc) true
            (rawAtomEqZeroBits [rawSmSqR (vfVarRange q.1) 1 (rawYVar q.1 q.2 (2 * k + 1)),
              rawSmConstR (vfVarRange q.1) (-nsq)])
        let suffixFs := ((vfTRange q.1).filter fun t => decide (2 * k + 2 ≤ t)).map fun t =>
          rawImp1Bits (vfVarRange q.1) (rawDepthVar q.1 q.2 dVal) true
            (rawAtomEqZeroBits [rawSmLinearR (vfVarRange q.1) 1 (rawYVar q.1 q.2 t),
              rawSmConstR (vfVarRange q.1) (-1)])
        prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs)) := by
    have hm : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hd0 := fb_vfOff2 2 vfN_polyTM hP1 hm (PolyTM.const E1 encNat 0)
    have hhead := fb_listSing encBits (fb_rawVarEqBool (fb_vfVarRange hP1) hd0 (PolyTM.const E1 encBool false))
    have htail := fb_listFlatMap splitEncNat (fb_vfN1Range hP1) hkStep
    exact fb_listAppend encBits hhead htail
  have hm1 : PolyTM E1 encNat Prod.snd := PolyTM.snd
  have hmFilt := fb_listFilter splitEncNat vfNRange_polyTM (fb_natBne hm1 (PolyTM.const E1 encNat 0))
  exact fb_listFlatMap splitEncNat hmFilt hmStep

lemma rawYTreeFs_polyTM : PolyTM encRawVFParams (encList encBits) rawYTreeFs :=
  PolyTM.of_eq (fun P => by simp only [rawYTreeFs, List.append_assoc])
    (fb_listAppend encBits yTree_nonnegRoot_polyTM yTree_nonRoot_polyTM)

end YTree

/-! ## Section 3: `rawIneqFs` -/

section Ineq

def rawIneqFs (P : RawVFParams) : List (List Bool) :=
  let weakFs := (vfRRange P).map fun r =>
    rawAtomGeZeroBits (rawRowLenProdPolyP P (vfOff 32 P + r * vfN P * vfW P))
  let strictPoly := rawRowLenProdPolyP P (vfOff 30 P + (vfD P - 1) * vfN P * vfW P)
  let strictF := rawAndBits (rawAtomGeZeroBits strictPoly) (rawNotBits (rawAtomEqZeroBits strictPoly))
  weakFs ++ [strictF]

lemma rawIneqFs_polyTM : PolyTM encRawVFParams (encList encBits) rawIneqFs := by
  let E1 := encProd encRawVFParams encNat
  have hrStep : PolyTM E1 encBits (fun q =>
      rawAtomGeZeroBits (rawRowLenProdPolyP q.1 (vfOff 32 q.1 + q.2 * vfN q.1 * vfW q.1))) := by
    have hP : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
    have hr : PolyTM E1 encNat Prod.snd := PolyTM.snd
    have hbase := fb_natAdd (fb_vfOff 32 hP) (vf_natMul (vf_natMul hr (fb_vfN hP)) (fb_vfW hP))
    exact fb_rawAtomGeZero (fb_rawRowLenProdPolyP hP hbase)
  have hweak := fb_listMap splitEncNat vfRRange_polyTM hrStep
  have hstrictPoly := fb_rawRowLenProdPolyP (PolyTM.id encRawVFParams)
    (fb_natAdd (vfOff_polyTM 30)
      (vf_natMul (vf_natMul (fb_natSub vfD_polyTM (PolyTM.const _ encNat 1)) vfN_polyTM) vfW_polyTM))
  have hstrict := fb_listSing encBits
    (fb_rawAnd (fb_rawAtomGeZero hstrictPoly) (fb_rawNot (fb_rawAtomEqZero hstrictPoly)))
  exact fb_listAppend encBits hweak hstrict

end Ineq

/-! ## Section 4: Geometric Predicates & `rawCycleFs` -/

section Cycle

def rawSignIsF (P : RawVFParams) (tag α β s : ℕ) : List Bool :=
  rawVarEqBool (vfVarRange P) (rawSignVar P tag α β s) true

def rawSamePtF (P : RawVFParams) (α γ : ℕ) : List Bool :=
  rawAndBits (rawSignIsF P 0 α γ 1) (rawSignIsF P 1 α γ 1)

def rawOnEdgeF (P : RawVFParams) (α β : ℕ) : List Bool :=
  rawAndBits (rawSignIsF P 2 α β 1)
    (rawAndBits (rawNotBits (rawSignIsF P 3 α β 0)) (rawNotBits (rawSignIsF P 4 α β 2)))

def rawBetweenF (P : RawVFParams) (α γ δ : ℕ) : List Bool :=
  rawOrBits
    (rawOrBits (rawAndBits (rawSignIsF P 0 α γ 0) (rawSignIsF P 0 γ δ 0))
               (rawAndBits (rawSignIsF P 0 α γ 2) (rawSignIsF P 0 γ δ 2)))
    (rawAndBits (rawAndBits (rawSignIsF P 0 α γ 1) (rawSignIsF P 0 γ δ 1))
      (rawOrBits (rawAndBits (rawSignIsF P 1 α γ 0) (rawSignIsF P 1 γ δ 0))
                 (rawAndBits (rawSignIsF P 1 α γ 2) (rawSignIsF P 1 γ δ 2))))

def rawOnEdgeElemF (P : RawVFParams) (α δ β : ℕ) : List Bool :=
  rawAndBits (rawNotBits (rawSamePtF P α δ))
    (rawAndBits (rawOnEdgeF P α β)
      (rawAndBits (rawOnEdgeF P δ β)
        (rawBigAndBits ((vfERange P).map fun γ =>
          rawNotBits (rawAndBits (rawOnEdgeF P γ β) (rawBetweenF P α γ δ))))))

def rawOnPieceElemF (P : RawVFParams) (α δ i : ℕ) : List Bool :=
  vfRawBigOrBits (((vfERange P).filter fun β => (vfOwners P).getD β 0 == i).map fun β =>
    rawOnEdgeElemF P α δ β)

def rawExposedElemF (P : RawVFParams) (α δ : ℕ) : List Bool :=
  rawAndBits
    (vfRawBigOrBits ((vfNRange P).map fun i => rawOnPieceElemF P α δ i))
    (rawBigAndBits ((vfNRange P).flatMap fun i₁ =>
      ((vfNRange P).filter fun i₂ => decide (i₁ < i₂)).map fun i₂ =>
        rawNotBits (rawAndBits (rawOnPieceElemF P α δ i₁) (rawOnPieceElemF P α δ i₂))))

def rawCycleFs (reqSimple : Bool) (P : RawVFParams) : List (List Bool) :=
  if !reqSimple then []
  else
    let lenMin := ((vfE1Range P).filter fun ℓ => decide (ℓ < 3)).map fun ℓ =>
      rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) false
    let prefFwd := (vfERange P).map fun k =>
      rawImp1Bits (vfVarRange P) (rawInCycPrefixVar P k) true
        (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
          rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true))
    let prefBwd := (vfERange P).flatMap fun k =>
      ((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
        rawImp1Bits (vfVarRange P) (rawCycLenVar P ℓ) true
          (rawVarEqBool (vfVarRange P) (rawInCycPrefixVar P k) true)
    let distinctFs := (vfERange P).flatMap fun k₁ =>
      ((vfERange P).filter fun k₂ => decide (k₁ ≠ k₂)).flatMap fun k₂ =>
        (vfERange P).flatMap fun γ₁ =>
          (vfERange P).map fun γ₂ =>
            rawImp4Bits (vfVarRange P) (rawInCycPrefixVar P k₁) true (rawInCycPrefixVar P k₂) true
              (rawCycVar P k₁ γ₁) true (rawCycVar P k₂ γ₂) true (rawNotBits (rawSamePtF P γ₁ γ₂))
    let expIffFs := (vfERange P).flatMap fun α =>
      (vfERange P).flatMap fun δ =>
        [ rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true (rawExposedElemF P α δ),
          rawOrBits (rawNotBits (rawExposedElemF P α δ))
            (rawVarEqBool (vfVarRange P) (rawExpVar P α δ) true) ]
    let adjFwd := (vfERange P).flatMap fun γ₁ =>
      (vfERange P).map fun γ₂ =>
        rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
          (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
            ((vfERange P).filter fun k => decide (k < ℓ)).map fun k =>
              if 0 < ℓ then
                let kNext := (k + 1) % ℓ
                rawAndBits (rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true)
                  (rawAndBits (rawVarEqBool (vfVarRange P) (rawCycVar P k γ₁) true)
                    (rawVarEqBool (vfVarRange P) (rawCycVar P kNext γ₂) true))
              else rawConstBits false))
    let adjBwd := ((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
      ((vfERange P).filter fun k => decide (k < ℓ)).flatMap fun k =>
        (vfERange P).flatMap fun γ₁ =>
          (vfERange P).map fun γ₂ =>
            if 0 < ℓ then
              let kNext := (k + 1) % ℓ
              rawImp3Bits (vfVarRange P) (rawCycLenVar P ℓ) true (rawCycVar P k γ₁) true
                (rawCycVar P kNext γ₂) true (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
            else rawConstBits true
    let adjExp := (vfERange P).flatMap fun γ₁ =>
      (vfERange P).map fun γ₂ =>
        rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
          (rawVarEqBool (vfVarRange P) (rawExpVar P γ₁ γ₂) true)
    let covFs := (vfERange P).flatMap fun α =>
      (vfERange P).map fun δ =>
        rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true
          (vfRawBigOrBits ((vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              rawAndBits (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
                (rawOrBits (rawAndBits (rawSamePtF P α γ₁) (rawSamePtF P δ γ₂))
                           (rawAndBits (rawSamePtF P δ γ₁) (rawSamePtF P α γ₂)))))
    lenMin ++ prefFwd ++ prefBwd ++ distinctFs ++ expIffFs ++ adjFwd ++ adjBwd ++ adjExp ++ covFs

private lemma fb_rawSignIsF {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    (tag : ℕ) {fA fB : α → ℕ} (hA : PolyTM ea encNat fA) (hB : PolyTM ea encNat fB) (s : ℕ) :
    PolyTM ea encBits (fun x => rawSignIsF (fP x) tag (fA x) (fB x) s) := by
  have hsv := PolyTM.comp (PolyTM.pair hP
    (PolyTM.pair (PolyTM.pair (PolyTM.const ea encNat tag) hA) (PolyTM.pair hB (PolyTM.const ea encNat s))))
    rawSignVar_polyTM
  exact fb_rawVarEqBool (fb_vfVarRange hP) hsv (PolyTM.const ea encBool true)

private lemma rawSamePtF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat encNat)) encBits
      (fun q => rawSamePtF q.1 q.2.1 q.2.2) := by
  let E := encProd encRawVFParams (encProd encNat encNat)
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hγ : PolyTM E encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
  exact fb_rawAnd (fb_rawSignIsF hP 0 hα hγ 1) (fb_rawSignIsF hP 1 hα hγ 1)

private lemma fb_rawSamePtF {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fA fG : α → ℕ} (hA : PolyTM ea encNat fA) (hG : PolyTM ea encNat fG) :
    PolyTM ea encBits (fun x => rawSamePtF (fP x) (fA x) (fG x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hA hG)) rawSamePtF_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma rawOnEdgeF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat encNat)) encBits
      (fun q => rawOnEdgeF q.1 q.2.1 q.2.2) := by
  let E := encProd encRawVFParams (encProd encNat encNat)
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hβ : PolyTM E encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
  exact fb_rawAnd (fb_rawSignIsF hP 2 hα hβ 1)
    (fb_rawAnd (fb_rawNot (fb_rawSignIsF hP 3 hα hβ 0)) (fb_rawNot (fb_rawSignIsF hP 4 hα hβ 2)))

private lemma fb_rawOnEdgeF {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fA fB : α → ℕ} (hA : PolyTM ea encNat fA) (hB : PolyTM ea encNat fB) :
    PolyTM ea encBits (fun x => rawOnEdgeF (fP x) (fA x) (fB x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hA hB)) rawOnEdgeF_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma rawBetweenF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat (encProd encNat encNat))) encBits
      (fun q => rawBetweenF q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd encNat (encProd encNat encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hγ : PolyTM E encNat (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hδ : PolyTM E encNat (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have h1 := fb_rawOr
    (fb_rawAnd (fb_rawSignIsF hP 0 hα hγ 0) (fb_rawSignIsF hP 0 hγ hδ 0))
    (fb_rawAnd (fb_rawSignIsF hP 0 hα hγ 2) (fb_rawSignIsF hP 0 hγ hδ 2))
  have h2 := fb_rawAnd
    (fb_rawAnd (fb_rawSignIsF hP 0 hα hγ 1) (fb_rawSignIsF hP 0 hγ hδ 1))
    (fb_rawOr
      (fb_rawAnd (fb_rawSignIsF hP 1 hα hγ 0) (fb_rawSignIsF hP 1 hγ hδ 0))
      (fb_rawAnd (fb_rawSignIsF hP 1 hα hγ 2) (fb_rawSignIsF hP 1 hγ hδ 2)))
  exact fb_rawOr h1 h2

private lemma rawOnEdgeElemF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat (encProd encNat encNat))) encBits
      (fun q => rawOnEdgeElemF q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd encNat (encProd encNat encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hδ : PolyTM E encNat (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hβ : PolyTM E encNat (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  let EG := encProd E encNat
  have hgStep : PolyTM EG encBits (fun t =>
      let P := t.1.1; let α := t.1.2.1; let δ := t.1.2.2.1; let β := t.1.2.2.2; let γ := t.2
      rawNotBits (rawAndBits (rawOnEdgeF P γ β) (rawBetweenF P α γ δ))) := by
    have qFst : PolyTM EG E Prod.fst := PolyTM.fst
    have qP : PolyTM EG encRawVFParams (fun t => t.1.1) := by
      have h := PolyTM.comp qFst hP; exact PolyTM.of_eq (fun _ => rfl) h
    have qα : PolyTM EG encNat (fun t => t.1.2.1) := by
      have h := PolyTM.comp qFst hα; exact PolyTM.of_eq (fun _ => rfl) h
    have qδ : PolyTM EG encNat (fun t => t.1.2.2.1) := by
      have h := PolyTM.comp qFst hδ; exact PolyTM.of_eq (fun _ => rfl) h
    have qβ : PolyTM EG encNat (fun t => t.1.2.2.2) := by
      have h := PolyTM.comp qFst hβ; exact PolyTM.of_eq (fun _ => rfl) h
    have qγ : PolyTM EG encNat Prod.snd := PolyTM.snd
    have hon := fb_rawOnEdgeF qP qγ qβ
    have hbet : PolyTM EG encBits (fun t => rawBetweenF t.1.1 t.1.2.1 t.2 t.1.2.2.1) := by
      have h := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qα (PolyTM.pair qγ qδ))) rawBetweenF_polyTM
      exact PolyTM.of_eq (fun _ => rfl) h
    exact fb_rawNot (fb_rawAnd hon hbet)
  have hforAll := fb_rawBigAnd (fb_listMap splitEncNat (fb_vfERange hP) hgStep)
  exact fb_rawAnd (fb_rawNot (fb_rawSamePtF hP hα hδ))
    (fb_rawAnd (fb_rawOnEdgeF hP hα hβ) (fb_rawAnd (fb_rawOnEdgeF hP hδ hβ) hforAll))

private lemma rawOnPieceElemF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat (encProd encNat encNat))) encBits
      (fun q => rawOnPieceElemF q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let E := encProd encRawVFParams (encProd encNat (encProd encNat encNat))
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hδ : PolyTM E encNat (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hi : PolyTM E encNat (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  let EB := encProd E encNat
  have qFst : PolyTM EB E Prod.fst := PolyTM.fst
  have qP : PolyTM EB encRawVFParams (fun t => t.1.1) := by
    have h := PolyTM.comp qFst hP; exact PolyTM.of_eq (fun _ => rfl) h
  have qα : PolyTM EB encNat (fun t => t.1.2.1) := by
    have h := PolyTM.comp qFst hα; exact PolyTM.of_eq (fun _ => rfl) h
  have qδ : PolyTM EB encNat (fun t => t.1.2.2.1) := by
    have h := PolyTM.comp qFst hδ; exact PolyTM.of_eq (fun _ => rfl) h
  have qi : PolyTM EB encNat (fun t => t.1.2.2.2) := by
    have h := PolyTM.comp qFst hi; exact PolyTM.of_eq (fun _ => rfl) h
  have qβ : PolyTM EB encNat Prod.snd := PolyTM.snd
  have hpred : PolyTM EB encBool (fun t => (vfOwners t.1.1).getD t.2 0 == t.1.2.2.2) := by
    have hown := PolyTM.comp₂ (fb_vfOwners qP) qβ (PolyTM.listGetD splitEncNat 0)
    exact fb_natBeq hown qi
  have hfilt := fb_listFilter splitEncNat (fb_vfERange hP) hpred
  have hβStep : PolyTM EB encBits (fun t => rawOnEdgeElemF t.1.1 t.1.2.1 t.1.2.2.1 t.2) := by
    have h := PolyTM.comp (PolyTM.pair qP (PolyTM.pair qα (PolyTM.pair qδ qβ))) rawOnEdgeElemF_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  exact fb_rawBigOr (fb_listMap splitEncNat hfilt hβStep)

private lemma fb_rawOnPieceElemF {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fA fD fI : α → ℕ} (hA : PolyTM ea encNat fA) (hD : PolyTM ea encNat fD) (hI : PolyTM ea encNat fI) :
    PolyTM ea encBits (fun x => rawOnPieceElemF (fP x) (fA x) (fD x) (fI x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hA (PolyTM.pair hD hI))) rawOnPieceElemF_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma rawExposedElemF_polyTM :
    PolyTM (encProd encRawVFParams (encProd encNat encNat)) encBits
      (fun q => rawExposedElemF q.1 q.2.1 q.2.2) := by
  let E := encProd encRawVFParams (encProd encNat encNat)
  have hP : PolyTM E encRawVFParams Prod.fst := PolyTM.fst
  have hα : PolyTM E encNat (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
  have hδ : PolyTM E encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
  let E1 := encProd E encNat
  let E2 := encProd E1 encNat
  have hE1Fst : PolyTM E1 E Prod.fst := PolyTM.fst
  have hE1P : PolyTM E1 encRawVFParams (fun u => u.1.1) := by
    have h := PolyTM.comp hE1Fst hP; exact PolyTM.of_eq (fun _ => rfl) h
  have hE1α : PolyTM E1 encNat (fun u => u.1.2.1) := by
    have h := PolyTM.comp hE1Fst hα; exact PolyTM.of_eq (fun _ => rfl) h
  have hE1δ : PolyTM E1 encNat (fun u => u.1.2.2) := by
    have h := PolyTM.comp hE1Fst hδ; exact PolyTM.of_eq (fun _ => rfl) h
  have hE1Snd : PolyTM E1 encNat Prod.snd := PolyTM.snd
  have hEx := fb_rawBigOr (fb_listMap splitEncNat (fb_vfNRange hP)
    (fb_rawOnPieceElemF hE1P hE1α hE1δ hE1Snd))
  have hE2Fst : PolyTM E2 E1 Prod.fst := PolyTM.fst
  have hE2Snd : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hi2Step : PolyTM E2 encBits (fun u =>
      rawNotBits (rawAndBits (rawOnPieceElemF u.1.1.1 u.1.1.2.1 u.1.1.2.2 u.1.2)
        (rawOnPieceElemF u.1.1.1 u.1.1.2.1 u.1.1.2.2 u.2))) := by
    have qP : PolyTM E2 encRawVFParams (fun u => u.1.1.1) := by
      have h := PolyTM.comp hE2Fst hE1P; exact PolyTM.of_eq (fun _ => rfl) h
    have qα : PolyTM E2 encNat (fun u => u.1.1.2.1) := by
      have h := PolyTM.comp hE2Fst hE1α; exact PolyTM.of_eq (fun _ => rfl) h
    have qδ : PolyTM E2 encNat (fun u => u.1.1.2.2) := by
      have h := PolyTM.comp hE2Fst hE1δ; exact PolyTM.of_eq (fun _ => rfl) h
    have qi1 : PolyTM E2 encNat (fun u => u.1.2) := PolyTM.snd_of hE2Fst
    exact fb_rawNot (fb_rawAnd (fb_rawOnPieceElemF qP qα qδ qi1) (fb_rawOnPieceElemF qP qα qδ hE2Snd))
  have hi2Filt := fb_listFilter splitEncNat (fb_vfNRange hE1P) (fb_natBlt (PolyTM.snd_of hE2Fst) hE2Snd)
  have hUniq := fb_rawBigAnd (fb_listFlatMap splitEncNat (fb_vfNRange hP) (fb_listMap splitEncNat hi2Filt hi2Step))
  exact fb_rawAnd hEx hUniq

private lemma fb_rawExposedElemF {α : Type} {ea : α → List Bool}
    {fP : α → RawVFParams} (hP : PolyTM ea encRawVFParams fP)
    {fA fD : α → ℕ} (hA : PolyTM ea encNat fA) (hD : PolyTM ea encNat fD) :
    PolyTM ea encBits (fun x => rawExposedElemF (fP x) (fA x) (fD x)) := by
  have h := PolyTM.comp (PolyTM.pair hP (PolyTM.pair hA hD)) rawExposedElemF_polyTM
  exact PolyTM.of_eq (fun _ => rfl) h

private lemma cycle_prefix_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      (((vfE1Range P).filter fun ℓ => decide (ℓ < 3)).map fun ℓ =>
        rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) false) ++
      ((vfERange P).map fun k =>
        rawImp1Bits (vfVarRange P) (rawInCycPrefixVar P k) true
          (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
            rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true))) ++
      ((vfERange P).flatMap fun k =>
        ((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
          rawImp1Bits (vfVarRange P) (rawCycLenVar P ℓ) true
            (rawVarEqBool (vfVarRange P) (rawInCycPrefixVar P k) true))) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hk1 : PolyTM E1 encNat Prod.snd := PolyTM.snd
  have hP2 : PolyTM E2 encRawVFParams (fun u => u.1.1) := PolyTM.fst_of PolyTM.fst
  have hk2 : PolyTM E2 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
  have hℓ2 : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hlenMin : PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfE1Range P).filter fun ℓ => decide (ℓ < 3)).map fun ℓ =>
        rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) false) := by
    have hfilt := fb_listFilter splitEncNat vfE1Range_polyTM (fb_natBlt hk1 (PolyTM.const E1 encNat 3))
    have hℓ := fb_vfOff1 9 hP1 hk1
    exact fb_listMap splitEncNat hfilt (fb_rawVarEqBool (fb_vfVarRange hP1) hℓ (PolyTM.const E1 encBool false))
  have hkℓFilt : PolyTM E1 (encList encNat) (fun q => (vfE1Range q.1).filter fun ℓ => decide (q.2 < ℓ)) :=
    fb_listFilter splitEncNat (fb_vfE1Range hP1) (fb_natBlt hk2 hℓ2)
  have hprefFwd : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).map fun k =>
        rawImp1Bits (vfVarRange P) (rawInCycPrefixVar P k) true
          (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
            rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true))) := by
    have hℓStep : PolyTM E2 encBits (fun u =>
        rawVarEqBool (vfVarRange u.1.1) (rawCycLenVar u.1.1 u.2) true) :=
      fb_rawVarEqBool (fb_vfVarRange hP2) (fb_vfOff1 9 hP2 hℓ2) (PolyTM.const E2 encBool true)
    have hor := fb_rawBigOr (fb_listMap splitEncNat hkℓFilt hℓStep)
    have hpref := fb_vfOff1 11 hP1 hk1
    exact fb_listMap splitEncNat vfERange_polyTM
      (fb_rawImp1 (fb_vfVarRange hP1) hpref (PolyTM.const E1 encBool true) hor)
  have hprefBwd : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun k =>
        ((vfE1Range P).filter fun ℓ => decide (k < ℓ)).map fun ℓ =>
          rawImp1Bits (vfVarRange P) (rawCycLenVar P ℓ) true
            (rawVarEqBool (vfVarRange P) (rawInCycPrefixVar P k) true)) := by
    have hℓStep : PolyTM E2 encBits (fun u =>
        rawImp1Bits (vfVarRange u.1.1) (rawCycLenVar u.1.1 u.2) true
          (rawVarEqBool (vfVarRange u.1.1) (rawInCycPrefixVar u.1.1 u.1.2) true)) := by
      have qvr := fb_vfVarRange hP2
      have hℓ := fb_vfOff1 9 hP2 hℓ2
      have hpref := fb_vfOff1 11 hP2 hk2
      exact fb_rawImp1 qvr hℓ (PolyTM.const E2 encBool true)
        (fb_rawVarEqBool qvr hpref (PolyTM.const E2 encBool true))
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listMap splitEncNat hkℓFilt hℓStep)
  exact fb_listAppend encBits (fb_listAppend encBits hlenMin hprefFwd) hprefBwd

private lemma cycle_distinctExp_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfERange P).flatMap fun k₁ =>
        ((vfERange P).filter fun k₂ => decide (k₁ ≠ k₂)).flatMap fun k₂ =>
          (vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              rawImp4Bits (vfVarRange P) (rawInCycPrefixVar P k₁) true (rawInCycPrefixVar P k₂) true
                (rawCycVar P k₁ γ₁) true (rawCycVar P k₂ γ₂) true (rawNotBits (rawSamePtF P γ₁ γ₂))) ++
      ((vfERange P).flatMap fun α =>
        (vfERange P).flatMap fun δ =>
          [ rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true (rawExposedElemF P α δ),
            rawOrBits (rawNotBits (rawExposedElemF P α δ))
              (rawVarEqBool (vfVarRange P) (rawExpVar P α δ) true) ])) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  let E4 := encProd E3 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hk1_2 : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
  have hk2_2 : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hP3 : PolyTM E3 encRawVFParams (fun u => u.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hdist : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun k₁ =>
        ((vfERange P).filter fun k₂ => decide (k₁ ≠ k₂)).flatMap fun k₂ =>
          (vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              rawImp4Bits (vfVarRange P) (rawInCycPrefixVar P k₁) true (rawInCycPrefixVar P k₂) true
                (rawCycVar P k₁ γ₁) true (rawCycVar P k₂ γ₂) true (rawNotBits (rawSamePtF P γ₁ γ₂))) := by
    have hγ₂Step : PolyTM E4 encBits (fun u =>
        let P := u.1.1.1.1; let k₁ := u.1.1.1.2; let k₂ := u.1.1.2; let γ₁ := u.1.2; let γ₂ := u.2
        rawImp4Bits (vfVarRange P) (rawInCycPrefixVar P k₁) true (rawInCycPrefixVar P k₂) true
          (rawCycVar P k₁ γ₁) true (rawCycVar P k₂ γ₂) true (rawNotBits (rawSamePtF P γ₁ γ₂))) := by
      have hP : PolyTM E4 encRawVFParams (fun u => u.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hk₁ : PolyTM E4 encNat (fun u => u.1.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hk₂ : PolyTM E4 encNat (fun u => u.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hγ₁ : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have hγ₂ : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hvr := fb_vfVarRange hP
      have hp1 := fb_vfOff1 11 hP hk₁
      have hp2 := fb_vfOff1 11 hP hk₂
      have hc1 := fb_vfOff2 10 vfM_polyTM hP hk₁ hγ₁
      have hc2 := fb_vfOff2 10 vfM_polyTM hP hk₂ hγ₂
      have hbody := fb_rawNot (fb_rawSamePtF hP hγ₁ hγ₂)
      exact fb_rawImp4 hvr hp1 (PolyTM.const E4 encBool true) hp2 (PolyTM.const E4 encBool true)
        hc1 (PolyTM.const E4 encBool true) hc2 (PolyTM.const E4 encBool true) hbody
    have hγ₁Step := fb_listMap splitEncNat (fb_vfERange hP3) hγ₂Step
    have hk₂Step := fb_listFlatMap splitEncNat (fb_vfERange hP2) hγ₁Step
    have hk₂Filt := fb_listFilter splitEncNat (fb_vfERange hP1) (fb_natBne hk1_2 hk2_2)
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listFlatMap splitEncNat hk₂Filt hk₂Step)
  have hexpIff : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun α =>
        (vfERange P).flatMap fun δ =>
          [ rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true (rawExposedElemF P α δ),
            rawOrBits (rawNotBits (rawExposedElemF P α δ))
              (rawVarEqBool (vfVarRange P) (rawExpVar P α δ) true) ]) := by
    have hδStep : PolyTM E2 (encList encBits) (fun q =>
        let P := q.1.1; let α := q.1.2; let δ := q.2
        [ rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true (rawExposedElemF P α δ),
          rawOrBits (rawNotBits (rawExposedElemF P α δ))
            (rawVarEqBool (vfVarRange P) (rawExpVar P α δ) true) ]) := by
      have hvr := fb_vfVarRange hP2
      have hexpV := fb_vfOff2 12 vfM_polyTM hP2 hk1_2 hk2_2
      have hexpF := fb_rawExposedElemF hP2 hk1_2 hk2_2
      have hf1 := fb_rawImp1 hvr hexpV (PolyTM.const E2 encBool true) hexpF
      have hf2 := fb_rawOr (fb_rawNot hexpF) (fb_rawVarEqBool hvr hexpV (PolyTM.const E2 encBool true))
      exact vf_listCons hf1 (fb_listSing encBits hf2)
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listFlatMap splitEncNat (fb_vfERange hP1) hδStep)
  exact fb_listAppend encBits hdist hexpIff

private lemma cycle_adjCov_polyTM :
    PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfERange P).flatMap fun γ₁ =>
        (vfERange P).map fun γ₂ =>
          rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
            (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
              ((vfERange P).filter fun k => decide (k < ℓ)).map fun k =>
                if 0 < ℓ then
                  let kNext := (k + 1) % ℓ
                  rawAndBits (rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true)
                    (rawAndBits (rawVarEqBool (vfVarRange P) (rawCycVar P k γ₁) true)
                      (rawVarEqBool (vfVarRange P) (rawCycVar P kNext γ₂) true))
                else rawConstBits false))) ++
      (((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
        ((vfERange P).filter fun k => decide (k < ℓ)).flatMap fun k =>
          (vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              if 0 < ℓ then
                let kNext := (k + 1) % ℓ
                rawImp3Bits (vfVarRange P) (rawCycLenVar P ℓ) true (rawCycVar P k γ₁) true
                  (rawCycVar P kNext γ₂) true (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
              else rawConstBits true) ++
      ((vfERange P).flatMap fun γ₁ =>
        (vfERange P).map fun γ₂ =>
          rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
            (rawVarEqBool (vfVarRange P) (rawExpVar P γ₁ γ₂) true)) ++
      ((vfERange P).flatMap fun α =>
        (vfERange P).map fun δ =>
          rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true
            (vfRawBigOrBits ((vfERange P).flatMap fun γ₁ =>
              (vfERange P).map fun γ₂ =>
                rawAndBits (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
                  (rawOrBits (rawAndBits (rawSamePtF P α γ₁) (rawSamePtF P δ γ₂))
                             (rawAndBits (rawSamePtF P δ γ₁) (rawSamePtF P α γ₂))))))) := by
  let E1 := encProd encRawVFParams encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  let E4 := encProd E3 encNat
  have hP1 : PolyTM E1 encRawVFParams Prod.fst := PolyTM.fst
  have hv1 : PolyTM E1 encNat Prod.snd := PolyTM.snd
  have hP2 : PolyTM E2 encRawVFParams (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hv2a : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
  have hv2b : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hP3 : PolyTM E3 encRawVFParams (fun u => u.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hv3b : PolyTM E3 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
  have hv3c : PolyTM E3 encNat Prod.snd := PolyTM.snd
  have hadjFwd : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun γ₁ =>
        (vfERange P).map fun γ₂ =>
          rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
            (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
              ((vfERange P).filter fun k => decide (k < ℓ)).map fun k =>
                if 0 < ℓ then
                  let kNext := (k + 1) % ℓ
                  rawAndBits (rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true)
                    (rawAndBits (rawVarEqBool (vfVarRange P) (rawCycVar P k γ₁) true)
                      (rawVarEqBool (vfVarRange P) (rawCycVar P kNext γ₂) true))
                else rawConstBits false))) := by
    have hkStep : PolyTM E4 encBits (fun u =>
        let P := u.1.1.1.1; let γ₁ := u.1.1.1.2; let γ₂ := u.1.1.2; let ℓ := u.1.2; let k := u.2
        if 0 < ℓ then
          let kNext := (k + 1) % ℓ
          rawAndBits (rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true)
            (rawAndBits (rawVarEqBool (vfVarRange P) (rawCycVar P k γ₁) true)
              (rawVarEqBool (vfVarRange P) (rawCycVar P kNext γ₂) true))
        else rawConstBits false) := by
      have hP : PolyTM E4 encRawVFParams (fun u => u.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hγ₁ : PolyTM E4 encNat (fun u => u.1.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hγ₂ : PolyTM E4 encNat (fun u => u.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hℓ : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have hk : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hkNext := fb_natMod (fb_natAdd hk (PolyTM.const E4 encNat 1)) hℓ
      have hvr := fb_vfVarRange hP
      have hlenV := fb_vfOff1 9 hP hℓ
      have hc1 := fb_vfOff2 10 vfM_polyTM hP hk hγ₁
      have hc2 := fb_vfOff2 10 vfM_polyTM hP hkNext hγ₂
      have hthen := fb_rawAnd (fb_rawVarEqBool hvr hlenV (PolyTM.const E4 encBool true))
        (fb_rawAnd (fb_rawVarEqBool hvr hc1 (PolyTM.const E4 encBool true))
          (fb_rawVarEqBool hvr hc2 (PolyTM.const E4 encBool true)))
      have helse := fb_rawConst (PolyTM.const E4 encBool false)
      exact PolyTM.of_eq (fun u => by simp [rawCycLenVar, rawCycVar])
        (PolyTM.ite (fb_natBlt (PolyTM.const E4 encNat 0) hℓ) hthen helse)
    have hk4 : PolyTM E4 encNat Prod.snd := PolyTM.snd
    have hℓ4 : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
    have hkFilt := fb_listFilter splitEncNat (fb_vfERange hP3) (fb_natBlt hk4 hℓ4)
    have hℓStep := fb_listMap splitEncNat hkFilt hkStep
    have hℓFilt := fb_listFilter splitEncNat (fb_vfE1Range hP2) (fb_natBle (PolyTM.const E3 encNat 3) hv3c)
    have hγ₂Step : PolyTM E2 encBits (fun q =>
        let P := q.1.1; let γ₁ := q.1.2; let γ₂ := q.2
        rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
          (vfRawBigOrBits (((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
            ((vfERange P).filter fun k => decide (k < ℓ)).map fun k =>
              if 0 < ℓ then
                let kNext := (k + 1) % ℓ
                rawAndBits (rawVarEqBool (vfVarRange P) (rawCycLenVar P ℓ) true)
                  (rawAndBits (rawVarEqBool (vfVarRange P) (rawCycVar P k γ₁) true)
                    (rawVarEqBool (vfVarRange P) (rawCycVar P kNext γ₂) true))
              else rawConstBits false))) := by
      have hadj := fb_vfOff2 13 vfM_polyTM hP2 hv2a hv2b
      have hor := fb_rawBigOr (fb_listFlatMap splitEncNat hℓFilt hℓStep)
      exact fb_rawImp1 (fb_vfVarRange hP2) hadj (PolyTM.const E2 encBool true) hor
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listMap splitEncNat (fb_vfERange hP1) hγ₂Step)
  have hadjBwd : PolyTM encRawVFParams (encList encBits) (fun P =>
      ((vfE1Range P).filter fun ℓ => decide (3 ≤ ℓ)).flatMap fun ℓ =>
        ((vfERange P).filter fun k => decide (k < ℓ)).flatMap fun k =>
          (vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              if 0 < ℓ then
                let kNext := (k + 1) % ℓ
                rawImp3Bits (vfVarRange P) (rawCycLenVar P ℓ) true (rawCycVar P k γ₁) true
                  (rawCycVar P kNext γ₂) true (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
              else rawConstBits true) := by
    have hγ₂Step : PolyTM E4 encBits (fun u =>
        let P := u.1.1.1.1; let ℓ := u.1.1.1.2; let k := u.1.1.2; let γ₁ := u.1.2; let γ₂ := u.2
        if 0 < ℓ then
          let kNext := (k + 1) % ℓ
          rawImp3Bits (vfVarRange P) (rawCycLenVar P ℓ) true (rawCycVar P k γ₁) true
            (rawCycVar P kNext γ₂) true (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
        else rawConstBits true) := by
      have hP : PolyTM E4 encRawVFParams (fun u => u.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hℓ : PolyTM E4 encNat (fun u => u.1.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hk : PolyTM E4 encNat (fun u => u.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hγ₁ : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have hγ₂ : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hkNext := fb_natMod (fb_natAdd hk (PolyTM.const E4 encNat 1)) hℓ
      have hvr := fb_vfVarRange hP
      have hlenV := fb_vfOff1 9 hP hℓ
      have hc1 := fb_vfOff2 10 vfM_polyTM hP hk hγ₁
      have hc2 := fb_vfOff2 10 vfM_polyTM hP hkNext hγ₂
      have hadj := fb_vfOff2 13 vfM_polyTM hP hγ₁ hγ₂
      have hthen := fb_rawImp3 hvr hlenV (PolyTM.const E4 encBool true) hc1 (PolyTM.const E4 encBool true)
        hc2 (PolyTM.const E4 encBool true) (fb_rawVarEqBool hvr hadj (PolyTM.const E4 encBool true))
      have helse := fb_rawConst (PolyTM.const E4 encBool true)
      exact PolyTM.of_eq (fun u => by simp [rawCycLenVar, rawCycVar, rawCycAdjVar])
        (PolyTM.ite (fb_natBlt (PolyTM.const E4 encNat 0) hℓ) hthen helse)
    have hγ₁Step := fb_listMap splitEncNat (fb_vfERange hP3) hγ₂Step
    have hkStep := fb_listFlatMap splitEncNat (fb_vfERange hP2) hγ₁Step
    have hkFilt := fb_listFilter splitEncNat (fb_vfERange hP1) (fb_natBlt hv2b hv2a)
    have hℓFilt := fb_listFilter splitEncNat vfE1Range_polyTM (fb_natBle (PolyTM.const E1 encNat 3) hv1)
    exact fb_listFlatMap splitEncNat hℓFilt (fb_listFlatMap splitEncNat hkFilt hkStep)
  have hadjExp : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun γ₁ =>
        (vfERange P).map fun γ₂ =>
          rawImp1Bits (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true
            (rawVarEqBool (vfVarRange P) (rawExpVar P γ₁ γ₂) true)) := by
    have hγ₂Step : PolyTM E2 encBits (fun q =>
        rawImp1Bits (vfVarRange q.1.1) (rawCycAdjVar q.1.1 q.1.2 q.2) true
          (rawVarEqBool (vfVarRange q.1.1) (rawExpVar q.1.1 q.1.2 q.2) true)) := by
      have hvr := fb_vfVarRange hP2
      have hadj := fb_vfOff2 13 vfM_polyTM hP2 hv2a hv2b
      have hexp := fb_vfOff2 12 vfM_polyTM hP2 hv2a hv2b
      exact fb_rawImp1 hvr hadj (PolyTM.const E2 encBool true)
        (fb_rawVarEqBool hvr hexp (PolyTM.const E2 encBool true))
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listMap splitEncNat (fb_vfERange hP1) hγ₂Step)
  have hcovFs : PolyTM encRawVFParams (encList encBits) (fun P =>
      (vfERange P).flatMap fun α =>
        (vfERange P).map fun δ =>
          rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true
            (vfRawBigOrBits ((vfERange P).flatMap fun γ₁ =>
              (vfERange P).map fun γ₂ =>
                rawAndBits (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
                  (rawOrBits (rawAndBits (rawSamePtF P α γ₁) (rawSamePtF P δ γ₂))
                             (rawAndBits (rawSamePtF P δ γ₁) (rawSamePtF P α γ₂)))))) := by
    have hγ₂Step : PolyTM E4 encBits (fun u =>
        let P := u.1.1.1.1; let α := u.1.1.1.2; let δ := u.1.1.2; let γ₁ := u.1.2; let γ₂ := u.2
        rawAndBits (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
          (rawOrBits (rawAndBits (rawSamePtF P α γ₁) (rawSamePtF P δ γ₂))
                     (rawAndBits (rawSamePtF P δ γ₁) (rawSamePtF P α γ₂)))) := by
      have hP : PolyTM E4 encRawVFParams (fun u => u.1.1.1.1) :=
        PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hα : PolyTM E4 encNat (fun u => u.1.1.1.2) :=
        PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
      have hδ : PolyTM E4 encNat (fun u => u.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hγ₁ : PolyTM E4 encNat (fun u => u.1.2) := PolyTM.snd_of PolyTM.fst
      have hγ₂ : PolyTM E4 encNat Prod.snd := PolyTM.snd
      have hadj := fb_vfOff2 13 vfM_polyTM hP hγ₁ hγ₂
      exact fb_rawAnd (fb_rawVarEqBool (fb_vfVarRange hP) hadj (PolyTM.const E4 encBool true))
        (fb_rawOr (fb_rawAnd (fb_rawSamePtF hP hα hγ₁) (fb_rawSamePtF hP hδ hγ₂))
                  (fb_rawAnd (fb_rawSamePtF hP hδ hγ₁) (fb_rawSamePtF hP hα hγ₂)))
    have hγ₁Step := fb_listMap splitEncNat (fb_vfERange hP3) hγ₂Step
    have hδStep : PolyTM E2 encBits (fun q =>
        let P := q.1.1; let α := q.1.2; let δ := q.2
        rawImp1Bits (vfVarRange P) (rawExpVar P α δ) true
          (vfRawBigOrBits ((vfERange P).flatMap fun γ₁ =>
            (vfERange P).map fun γ₂ =>
              rawAndBits (rawVarEqBool (vfVarRange P) (rawCycAdjVar P γ₁ γ₂) true)
                (rawOrBits (rawAndBits (rawSamePtF P α γ₁) (rawSamePtF P δ γ₂))
                           (rawAndBits (rawSamePtF P δ γ₁) (rawSamePtF P α γ₂)))))) := by
      have hexp := fb_vfOff2 12 vfM_polyTM hP2 hv2a hv2b
      have hor := fb_rawBigOr (fb_listFlatMap splitEncNat (fb_vfERange hP2) hγ₁Step)
      exact fb_rawImp1 (fb_vfVarRange hP2) hexp (PolyTM.const E2 encBool true) hor
    exact fb_listFlatMap splitEncNat vfERange_polyTM (fb_listMap splitEncNat (fb_vfERange hP1) hδStep)
  exact fb_listAppend encBits (fb_listAppend encBits (fb_listAppend encBits hadjFwd hadjBwd) hadjExp) hcovFs

lemma rawCycleFs_polyTM (reqSimple : Bool) :
    PolyTM encRawVFParams (encList encBits) (rawCycleFs reqSimple) := by
  cases reqSimple with
  | false =>
    exact PolyTM.of_eq (fun P => by simp [rawCycleFs]) (PolyTM.listNil encRawVFParams encBits)
  | true =>
    have h1 := fb_listAppend encBits cycle_prefix_polyTM cycle_distinctExp_polyTM
    have h2 := fb_listAppend encBits h1 cycle_adjCov_polyTM
    exact PolyTM.of_eq (fun P => by simp only [rawCycleFs, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.append_assoc]) h2

end Cycle

end ConnLean
