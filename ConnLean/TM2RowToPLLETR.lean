import ConnLean.TM2Triangulate
import ConnLean.CircuitBuilder

/-!
# Polynomial-Time `TM2` Computability of `rowSystemToPLLETR` (under polynomial `numInputs` bound)

Proves `rowSystemToPLLETR_polyTM_of_bound`: for any polynomial `P`, `rowSystemToPLLETR` is
computable in polynomial time by a `TM2` on the subtype of `LengthProductRowSystem` instances
whose `circuit.numInputs ≤ P.eval (encodeLengthProductRowSystem S).length`.
-/

namespace ConnLean

/-! ## Section 1: Prefix-Free Wrapper for Raw Bit-Strings & `2^k` -/

/-- Prefix-free wrapper for an arbitrary `List Bool`. -/
def encBits (bs : List Bool) : List Bool := encPair bs []

lemma encBits_length (bs : List Bool) : (encBits bs).length = 2 * bs.length + 1 := by
  simp [encBits, encPair_length]

lemma encBits_of_bits : PolyTM _root_.id encBits _root_.id := by
  have h := PolyTM.pair (PolyTM.id _root_.id) (PolyTM.const _root_.id (fun _ : Unit => ([] : List Bool)) ())
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun bs => by simpa [encBits, encPair] using m.outputsFun bs⟩⟩

lemma bits_of_encBits : PolyTM encBits _root_.id _root_.id := by
  have h := PolyTM.fst (eb := _root_.id) (ec := fun _ : Unit => ([] : List Bool))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun bs => by simpa [encBits, encPair] using m.outputsFun (bs, ())⟩⟩

lemma splitEncBits : HasPolySplitter encBits := by
  have hfst := PolyTM.comp (PolyTM.fst (eb := _root_.id) (ec := _root_.id)) encBits_of_bits
  have hsnd := PolyTM.snd (eb := _root_.id) (ec := _root_.id)
  have hp := PolyTM.pair hfst hsnd
  obtain ⟨m⟩ := hp
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  have heq : encBits p.1 ++ p.2 = encPair p.1 p.2 := by
    simp [encBits, encPair, List.append_assoc]
  simpa [heq] using m.outputsFun p

/-- Compute `2^k` in polynomial time when `k ≤ P.eval |enc a|`. -/
lemma pow2_polyTM {α : Type} {ea : α → List Bool} {k : α → ℕ}
    (hk : PolyTM ea encNat k) (P : Polynomial ℕ) (hP : ∀ a, k a ≤ P.eval (ea a).length) :
    PolyTM ea encNat (fun a => 2 ^ k a) := by
  have hIter : PolyTM ea encNat (fun a => (fun n : ℕ => 2 * n)^[k a] 1) := by
    refine PolyTM.iter (PolyTM.const ea encNat 1) PolyTM.natMul2 hk P
      (Polynomial.C 2 * P + Polynomial.C 4) hP (fun a j hj => ?_)
    have hpow : ∀ m, (fun n : ℕ => 2 * n)^[m] 1 = 2 ^ m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ']
    rw [hpow j]
    have h1 := encNat_length_le (2 ^ j)
    have h2 : natBitLen (2 ^ j) ≤ j + 1 := by
      unfold natBitLen
      rw [Nat.log_pow (by norm_num : 1 < 2)]
    have h3 := hP a
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  refine PolyTM.of_eq (fun a => ?_) hIter
  have hpow : ∀ m, (fun n : ℕ => 2 * n)^[m] 1 = 2 ^ m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  exact hpow (k a)

/-! ## Section 2: `RawGate`, `RowSysRawTerm`, `RawRowSys` Encodings & Splitters -/

def encUpRawGate : RawGate → List Bool
  | .const b => false :: [b]
  | .not s => true :: false :: encNat s
  | .and s₁ s₂ => true :: true :: (encNat s₁ ++ encNat s₂)

lemma splitEncUpRawGate : HasPolySplitter encUpRawGate := by
  let E : RawGate × List Bool → List Bool := fun p => encUpRawGate p.1 ++ p.2
  have hc0 : PolyTM E encBool (fun p => (E p).headD false) :=
    PolyTM.headD_bits false (PolyTM.reindex (fun _ => rfl))
  -- Branch 1: `.const b` (head = false)
  have hf_const : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = false} => E x.1)
      (encProd encUpRawGate _root_.id) (fun x => x.1) := by
    have htail1 : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = false} => E x.1)
        _root_.id (fun x => (E x.1).tail) :=
      PolyTM.tail_bits (PolyTM.restrict (PolyTM.reindex (fun _ => rfl)))
    have hb : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = false} => E x.1)
        encBool (fun x => (E x.1).tail.headD false) :=
      PolyTM.headD_bits false htail1
    have hrest : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = false} => E x.1)
        _root_.id (fun x => (E x.1).tail.tail) :=
      PolyTM.tail_bits htail1
    have hgate : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = false} => E x.1)
        encUpRawGate (fun x => RawGate.const ((E x.1).tail.headD false)) := by
      have h := PolyTM.cons_bits false (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := encBool) (fun _ => rfl))
      have h2 := PolyTM.comp hb h
      obtain ⟨m⟩ := h2
      exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => by simpa [encUpRawGate, encBool] using m.outputsFun x⟩⟩
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.pair hgate hrest)
    rcases x with ⟨⟨g, rest⟩, hg⟩
    cases g with
    | const b => simp [E, encUpRawGate]
    | not s => simp [E, encUpRawGate] at hg
    | and s₁ s₂ => simp [E, encUpRawGate] at hg
  -- Branch 2: head = true (either `.not s` or `.and s₁ s₂`)
  have ht_nonconst : PolyTM (fun x : {p : RawGate × List Bool // (E p).headD false = true} => E x.1)
      (encProd encUpRawGate _root_.id) (fun x => x.1) := by
    let S1 := {p : RawGate × List Bool // (E p).headD false = true}
    let eS1 : S1 → List Bool := fun x => E x.1
    have htail1 : PolyTM eS1 _root_.id (fun x => (E x.1).tail) :=
      PolyTM.tail_bits (PolyTM.restrict (PolyTM.reindex (fun _ => rfl)))
    have hc1 : PolyTM eS1 encBool (fun x => (E x.1).tail.headD false) :=
      PolyTM.headD_bits false htail1
    -- Sub-branch 2a: `.not s` (second bit = false)
    have hf_not : PolyTM (fun y : {x : S1 // (E x.1).tail.headD false = false} => eS1 y.1)
        (encProd encUpRawGate _root_.id) (fun y => y.1.1) := by
      let S2 := {x : S1 // (E x.1).tail.headD false = false}
      let eS2 : S2 → List Bool := fun y => eS1 y.1
      have htail2 : PolyTM eS2
          (fun p : ℕ × List Bool => encNat p.1 ++ p.2)
          (fun y => match h : y.1.1.1 with
            | .not s => (s, y.1.1.2)
            | .const _ => False.elim (by have h1 := y.1.2; simp [E, encUpRawGate, h] at h1)
            | .and _ _ => False.elim (by have h2 := y.2; simp [E, encUpRawGate, h] at h2)) := by
        have ht0 : PolyTM eS2 _root_.id (fun y => E y.1.1) :=
          PolyTM.reindex (ea := eS2) (eb := _root_.id) (f := fun y => E y.1.1) (fun _ => rfl)
        have ht2 : PolyTM eS2 _root_.id (fun y => (E y.1.1).tail.tail) :=
          PolyTM.tail_bits (PolyTM.tail_bits ht0)
        obtain ⟨m⟩ := ht2
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
        rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
        cases g with
        | const _ => simp [E, encUpRawGate] at h1
        | and _ _ => simp [E, encUpRawGate] at h2
        | not s => simpa [E, encUpRawGate] using m.outputsFun ⟨⟨(.not s, rest), h1⟩, h2⟩
      have hsplit := PolyTM.comp htail2 splitEncNat
      have hgate : PolyTM (encProd encNat _root_.id) encUpRawGate (fun p => RawGate.not p.1) := by
        have h := PolyTM.cons_bits true (PolyTM.cons_bits false
          (PolyTM.comp (PolyTM.fst (eb := encNat) (ec := _root_.id))
            (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))))
        obtain ⟨m⟩ := h
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encUpRawGate, encProd] using m.outputsFun p⟩⟩
      refine PolyTM.of_eq (fun y => ?_)
        (PolyTM.comp hsplit (PolyTM.pair hgate (PolyTM.snd (eb := encNat) (ec := _root_.id))))
      rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
      cases g with
      | const _ => simp [E, encUpRawGate] at h1
      | and _ _ => simp [E, encUpRawGate] at h2
      | not s => rfl
    -- Sub-branch 2b: `.and s₁ s₂` (second bit = true)
    have ht_and : PolyTM (fun y : {x : S1 // (E x.1).tail.headD false = true} => eS1 y.1)
        (encProd encUpRawGate _root_.id) (fun y => y.1.1) := by
      let S2 := {x : S1 // (E x.1).tail.headD false = true}
      let eS2 : S2 → List Bool := fun y => eS1 y.1
      have htail2 : PolyTM eS2
          (fun p : (ℕ × ℕ) × List Bool => (encNat p.1.1 ++ encNat p.1.2) ++ p.2)
          (fun y => match h : y.1.1.1 with
            | .and s₁ s₂ => ((s₁, s₂), y.1.1.2)
            | .const _ => False.elim (by have h1 := y.1.2; simp [E, encUpRawGate, h] at h1)
            | .not _ => False.elim (by have h2 := y.2; simp [E, encUpRawGate, h] at h2)) := by
        have ht0 : PolyTM eS2 _root_.id (fun y => E y.1.1) :=
          PolyTM.reindex (ea := eS2) (eb := _root_.id) (f := fun y => E y.1.1) (fun _ => rfl)
        have ht2 : PolyTM eS2 _root_.id (fun y => (E y.1.1).tail.tail) :=
          PolyTM.tail_bits (PolyTM.tail_bits ht0)
        obtain ⟨m⟩ := ht2
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
        rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
        cases g with
        | const _ => simp [E, encUpRawGate] at h1
        | not _ => simp [E, encUpRawGate] at h2
        | and s₁ s₂ => simpa [E, encUpRawGate, List.append_assoc] using m.outputsFun ⟨⟨(.and s₁ s₂, rest), h1⟩, h2⟩
      have hsplit := PolyTM.comp htail2 (splitEncNat.append splitEncNat)
      have hgate : PolyTM (encProd (fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) _root_.id) encUpRawGate
          (fun q => RawGate.and q.1.1 q.1.2) := by
        have h := PolyTM.cons_bits true (PolyTM.cons_bits true
          (PolyTM.comp (PolyTM.fst (eb := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (ec := _root_.id))
            (PolyTM.reindex (ea := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2)
              (eb := _root_.id) (f := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (fun _ => rfl))))
        obtain ⟨m⟩ := h
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => by simpa [encUpRawGate, encProd] using m.outputsFun q⟩⟩
      refine PolyTM.of_eq (fun y => ?_)
        (PolyTM.comp hsplit (PolyTM.pair hgate
          (PolyTM.snd (eb := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (ec := _root_.id))))
      rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
      cases g with
      | const _ => simp [E, encUpRawGate] at h1
      | not _ => simp [E, encUpRawGate] at h2
      | and s₁ s₂ => rfl
    exact PolyTM.of_eq (fun x => by cases (E x.1).tail.headD false <;> rfl)
      (PolyTM.ite_subtype (f := fun x => x.1) (g := fun x => x.1) hc1 ht_and hf_not)
  exact PolyTM.of_eq (fun p => by cases (E p).headD false <;> rfl)
    (PolyTM.ite_subtype (f := _root_.id) (g := _root_.id) hc0 ht_nonconst hf_const)

abbrev RowSysRawTerm := List ℕ × List ℕ
def encRawRowTerm (t : RowSysRawTerm) : List Bool := encList encNat t.1 ++ encList encNat t.2

lemma splitEncRawRowTerm : HasPolySplitter encRawRowTerm :=
  (splitEncList splitEncNat).append (splitEncList splitEncNat)

abbrev RawRowSys :=
  ℕ × (List IntVec2 × (ℕ × (ℕ × (List RawGate × (ℕ × (ℕ × (ℕ × (List (List RowSysRawTerm) × Option (List RowSysRawTerm)))))))))

private abbrev Rrs8 := List (List RowSysRawTerm) × Option (List RowSysRawTerm)
private abbrev Rrs7 := ℕ × Rrs8
private abbrev Rrs6 := ℕ × Rrs7
private abbrev Rrs5 := ℕ × Rrs6
private abbrev Rrs4 := List RawGate × Rrs5
private abbrev Rrs3 := ℕ × Rrs4
private abbrev Rrs2 := ℕ × Rrs3
private abbrev Rrs1 := List IntVec2 × Rrs2

private abbrev encRrs8 (t : Rrs8) : List Bool :=
  encList (encList encRawRowTerm) t.1 ++ encOption (encList encRawRowTerm) t.2
private abbrev encRrs7 (t : Rrs7) : List Bool := encNat t.1 ++ encRrs8 t.2
private abbrev encRrs6 (t : Rrs6) : List Bool := encNat t.1 ++ encRrs7 t.2
private abbrev encRrs5 (t : Rrs5) : List Bool := encNat t.1 ++ encRrs6 t.2
private abbrev encRrs4 (t : Rrs4) : List Bool := encList encUpRawGate t.1 ++ encRrs5 t.2
private abbrev encRrs3 (t : Rrs3) : List Bool := encNat t.1 ++ encRrs4 t.2
private abbrev encRrs2 (t : Rrs2) : List Bool := encNat t.1 ++ encRrs3 t.2
private abbrev encRrs1 (t : Rrs1) : List Bool := encList encIntVec2 t.1 ++ encRrs2 t.2

abbrev encRawRowSys (r : RawRowSys) : List Bool := encNat r.1 ++ encRrs1 r.2

/-! ## Section 3: Field Extractors & Bit-Level Formula Encoders -/

private lemma rrs_m_polyTM : PolyTM encRawRowSys encNat (fun r => r.1) :=
  splitEncNat.fst_concat (eb := encRrs1)
private lemma rrs_t1_polyTM : PolyTM encRawRowSys encRrs1 (fun r => r.2) :=
  splitEncNat.snd_concat (eb := encRrs1)
private lemma rrs_vecs_polyTM : PolyTM encRawRowSys (encList encIntVec2) (fun r => r.2.1) :=
  PolyTM.comp rrs_t1_polyTM ((splitEncList splitEncIntVec2).fst_concat (eb := encRrs2))
private lemma rrs_t2_polyTM : PolyTM encRawRowSys encRrs2 (fun r => r.2.2) :=
  PolyTM.comp rrs_t1_polyTM ((splitEncList splitEncIntVec2).snd_concat (eb := encRrs2))
private lemma rrs_numInputs_polyTM : PolyTM encRawRowSys encNat (fun r => r.2.2.1) :=
  PolyTM.comp rrs_t2_polyTM (splitEncNat.fst_concat (eb := encRrs3))
private lemma rrs_t3_polyTM : PolyTM encRawRowSys encRrs3 (fun r => r.2.2.2) :=
  PolyTM.comp rrs_t2_polyTM (splitEncNat.snd_concat (eb := encRrs3))
private lemma rrs_numGates_polyTM : PolyTM encRawRowSys encNat (fun r => r.2.2.2.1) :=
  PolyTM.comp rrs_t3_polyTM (splitEncNat.fst_concat (eb := encRrs4))
private lemma rrs_t4_polyTM : PolyTM encRawRowSys encRrs4 (fun r => r.2.2.2.2) :=
  PolyTM.comp rrs_t3_polyTM (splitEncNat.snd_concat (eb := encRrs4))
private lemma rrs_gates_polyTM : PolyTM encRawRowSys (encList encUpRawGate) (fun r => r.2.2.2.2.1) :=
  PolyTM.comp rrs_t4_polyTM ((splitEncList splitEncUpRawGate).fst_concat (eb := encRrs5))
private lemma rrs_t5_polyTM : PolyTM encRawRowSys encRrs5 (fun r => r.2.2.2.2.2) :=
  PolyTM.comp rrs_t4_polyTM ((splitEncList splitEncUpRawGate).snd_concat (eb := encRrs5))
private lemma rrs_accWire_polyTM : PolyTM encRawRowSys encNat (fun r => r.2.2.2.2.2.1) :=
  PolyTM.comp rrs_t5_polyTM (splitEncNat.fst_concat (eb := encRrs6))
private lemma rrs_t6_polyTM : PolyTM encRawRowSys encRrs6 (fun r => r.2.2.2.2.2.2) :=
  PolyTM.comp rrs_t5_polyTM (splitEncNat.snd_concat (eb := encRrs6))
private lemma rrs_coeffWidth_polyTM : PolyTM encRawRowSys encNat (fun r => r.2.2.2.2.2.2.1) :=
  PolyTM.comp rrs_t6_polyTM (splitEncNat.fst_concat (eb := encRrs7))
private lemma rrs_t7_polyTM : PolyTM encRawRowSys encRrs7 (fun r => r.2.2.2.2.2.2.2) :=
  PolyTM.comp rrs_t6_polyTM (splitEncNat.snd_concat (eb := encRrs7))
private lemma rrs_k_polyTM : PolyTM encRawRowSys encNat (fun r => r.2.2.2.2.2.2.2.1) :=
  PolyTM.comp rrs_t7_polyTM (splitEncNat.fst_concat (eb := encRrs8))
private lemma rrs_t8_polyTM : PolyTM encRawRowSys encRrs8 (fun r => r.2.2.2.2.2.2.2.2) :=
  PolyTM.comp rrs_t7_polyTM (splitEncNat.snd_concat (eb := encRrs8))
private lemma rrs_rowTerms_polyTM :
    PolyTM encRawRowSys (encList (encList encRawRowTerm)) (fun r => r.2.2.2.2.2.2.2.2.1) :=
  PolyTM.comp rrs_t8_polyTM ((splitEncList (splitEncList splitEncRawRowTerm)).fst_concat
    (eb := encOption (encList encRawRowTerm)))
private lemma rrs_strictRow_polyTM :
    PolyTM encRawRowSys (encOption (encList encRawRowTerm)) (fun r => r.2.2.2.2.2.2.2.2.2) :=
  PolyTM.comp rrs_t8_polyTM ((splitEncList (splitEncList splitEncRawRowTerm)).snd_concat
    (eb := encOption (encList encRawRowTerm)))

/-- Raw monomial `(coeff, exps)` encoded as `encInt coeff ++ encList encUnary exps`. -/
abbrev RawMonomial := ℤ × List ℕ
def encRawMonomial (mon : RawMonomial) : List Bool := encInt mon.1 ++ encList encUnary mon.2

lemma splitEncRawMonomial : HasPolySplitter encRawMonomial :=
  splitEncInt.append (splitEncList splitEncUnary)

/-- Build `encQFFormula (QFFormula.bigAnd fs)` from the list of encoded formula bit-lists. -/
def rawBigAndBits (fs : List (List Bool)) : List Bool :=
  fs.reverse.foldl (fun acc f => true :: false :: true :: (f ++ acc)) [false, true, true]

lemma rawBigAndBits_nil : rawBigAndBits [] = [false, true, true] := rfl

lemma rawBigAndBits_cons (f : List Bool) (fs : List (List Bool)) :
    rawBigAndBits (f :: fs) = true :: false :: true :: (f ++ rawBigAndBits fs) := by
  simp [rawBigAndBits]

lemma rawBigAndBits_polyTM : PolyTM (encList encBits) _root_.id rawBigAndBits := by
  let eU : Unit → List Bool := fun _ => []
  let E := encProd eU (encProd _root_.id encBits)
  let step : Unit × List Bool × List Bool → List Bool := fun t =>
    true :: false :: true :: (t.2.2 ++ t.2.1)
  have hstep : PolyTM E _root_.id step := by
    have hsnd : PolyTM E (encProd _root_.id encBits) Prod.snd := PolyTM.snd
    have hacc : PolyTM E _root_.id (fun t => t.2.1) := PolyTM.fst_of hsnd
    have hf0 := PolyTM.comp (PolyTM.snd_of hsnd) bits_of_encBits
    have hf : PolyTM E _root_.id (fun t => t.2.2) := PolyTM.of_eq (fun _ => rfl) hf0
    exact PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true (PolyTM.append_bits hf hacc)))
  have hfold := PolyTM.listFoldl splitEncBits hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      have hgen : ∀ (xs : List (List Bool)) (acc : List Bool),
          (xs.foldl (fun a f => true :: false :: true :: (f ++ a)) acc).length ≤
            acc.length + 3 * (encList encBits xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp [encList]
        | cons f t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append, encBits_length]
          have h1 := ih (true :: false :: true :: (f ++ acc))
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
      (fun fs => ((), ([false, true, true], fs.reverse))) :=
    PolyTM.pair (PolyTM.const _ eU ())
      (PolyTM.pair (PolyTM.const _ _root_.id [false, true, true]) (PolyTM.listReverse splitEncBits))
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) hcomp

/-- Encode a sparse polynomial as an atomic `eqZero` formula bit-list: `false :: false :: false :: encList encRawMonomial p`. -/
def rawAtomEqZeroBits (p : List RawMonomial) : List Bool :=
  false :: false :: false :: encList encRawMonomial p

/-- Encode a sparse polynomial as an atomic `geZero` formula bit-list: `false :: false :: true :: encList encRawMonomial p`. -/
def rawAtomGeZeroBits (p : List RawMonomial) : List Bool :=
  false :: false :: true :: encList encRawMonomial p

/-- Encode `¬ (geZero p)` formula bit-list. -/
def rawNotGeZeroBits (p : List RawMonomial) : List Bool :=
  true :: false :: false :: false :: false :: true :: encList encRawMonomial p

lemma rawAtomEqZeroBits_polyTM : PolyTM (encList encRawMonomial) encBits rawAtomEqZeroBits := by
  have h0 : PolyTM (encList encRawMonomial) _root_.id (encList encRawMonomial) :=
    PolyTM.reindex (fun _ => rfl)
  have h1 := PolyTM.cons_bits false (PolyTM.cons_bits false (PolyTM.cons_bits false h0))
  have h2 := PolyTM.comp h1 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h2

lemma rawAtomGeZeroBits_polyTM : PolyTM (encList encRawMonomial) encBits rawAtomGeZeroBits := by
  have h0 : PolyTM (encList encRawMonomial) _root_.id (encList encRawMonomial) :=
    PolyTM.reindex (fun _ => rfl)
  have h1 := PolyTM.cons_bits false (PolyTM.cons_bits false (PolyTM.cons_bits true h0))
  have h2 := PolyTM.comp h1 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h2

lemma rawNotGeZeroBits_polyTM : PolyTM (encList encRawMonomial) encBits rawNotGeZeroBits := by
  have h0 : PolyTM (encList encRawMonomial) _root_.id (encList encRawMonomial) :=
    PolyTM.reindex (fun _ => rfl)
  have h1 := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits false
    (PolyTM.cons_bits false (PolyTM.cons_bits false (PolyTM.cons_bits true h0)))))
  have h2 := PolyTM.comp h1 encBits_of_bits
  exact PolyTM.of_eq (fun _ => rfl) h2

/-- `IntVec2.normSq` in `PolyTM`. -/
lemma intVec2NormSq_polyTM : PolyTM encIntVec2 encInt (fun v => v.normSq) := by
  have ha : PolyTM encIntVec2 encInt IntVec2.a := by
    obtain ⟨m⟩ := splitEncInt.fst_concat (eb := encInt)
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun v => by simpa [encIntVec2] using m.outputsFun (v.a, v.b)⟩⟩
  have hb : PolyTM encIntVec2 encInt IntVec2.b := by
    obtain ⟨m⟩ := splitEncInt.snd_concat (eb := encInt)
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun v => by simpa [encIntVec2] using m.outputsFun (v.a, v.b)⟩⟩
  refine PolyTM.of_eq (fun v => ?_)
    (PolyTM.comp₂ (PolyTM.comp₂ ha ha PolyTM.intMul) (PolyTM.comp₂ hb hb PolyTM.intMul) PolyTM.intAdd)
  simp [IntVec2.normSq, sq]

/-! ## Section 4: Raw `rowSystemToPLLETR` & `PolyTM` Proof Under Polynomial Bound -/

/-- Raw exponent vector for `encodeRowTermPoly`: `baseExps v = ∑_{e < m} (if v = W + alphaWires[e]*m + e then 1 else 0)`. -/
def rawBaseExps (W m numVars : ℕ) (alphaWires : List ℕ) : List ℕ :=
  (List.range numVars).map fun v =>
    (List.range m).foldl (fun acc e =>
      if v == W + alphaWires.getD e 0 * m + e then acc + 1 else acc) 0

def rawAddExp (exps : List ℕ) (wVar : ℕ) : List ℕ :=
  (List.range exps.length).map fun v => exps.getD v 0 + (if v == wVar then 1 else 0)

def rawEncodeRowTermPoly (W m numVars coeffWidth : ℕ) (sgn : ℤ) (term : RowSysRawTerm) :
    List RawMonomial :=
  let base := rawBaseExps W m numVars term.2
  if coeffWidth == 0 then []
  else
    let lowMons := (List.range (coeffWidth - 1)).map fun i =>
      (sgn * (2 : ℤ) ^ i, rawAddExp base (term.1.getD i 0))
    let msbMon : RawMonomial :=
      (-sgn * (2 : ℤ) ^ (coeffWidth - 1), rawAddExp base (term.1.getD (coeffWidth - 1) 0))
    let constMon : RawMonomial := (-sgn, base)
    lowMons ++ [msbMon, constMon]

def rawSmConst (numVars : ℕ) (c : ℤ) : RawMonomial :=
  (c, (List.range numVars).map fun _ => 0)

def rawSmLinear (numVars : ℕ) (c : ℤ) (v : ℕ) : RawMonomial :=
  (c, (List.range numVars).map fun i => if i == v then 1 else 0)

def rawSmSq (numVars : ℕ) (c : ℤ) (v : ℕ) : RawMonomial :=
  (c, (List.range numVars).map fun i => if i == v then 2 else 0)

def rawSmMul (numVars : ℕ) (c : ℤ) (u v : ℕ) : RawMonomial :=
  (c, (List.range numVars).map fun i => (if i == u then 1 else 0) + (if i == v then 1 else 0))

/-- Full raw `rowSystemToPLLETR` returning the exact bit-string `encodePLLETR (rowSystemToPLLETR S)`. -/
def rawRowSystemToPLLETRBits (r : RawRowSys) : List Bool :=
  let m := r.1
  let vecs := r.2.1
  let numInputs := r.2.2.1
  let numGates := r.2.2.2.1
  let gates := r.2.2.2.2.1
  let accWire := r.2.2.2.2.2.1
  let coeffWidth := r.2.2.2.2.2.2.1
  let rowTerms := r.2.2.2.2.2.2.2.2.1
  let strictRow := r.2.2.2.2.2.2.2.2.2
  let W := numInputs + numGates
  let numVars := W + W * m
  let pairs : List IntVec2 := ⟨1, 0, Or.inl one_ne_zero⟩ :: vecs
  let wireSignFs : List (List Bool) :=
    (List.range W).map fun w =>
      rawAtomEqZeroBits [rawSmSq numVars 1 w, rawSmConst numVars (-1)]
  let gateFs : List (List Bool) :=
    (List.range numGates).map fun k =>
      let outVar := numInputs + k
      match gates.getD k (.const false) with
      | .const b =>
        rawAtomEqZeroBits [rawSmLinear numVars 1 outVar, rawSmConst numVars (if b then -1 else 1)]
      | .not src =>
        rawAtomEqZeroBits [rawSmLinear numVars 1 outVar, rawSmLinear numVars 1 src]
      | .and s₁ s₂ =>
        rawAtomEqZeroBits [rawSmMul numVars 1 s₁ s₂, rawSmLinear numVars 1 s₁,
          rawSmLinear numVars 1 s₂, rawSmLinear numVars (-2) outVar, rawSmConst numVars (-1)]
  let accF : List Bool :=
    rawAtomEqZeroBits [rawSmLinear numVars 1 accWire, rawSmConst numVars (-1)]
  let selFs : List (List Bool) :=
    (List.range W).flatMap fun w =>
      (List.range m).flatMap fun e =>
        let d : ℤ := (vecs.getD e ⟨1, 0, Or.inl one_ne_zero⟩).normSq
        let yV := W + w * m + e
        [ rawAtomGeZeroBits [rawSmLinear numVars 1 yV],
          rawAtomEqZeroBits [rawSmSq numVars 2 yV, rawSmLinear numVars (-(d - 1)) w,
            rawSmConst numVars (-(d + 1))] ]
  let weakRowFs : List (List Bool) :=
    rowTerms.map fun terms =>
      rawAtomGeZeroBits (terms.flatMap (rawEncodeRowTermPoly W m numVars coeffWidth 1))
  let strictRowFs : List (List Bool) :=
    match strictRow with
    | none => []
    | some ts =>
      [rawNotGeZeroBits (ts.flatMap (rawEncodeRowTermPoly W m numVars coeffWidth (-1)))]
  encNat (1 + m) ++ encList encIntVec2 pairs ++ encNat numVars ++
    rawBigAndBits (wireSignFs ++ gateFs ++ [accF] ++ selFs ++ weakRowFs ++ strictRowFs)

/-- Bounded subtype of `RawRowSys`: `numInputs ≤ P(|enc|)` and `coeffWidth ≤ |enc|`. -/
def BoundedRawRowSys (P : Polynomial ℕ) :=
  { r : RawRowSys //
    r.2.2.1 ≤ P.eval (encRawRowSys r).length ∧
    r.2.2.2.2.2.2.1 ≤ (encRawRowSys r).length ∧
    r.1 ≤ (encRawRowSys r).length ∧
    r.2.2.2.1 ≤ (encRawRowSys r).length }

private lemma rawRowSys_sub_m {P : Polynomial ℕ} (x : BoundedRawRowSys P) :
    x.1.1 ≤ (encRawRowSys x.1).length := x.2.2.2.1

private lemma rawRowSys_sub_numGates {P : Polynomial ℕ} (x : BoundedRawRowSys P) :
    x.1.2.2.2.1 ≤ (encRawRowSys x.1).length := x.2.2.2.2

private lemma rawRowSys_sub_W {P : Polynomial ℕ} (x : BoundedRawRowSys P) :
    x.1.2.2.1 + x.1.2.2.2.1 ≤ (P + Polynomial.X).eval (encRawRowSys x.1).length := by
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  have h1 := x.2.1
  have h2 := x.2.2.2.2
  omega

private lemma rawRowSys_sub_numVars {P : Polynomial ℕ} (x : BoundedRawRowSys P) :
    (x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1 ≤
      ((P + Polynomial.X) * (Polynomial.X + Polynomial.C 1)).eval (encRawRowSys x.1).length := by
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hW := rawRowSys_sub_W x
  simp only [Polynomial.eval_add, Polynomial.eval_X] at hW
  have hm := x.2.2.2.1
  nlinarith

/-! ## Section 4: Unconditional `PolyTM` Builders Taking Precomputed Ranges -/

/-- Monomial helpers taking `varRange = List.range numVars`. -/
def rawSmConstR (varRange : List ℕ) (c : ℤ) : RawMonomial :=
  (c, varRange.map fun _ => 0)

def rawSmLinearR (varRange : List ℕ) (c : ℤ) (v : ℕ) : RawMonomial :=
  (c, varRange.map fun i => if i == v then 1 else 0)

def rawSmSqR (varRange : List ℕ) (c : ℤ) (v : ℕ) : RawMonomial :=
  (c, varRange.map fun i => if i == v then 2 else 0)

def rawSmMulR (varRange : List ℕ) (c : ℤ) (u v : ℕ) : RawMonomial :=
  (c, varRange.map fun i => (if i == u then 1 else 0) + (if i == v then 1 else 0))

lemma rawSmConstR_polyTM :
    PolyTM (encProd (encList encNat) encInt) encRawMonomial (fun p => rawSmConstR p.1 p.2) := by
  let eU : Unit → List Bool := fun _ => []
  have hzero : PolyTM (encProd eU encNat) encUnary (fun _ => 0) :=
    PolyTM.const _ encUnary 0
  have hexps : PolyTM (encProd (encList encNat) encInt) (encList encUnary)
      (fun p => p.1.map fun _ => 0) :=
    PolyTM.comp₂ (PolyTM.const _ eU ()) PolyTM.fst
      (PolyTM.listMap (f := fun _ _ => 0) splitEncNat hzero)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat PolyTM.snd hexps)

lemma rawSmLinearR_polyTM :
    PolyTM (encProd (encList encNat) (encProd encInt encNat)) encRawMonomial
      (fun p => rawSmLinearR p.1 p.2.1 p.2.2) := by
  have hbit : PolyTM (encProd encNat encNat) encUnary (fun q => if q.2 == q.1 then 1 else 0) :=
    PolyTM.ite (PolyTM.comp₂ PolyTM.snd PolyTM.fst PolyTM.natBeq)
      (PolyTM.const _ encUnary 1) (PolyTM.const _ encUnary 0)
  have hexps : PolyTM (encProd (encList encNat) (encProd encInt encNat)) (encList encUnary)
      (fun p => p.1.map fun i => if i == p.2.2 then 1 else 0) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) PolyTM.fst
      (PolyTM.listMap (f := fun v i => if i == v then 1 else 0) splitEncNat hbit)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.fst_of PolyTM.snd) hexps)

lemma rawSmSqR_polyTM :
    PolyTM (encProd (encList encNat) (encProd encInt encNat)) encRawMonomial
      (fun p => rawSmSqR p.1 p.2.1 p.2.2) := by
  have hbit : PolyTM (encProd encNat encNat) encUnary (fun q => if q.2 == q.1 then 2 else 0) :=
    PolyTM.ite (PolyTM.comp₂ PolyTM.snd PolyTM.fst PolyTM.natBeq)
      (PolyTM.const _ encUnary 2) (PolyTM.const _ encUnary 0)
  have hexps : PolyTM (encProd (encList encNat) (encProd encInt encNat)) (encList encUnary)
      (fun p => p.1.map fun i => if i == p.2.2 then 2 else 0) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) PolyTM.fst
      (PolyTM.listMap (f := fun v i => if i == v then 2 else 0) splitEncNat hbit)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.fst_of PolyTM.snd) hexps)

lemma rawSmMulR_polyTM :
    PolyTM (encProd (encList encNat) (encProd encInt (encProd encNat encNat))) encRawMonomial
      (fun p => rawSmMulR p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encProd (encProd encNat encNat) encNat
  have hu : PolyTM E encNat (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have hv : PolyTM E encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
  have hi : PolyTM E encNat Prod.snd := PolyTM.snd
  have heq1 := PolyTM.comp₂ hi hu PolyTM.natBeq
  have heq2 := PolyTM.comp₂ hi hv PolyTM.natBeq
  have hval : PolyTM E encUnary (fun q => (if q.2 == q.1.1 then 1 else 0) + (if q.2 == q.1.2 then 1 else 0)) :=
    PolyTM.of_eq (fun q => by cases (q.2 == q.1.1) <;> cases (q.2 == q.1.2) <;> rfl)
      (PolyTM.ite heq1
        (PolyTM.ite heq2 (PolyTM.const E encUnary 2) (PolyTM.const E encUnary 1))
        (PolyTM.ite heq2 (PolyTM.const E encUnary 1) (PolyTM.const E encUnary 0)))
  have hexps : PolyTM (encProd (encList encNat) (encProd encInt (encProd encNat encNat))) (encList encUnary)
      (fun p => p.1.map fun i => (if i == p.2.2.1 then 1 else 0) + (if i == p.2.2.2 then 1 else 0)) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) PolyTM.fst
      (PolyTM.listMap (f := fun (uv : ℕ × ℕ) i => (if i == uv.1 then 1 else 0) + (if i == uv.2 then 1 else 0))
        splitEncNat hval)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.fst_of PolyTM.snd) hexps)

/-- Compute `baseExps v` for one `v`, plus optional `+ 1` if `v == wVar` (when `addW = true`),
directly as `encUnary`. -/
def rawTermExpAt (W m : ℕ) (mRange alphaWires : List ℕ) (addW : Bool) (wVar v : ℕ) : ℕ :=
  mRange.foldl (fun acc e => if v == W + alphaWires.getD e 0 * m + e then acc + 1 else acc) 0 +
    (if addW && (v == wVar) then 1 else 0)

lemma rawTermExpAt_le (W m : ℕ) (mRange alphaWires : List ℕ) (addW : Bool) (wVar v : ℕ) :
    rawTermExpAt W m mRange alphaWires addW wVar v ≤ mRange.length + 1 := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a e => if v == W + alphaWires.getD e 0 * m + e then a + 1 else a) acc ≤ acc + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons e t ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      by_cases hc : (v == W + alphaWires.getD e 0 * m + e) = true
      · simp only [hc, ↓reduceIte]; have h1 := ih (acc + 1); omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; have h1 := ih acc; omega
  unfold rawTermExpAt
  have h := hgen mRange 0
  split_ifs <;> omega

lemma rawTermExpAt_polyTM :
    PolyTM
      (encProd
        (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))
        (encProd (encProd encBool encNat) encNat))
      encUnary
      (fun p => rawTermExpAt p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let Ctx := ((ℕ × ℕ) × (List ℕ × List ℕ)) × ((Bool × ℕ) × ℕ)
  let eCtx : Ctx → List Bool :=
    encProd
      (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))
      (encProd (encProd encBool encNat) encNat)
  -- Fold over mRange
  let FArg := (ℕ × ℕ) × (List ℕ × ℕ) -- ((W, m), (alphaWires, v))
  let eFArg : FArg → List Bool := encProd (encProd encNat encNat) (encProd (encList encNat) encNat)
  let fstep : FArg × ℕ × ℕ → ℕ := fun t =>
    if t.1.2.2 == t.1.1.1 + t.1.2.1.getD t.2.2 0 * t.1.1.2 + t.2.2 then t.2.1 + 1 else t.2.1
  have hfstep : PolyTM (encProd eFArg (encProd encNat encNat)) encNat fstep := by
    let E := encProd eFArg (encProd encNat encNat)
    have hW : PolyTM E encNat (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hm : PolyTM E encNat (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hα : PolyTM E (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hv : PolyTM E encNat (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hacc : PolyTM E encNat (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have he : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hget := PolyTM.comp₂ hα he (PolyTM.listGetD splitEncNat 0)
    have hrhs := PolyTM.comp₂ (PolyTM.comp₂ hW (PolyTM.comp₂ hget hm PolyTM.natMul) PolyTM.natAdd) he PolyTM.natAdd
    exact PolyTM.ite (PolyTM.comp₂ hv hrhs PolyTM.natBeq) (PolyTM.comp hacc PolyTM.natSucc) hacc
  have hfold := PolyTM.listFoldl splitEncNat hfstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun fa s₀ l k _ => by
      have hgen : ∀ (xs : List ℕ) (acc : ℕ),
          xs.foldl (fun a e => fstep (fa, a, e)) acc ≤ acc + xs.length := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons e t ih =>
          intro acc; simp only [List.foldl_cons, List.length_cons]
          have h1 := ih (fstep (fa, acc, e))
          have h2 : fstep (fa, acc, e) ≤ acc + 1 := by dsimp only [fstep]; split_ifs <;> omega
          omega
      have h1 := hgen (l.take k) s₀
      have htake : (l.take k).length ≤ l.length := by simp
      have hlen_l := encList_length_ge encNat l
      have hbit : natBitLen ((l.take k).foldl (fun a e => fstep (fa, a, e)) s₀) ≤
          natBitLen s₀ + l.length + 1 := by
        have hle : (l.take k).foldl (fun a e => fstep (fa, a, e)) s₀ ≤ s₀ + l.length := by omega
        have hmono : natBitLen ((l.take k).foldl (fun a e => fstep (fa, a, e)) s₀) ≤ natBitLen (s₀ + l.length) :=
          Nat.add_le_add_right (Nat.log_mono_right hle) 1
        have hsum : natBitLen (s₀ + l.length) ≤ natBitLen s₀ + l.length + 1 := by
          unfold natBitLen
          have hs_lt : s₀ < 2 ^ (Nat.log 2 s₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) s₀
          have hl_lt : l.length < 2 ^ (l.length + 1) := by
            have := Nat.lt_two_pow_self (n := l.length)
            have : 2 ^ l.length ≤ 2 ^ (l.length + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
            omega
          have hpow : s₀ + l.length < 2 ^ (Nat.log 2 s₀ + 1 + l.length + 1) := by
            have h2a : 2 ^ (Nat.log 2 s₀ + 1) ≤ 2 ^ (Nat.log 2 s₀ + 1 + l.length) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2b : 2 ^ (l.length + 1) ≤ 2 ^ (Nat.log 2 s₀ + 1 + l.length) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ']
            omega
          by_cases h0 : s₀ + l.length = 0
          · simp [h0]
          · have := (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hpow
            omega
        omega
      have h2 := encNat_length_le ((l.take k).foldl (fun a e => fstep (fa, a, e)) s₀)
      have hs0 : natBitLen s₀ ≤ (encProd eFArg (encProd encNat (encList encNat)) (fa, s₀, l)).length :=
        le_trans (natBitLen_le_encNat_length s₀)
          (le_trans (left_le_encProd_length encNat (encList encNat) (s₀, l))
            (right_le_encProd_length _ _ (fa, s₀, l)))
      have hl : (encList encNat l).length ≤ (encProd eFArg (encProd encNat (encList encNat)) (fa, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length _ _ (fa, s₀, l))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hfa : PolyTM eCtx eFArg (fun p => (p.1.1, (p.1.2.2, p.2.2))) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.fst)
      (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
  have hmR : PolyTM eCtx (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hbase : PolyTM eCtx encNat (fun p =>
      p.1.2.1.foldl (fun acc e => if p.2.2 == p.1.1.1 + p.1.2.2.getD e 0 * p.1.1.2 + e then acc + 1 else acc) 0) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hfa (PolyTM.pair (PolyTM.const eCtx encNat 0) hmR)) hfold)
  have haddW : PolyTM eCtx encBool (fun p => p.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hwVar : PolyTM eCtx encNat (fun p => p.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hv : PolyTM eCtx encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hbonus : PolyTM eCtx encNat (fun p => if p.2.1.1 && (p.2.2 == p.2.1.2) then 1 else 0) :=
    PolyTM.ite (PolyTM.comp₂ haddW (PolyTM.comp₂ hv hwVar PolyTM.natBeq) PolyTM.band)
      (PolyTM.const eCtx encNat 1) (PolyTM.const eCtx encNat 0)
  have hnat : PolyTM eCtx encNat
      (fun p => rawTermExpAt p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2) :=
    PolyTM.comp₂ hbase hbonus PolyTM.natAdd
  refine PolyTM.natToUnary hnat (Polynomial.X + Polynomial.C 1) (fun p => ?_)
  have h1 := rawTermExpAt_le p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2
  have h2 := encList_length_ge encNat p.1.2.1
  have h3 : (encList encNat p.1.2.1).length ≤ (eCtx p).length :=
    le_trans (left_le_encProd_length (encList encNat) (encList encNat) p.1.2)
      (le_trans (right_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p))
  dsimp only [eCtx] at h3
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- Raw `encodeRowTermPoly` taking precomputed `mRange`, `varRange`, `cwRange` (`List.range (cw - 1)`).
Uses `min · cwRange.length` so `2^·` is unconditionally polynomially bounded; equals exact `2^·` when `cwRange = List.range (cw - 1)`. -/
def rawEncodeRowTermPolyR (W m cw : ℕ) (mRange varRange cwRange : List ℕ) (sgn : ℤ) (term : RowSysRawTerm) :
    List RawMonomial :=
  if cw == 0 then []
  else
    let lowMons : List RawMonomial :=
      cwRange.map fun i =>
        (sgn * ((2 ^ min i cwRange.length : ℕ) : ℤ),
          varRange.map fun v => rawTermExpAt W m mRange term.2 true (term.1.getD i 0) v)
    let msbMon : RawMonomial :=
      (-sgn * ((2 ^ min (cw - 1) cwRange.length : ℕ) : ℤ),
        varRange.map fun v => rawTermExpAt W m mRange term.2 true (term.1.getD (cw - 1) 0) v)
    let constMon : RawMonomial :=
      (-sgn,
        varRange.map fun v => rawTermExpAt W m mRange term.2 false 0 v)
    lowMons ++ [msbMon, constMon]

lemma rawEncodeRowTermPolyR_polyTM :
    PolyTM
      (encProd
        (encProd (encProd (encProd encNat encNat) encNat)
          (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))
        (encProd encInt encRawRowTerm))
      (encList encRawMonomial)
      (fun p =>
        let W := p.1.1.1.1
        let m := p.1.1.1.2
        let cw := p.1.1.2
        let mRange := p.1.2.1
        let varRange := p.1.2.2.1
        let cwRange := p.1.2.2.2
        rawEncodeRowTermPolyR W m cw mRange varRange cwRange p.2.1 p.2.2) := by
  let Ctx := (((ℕ × ℕ) × ℕ) × (List ℕ × (List ℕ × List ℕ))) × (ℤ × RowSysRawTerm)
  let eCtx : Ctx → List Bool :=
    encProd
      (encProd (encProd (encProd encNat encNat) encNat)
        (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))
      (encProd encInt encRawRowTerm)
  have hW : PolyTM eCtx encNat (fun p => p.1.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hm : PolyTM eCtx encNat (fun p => p.1.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
  have hcw : PolyTM eCtx encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hmR : PolyTM eCtx (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hvR : PolyTM eCtx (encList encNat) (fun p => p.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hcwR : PolyTM eCtx (encList encNat) (fun p => p.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hsgn : PolyTM eCtx encInt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hcoeffW : PolyTM eCtx (encList encNat) (fun p => p.2.2.1) :=
    PolyTM.comp (PolyTM.snd_of PolyTM.snd) (splitEncList splitEncNat).fst_concat
  have halphaW : PolyTM eCtx (encList encNat) (fun p => p.2.2.2) :=
    PolyTM.comp (PolyTM.snd_of PolyTM.snd) (splitEncList splitEncNat).snd_concat
  -- Helper: compute the exponent list for a given `(addW, wVar)`
  have hexpsFor : ∀ (fAdd : Ctx → Bool) (fW : Ctx → ℕ),
      PolyTM eCtx encBool fAdd → PolyTM eCtx encNat fW →
      PolyTM eCtx (encList encUnary)
        (fun p => p.1.2.2.1.map fun v => rawTermExpAt p.1.1.1.1 p.1.1.1.2 p.1.2.1 p.2.2.2 (fAdd p) (fW p) v) := by
    intro fAdd fW hfAdd hfW
    let eArg := encProd (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))
      (encProd encBool encNat)
    have harg : PolyTM eCtx eArg (fun p => (((p.1.1.1.1, p.1.1.1.2), (p.1.2.1, p.2.2.2)), (fAdd p, fW p))) :=
      PolyTM.pair (PolyTM.pair (PolyTM.pair hW hm) (PolyTM.pair hmR halphaW)) (PolyTM.pair hfAdd hfW)
    have hstep : PolyTM (encProd eArg encNat) encUnary
        (fun q => rawTermExpAt q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2) :=
      PolyTM.of_eq (fun _ => rfl)
        (PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd))
          rawTermExpAt_polyTM)
    exact PolyTM.comp₂ harg hvR
      (PolyTM.listMap (f := fun a v => rawTermExpAt a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1 a.2.2 v)
        splitEncNat hstep)
  -- Helper for lowMons: given `(p, i)` with `i` clamped to `min i p.2.2.1.length` (Wait: `i` is in `cwRange`!
  -- To bound `2^i` unconditionally, use `min i (cwRange.length + 1)`? Wait: if `cwRange = List.range (cw - 1)`,
  -- for every `i ∈ cwRange`, `i < cw - 1 = cwRange.length`! So `min i cwRange.length = i`!)
  let mkLow : Ctx → ℕ → RawMonomial := fun p i =>
    let i' := min i p.1.2.2.2.length
    (p.2.1 * ((2 ^ i' : ℕ) : ℤ),
      p.1.2.2.1.map fun v => rawTermExpAt p.1.1.1.1 p.1.1.1.2 p.1.2.1 p.2.2.2 true (p.2.2.1.getD i 0) v)
  have hmkLow : PolyTM (encProd eCtx encNat) encRawMonomial (fun q => mkLow q.1 q.2) := by
    let E := encProd eCtx encNat
    have hp : PolyTM E eCtx Prod.fst := PolyTM.fst
    have hi : PolyTM E encNat Prod.snd := PolyTM.snd
    have hcwR1 := PolyTM.comp hp hcwR
    have hcwRlen : PolyTM E encNat (fun q => q.1.1.2.2.2.length) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hcwR1 (PolyTM.listLen splitEncNat))
    have hi' : PolyTM E encNat (fun q => min q.2 q.1.1.2.2.2.length) :=
      PolyTM.of_eq (fun q => by by_cases h : q.2 ≤ q.1.1.2.2.2.length <;> simp [h, Nat.min_def])
        (PolyTM.ite (PolyTM.comp₂ hi hcwRlen PolyTM.natBle) hi hcwRlen)
    have hpow2 : PolyTM E encNat (fun q => 2 ^ min q.2 q.1.1.2.2.2.length) :=
      pow2_polyTM hi' Polynomial.X (fun q => by
        have h1 : min q.2 q.1.1.2.2.2.length ≤ q.1.1.2.2.2.length := Nat.min_le_right _ _
        have h2 := encList_length_ge encNat q.1.1.2.2.2
        have h3 : (encList encNat q.1.1.2.2.2).length ≤ (E q).length :=
          le_trans (right_le_encProd_length _ _ q.1.1.2.2)
            (le_trans (right_le_encProd_length _ _ q.1.1.2)
              (le_trans (right_le_encProd_length _ _ q.1.1)
                (le_trans (left_le_encProd_length _ _ q.1) (left_le_encProd_length _ _ q))))
        simp only [Polynomial.eval_X]
        omega)
    have hcoeff := PolyTM.comp₂ (PolyTM.comp hp hsgn) (PolyTM.comp hpow2 PolyTM.intOfNat) PolyTM.intMul
    -- Exponents
    let eArg := encProd (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))
      (encProd encBool encNat)
    have hwv := PolyTM.comp₂ (PolyTM.comp hp hcoeffW) hi (PolyTM.listGetD splitEncNat 0)
    have hpW := PolyTM.comp hp hW
    have hpm := PolyTM.comp hp hm
    have hpmR := PolyTM.comp hp hmR
    have hpalphaW := PolyTM.comp hp halphaW
    have harg : PolyTM E eArg (fun q => (((q.1.1.1.1.1, q.1.1.1.1.2), (q.1.1.2.1, q.1.2.2.2)),
        (true, q.1.2.2.1.getD q.2 0))) :=
      PolyTM.pair (PolyTM.pair (PolyTM.pair hpW hpm) (PolyTM.pair hpmR hpalphaW))
        (PolyTM.pair (PolyTM.const E encBool true) hwv)
    have hstep : PolyTM (encProd eArg encNat) encUnary
        (fun q => rawTermExpAt q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2) :=
      PolyTM.of_eq (fun _ => rfl)
        (PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd))
          rawTermExpAt_polyTM)
    have hexps := PolyTM.comp₂ harg (PolyTM.comp hp hvR)
      (PolyTM.listMap (f := fun a v => rawTermExpAt a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1 a.2.2 v)
        splitEncNat hstep)
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hcoeff hexps)
  have hlowMons := PolyTM.comp₂ (PolyTM.id eCtx) hcwR (PolyTM.listMap (f := mkLow) splitEncNat hmkLow)
  -- msbMon: clamp `cw - 1` to `min (cw - 1) cwRange.length`! (When `cwRange = List.range (cw - 1)`, `cw - 1 = cwRange.length`!)
  have hcwM1 := PolyTM.comp hcw PolyTM.natPred
  have hcwRlen0 := PolyTM.comp hcwR (PolyTM.listLen splitEncNat)
  have hcwM1' : PolyTM eCtx encNat (fun p => min (p.1.1.2 - 1) p.1.2.2.2.length) :=
    PolyTM.of_eq (fun p => by by_cases h : p.1.1.2 - 1 ≤ p.1.2.2.2.length <;> simp [h, Nat.min_def])
      (PolyTM.ite (PolyTM.comp₂ hcwM1 hcwRlen0 PolyTM.natBle) hcwM1 hcwRlen0)
  have hpowMsb : PolyTM eCtx encNat (fun p => 2 ^ min (p.1.1.2 - 1) p.1.2.2.2.length) :=
    pow2_polyTM hcwM1' Polynomial.X (fun p => by
      have h1 : min (p.1.1.2 - 1) p.1.2.2.2.length ≤ p.1.2.2.2.length := Nat.min_le_right _ _
      have h2 := encList_length_ge encNat p.1.2.2.2
      have h3 : (encList encNat p.1.2.2.2).length ≤ (eCtx p).length :=
        le_trans (right_le_encProd_length _ _ p.1.2.2)
          (le_trans (right_le_encProd_length _ _ p.1.2)
            (le_trans (right_le_encProd_length _ _ p.1) (left_le_encProd_length _ _ p)))
      simp only [Polynomial.eval_X]
      omega)
  have hmsbCoeff := PolyTM.comp₂ (PolyTM.comp hsgn PolyTM.intNeg) (PolyTM.comp hpowMsb PolyTM.intOfNat) PolyTM.intMul
  have hmsbExps := hexpsFor (fun _ => true) (fun p => p.2.2.1.getD (p.1.1.2 - 1) 0)
    (PolyTM.const eCtx encBool true)
    (PolyTM.of_eq (fun p => by simp [Nat.pred_eq_sub_one]) (PolyTM.comp₂ hcoeffW hcwM1 (PolyTM.listGetD splitEncNat 0)))
  have hmsbMon : PolyTM eCtx encRawMonomial
      (fun p => (-p.2.1 * ((2 ^ min (p.1.1.2 - 1) p.1.2.2.2.length : ℕ) : ℤ),
        p.1.2.2.1.map fun v => rawTermExpAt p.1.1.1.1 p.1.1.1.2 p.1.2.1 p.2.2.2 true (p.2.2.1.getD (p.1.1.2 - 1) 0) v)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hmsbCoeff hmsbExps)
  -- constMon
  have hconstExps := hexpsFor (fun _ => false) (fun _ => 0)
    (PolyTM.const eCtx encBool false) (PolyTM.const eCtx encNat 0)
  have hconstMon : PolyTM eCtx encRawMonomial
      (fun p => (-p.2.1, p.1.2.2.1.map fun v => rawTermExpAt p.1.1.1.1 p.1.1.1.2 p.1.2.1 p.2.2.2 false 0 v)) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.concat (PolyTM.comp hsgn PolyTM.intNeg) hconstExps)
  have htail := PolyTM.comp₂ hmsbMon
    (PolyTM.comp₂ hconstMon (PolyTM.listNil eCtx encRawMonomial) (PolyTM.listCons encRawMonomial))
    (PolyTM.listCons encRawMonomial)
  have hnonz := PolyTM.comp₂ hlowMons htail (PolyTM.listAppend encRawMonomial)
  have hres := PolyTM.ite (PolyTM.comp₂ hcw (PolyTM.const eCtx encNat 0) PolyTM.natBeq)
    (PolyTM.listNil eCtx encRawMonomial) hnonz
  exact PolyTM.of_eq (fun _ => rfl) hres

/-- Encode one gate constraint formula (for gate `g` at output wire `outVar`) as a bit-list. -/
def rawGateFormBits (varRange : List ℕ) (outVar : ℕ) (g : RawGate) : List Bool :=
  match g with
  | .const b =>
    rawAtomEqZeroBits [rawSmLinearR varRange 1 outVar, rawSmConstR varRange (if b then -1 else 1)]
  | .not src =>
    rawAtomEqZeroBits [rawSmLinearR varRange 1 outVar, rawSmLinearR varRange 1 src]
  | .and s₁ s₂ =>
    rawAtomEqZeroBits [rawSmMulR varRange 1 s₁ s₂, rawSmLinearR varRange 1 s₁,
      rawSmLinearR varRange 1 s₂, rawSmLinearR varRange (-2) outVar, rawSmConstR varRange (-1)]

lemma rawGateFormBits_polyTM :
    PolyTM (encProd (encProd (encList encNat) encNat) encUpRawGate) encBits
      (fun p => rawGateFormBits p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd (encList encNat) encNat) encUpRawGate
  have hvR : PolyTM E (encList encNat) (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hout : PolyTM E encNat (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hgb : PolyTM E _root_.id (fun p => encUpRawGate p.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.reindex (ea := encUpRawGate) (eb := _root_.id) (f := encUpRawGate) (fun _ => rfl))
  have hc0 : PolyTM E encBool (fun p => (encUpRawGate p.2).headD false) := PolyTM.headD_bits false hgb
  -- Case 1: `.const b` (head = false)
  have hbConst : PolyTM E encBool (fun p => (encUpRawGate p.2).tail.headD false) :=
    PolyTM.headD_bits false (PolyTM.tail_bits hgb)
  have hmConst1 := PolyTM.comp (PolyTM.pair hvR (PolyTM.pair (PolyTM.const E encInt 1) hout)) rawSmLinearR_polyTM
  have hmConst2 := PolyTM.comp (PolyTM.pair hvR
    (PolyTM.ite hbConst (PolyTM.const E encInt (-1)) (PolyTM.const E encInt 1))) rawSmConstR_polyTM
  have hConst := PolyTM.comp
    (PolyTM.comp₂ hmConst1 (PolyTM.comp₂ hmConst2 (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
      (PolyTM.listCons encRawMonomial))
    rawAtomEqZeroBits_polyTM
  -- Case 2: head = true (either `.not s` or `.and s₁ s₂`)
  let S1 := {p : (List ℕ × ℕ) × RawGate // (encUpRawGate p.2).headD false = true}
  let eS1 : S1 → List Bool := fun x => E x.1
  have hc1 : PolyTM eS1 encBool (fun x => (encUpRawGate x.1.2).tail.headD false) :=
    PolyTM.restrict hbConst
  -- Case 2a: `.not src`
  have hNot : PolyTM (fun y : {x : S1 // (encUpRawGate x.1.2).tail.headD false = false} => eS1 y.1)
      encBits (fun y => rawGateFormBits y.1.1.1.1 y.1.1.1.2 y.1.1.2) := by
    let S2 := {x : S1 // (encUpRawGate x.1.2).tail.headD false = false}
    let eS2 : S2 → List Bool := fun y => eS1 y.1
    have hvR2 : PolyTM eS2 (encList encNat) (fun y => y.1.1.1.1) := PolyTM.restrict (PolyTM.restrict hvR)
    have hout2 : PolyTM eS2 encNat (fun y => y.1.1.1.2) := PolyTM.restrict (PolyTM.restrict hout)
    have hsrc : PolyTM eS2 encNat (fun y => match y.1.1.2 with | .not s => s | _ => 0) := by
      have ht0 : PolyTM eS2 _root_.id (fun y => encUpRawGate y.1.1.2) :=
        PolyTM.restrict (PolyTM.restrict hgb)
      have ht2 : PolyTM eS2 _root_.id (fun y => (encUpRawGate y.1.1.2).tail.tail) :=
        PolyTM.tail_bits (PolyTM.tail_bits ht0)
      obtain ⟨m⟩ := ht2
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨⟨vr, o⟩, g⟩, h1⟩, h2⟩
      cases g with
      | const _ => simp [encUpRawGate] at h1
      | and _ _ => simp [encUpRawGate] at h2
      | not s => simpa [encUpRawGate] using m.outputsFun ⟨⟨((vr, o), .not s), h1⟩, h2⟩
    have hm1 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt 1) hout2)) rawSmLinearR_polyTM
    have hm2 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt 1) hsrc)) rawSmLinearR_polyTM
    have hres := PolyTM.comp
      (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eS2 encRawMonomial) (PolyTM.listCons encRawMonomial))
        (PolyTM.listCons encRawMonomial))
      rawAtomEqZeroBits_polyTM
    refine PolyTM.of_eq (fun y => ?_) hres
    rcases y with ⟨⟨⟨⟨vr, o⟩, g⟩, h1⟩, h2⟩
    cases g with
    | const _ => simp [encUpRawGate] at h1
    | and _ _ => simp [encUpRawGate] at h2
    | not s => rfl
  -- Case 2b: `.and s₁ s₂`
  have hAnd : PolyTM (fun y : {x : S1 // (encUpRawGate x.1.2).tail.headD false = true} => eS1 y.1)
      encBits (fun y => rawGateFormBits y.1.1.1.1 y.1.1.1.2 y.1.1.2) := by
    let S2 := {x : S1 // (encUpRawGate x.1.2).tail.headD false = true}
    let eS2 : S2 → List Bool := fun y => eS1 y.1
    have hvR2 : PolyTM eS2 (encList encNat) (fun y => y.1.1.1.1) := PolyTM.restrict (PolyTM.restrict hvR)
    have hout2 : PolyTM eS2 encNat (fun y => y.1.1.1.2) := PolyTM.restrict (PolyTM.restrict hout)
    have hs12 : PolyTM eS2 (fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2)
        (fun y => match y.1.1.2 with | .and s₁ s₂ => (s₁, s₂) | _ => (0, 0)) := by
      have ht0 : PolyTM eS2 _root_.id (fun y => encUpRawGate y.1.1.2) :=
        PolyTM.restrict (PolyTM.restrict hgb)
      have ht2 : PolyTM eS2 _root_.id (fun y => (encUpRawGate y.1.1.2).tail.tail) :=
        PolyTM.tail_bits (PolyTM.tail_bits ht0)
      obtain ⟨m⟩ := ht2
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨⟨vr, o⟩, g⟩, h1⟩, h2⟩
      cases g with
      | const _ => simp [encUpRawGate] at h1
      | not _ => simp [encUpRawGate] at h2
      | and s₁ s₂ => simpa [encUpRawGate] using m.outputsFun ⟨⟨((vr, o), .and s₁ s₂), h1⟩, h2⟩
    have hs1 := PolyTM.comp hs12 splitEncNat.fst_concat
    have hs2 := PolyTM.comp hs12 splitEncNat.snd_concat
    have hm1 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt 1) (PolyTM.pair hs1 hs2))) rawSmMulR_polyTM
    have hm2 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt 1) hs1)) rawSmLinearR_polyTM
    have hm3 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt 1) hs2)) rawSmLinearR_polyTM
    have hm4 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.pair (PolyTM.const eS2 encInt (-2)) hout2)) rawSmLinearR_polyTM
    have hm5 := PolyTM.comp (PolyTM.pair hvR2 (PolyTM.const eS2 encInt (-1))) rawSmConstR_polyTM
    have hlist := PolyTM.comp₂ hm1
      (PolyTM.comp₂ hm2
        (PolyTM.comp₂ hm3
          (PolyTM.comp₂ hm4
            (PolyTM.comp₂ hm5 (PolyTM.listNil eS2 encRawMonomial) (PolyTM.listCons encRawMonomial))
            (PolyTM.listCons encRawMonomial))
          (PolyTM.listCons encRawMonomial))
        (PolyTM.listCons encRawMonomial))
      (PolyTM.listCons encRawMonomial)
    refine PolyTM.of_eq (fun y => ?_) (PolyTM.comp hlist rawAtomEqZeroBits_polyTM)
    rcases y with ⟨⟨⟨⟨vr, o⟩, g⟩, h1⟩, h2⟩
    cases g with
    | const _ => simp [encUpRawGate] at h1
    | not _ => simp [encUpRawGate] at h2
    | and s₁ s₂ => rfl
  have hNonConst := PolyTM.ite_subtype (f := fun x : S1 => rawGateFormBits x.1.1.1 x.1.1.2 x.1.2)
    (g := fun x : S1 => rawGateFormBits x.1.1.1 x.1.1.2 x.1.2) hc1 hAnd hNot
  have hNonConst' : PolyTM eS1 encBits (fun x : S1 => rawGateFormBits x.1.1.1 x.1.1.2 x.1.2) :=
    PolyTM.of_eq (fun x => by cases (encUpRawGate x.1.2).tail.headD false <;> rfl) hNonConst
  have hConstSub : PolyTM (fun x : {p : (List ℕ × ℕ) × RawGate // (encUpRawGate p.2).headD false = false} => E x.1)
      encBits (fun x => rawGateFormBits x.1.1.1 x.1.1.2 x.1.2) := by
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.restrict hConst)
    rcases x with ⟨⟨⟨vr, o⟩, g⟩, hg⟩
    cases g with
    | const b => simp [rawGateFormBits, encUpRawGate]
    | not _ => simp [encUpRawGate] at hg
    | and _ _ => simp [encUpRawGate] at hg
  exact PolyTM.of_eq (fun p => by cases (encUpRawGate p.2).headD false <;> rfl)
    (PolyTM.ite_subtype (f := fun p => rawGateFormBits p.1.1 p.1.2 p.2)
      (g := fun p => rawGateFormBits p.1.1 p.1.2 p.2) hc0 hNonConst' hConstSub)

/-- Full raw `rowSystemToPLLETR` using `rawEncodeRowTermPolyR` and `rawGateFormBits`. -/
def rawRowSystemToPLLETRBitsR (r : RawRowSys) : List Bool :=
  let m := r.1
  let vecs := r.2.1
  let numInputs := r.2.2.1
  let numGates := r.2.2.2.1
  let gates := r.2.2.2.2.1
  let accWire := r.2.2.2.2.2.1
  let coeffWidth := r.2.2.2.2.2.2.1
  let rowTerms := r.2.2.2.2.2.2.2.2.1
  let strictRow := r.2.2.2.2.2.2.2.2.2
  let W := numInputs + numGates
  let numVars := W + W * m
  let mRange := List.range m
  let wRange := List.range W
  let gRange := List.range numGates
  let varRange := List.range numVars
  let cwRange := List.range (coeffWidth - 1)
  let pairs : List IntVec2 := ⟨1, 0, Or.inl one_ne_zero⟩ :: vecs
  let wireSignFs : List (List Bool) :=
    wRange.map fun w =>
      rawAtomEqZeroBits [rawSmSqR varRange 1 w, rawSmConstR varRange (-1)]
  let gateFs : List (List Bool) :=
    gRange.map fun k =>
      rawGateFormBits varRange (numInputs + k) (gates.getD k (.const false))
  let accF : List Bool :=
    rawAtomEqZeroBits [rawSmLinearR varRange 1 accWire, rawSmConstR varRange (-1)]
  let selFs : List (List Bool) :=
    wRange.flatMap fun w =>
      mRange.flatMap fun e =>
        let d : ℤ := (vecs.getD e ⟨1, 0, Or.inl one_ne_zero⟩).normSq
        let yV := W + w * m + e
        [ rawAtomGeZeroBits [rawSmLinearR varRange 1 yV],
          rawAtomEqZeroBits [rawSmSqR varRange 2 yV, rawSmLinearR varRange (-(d - 1)) w,
            rawSmConstR varRange (-(d + 1))] ]
  let weakRowFs : List (List Bool) :=
    rowTerms.map fun terms =>
      rawAtomGeZeroBits (terms.flatMap (rawEncodeRowTermPolyR W m coeffWidth mRange varRange cwRange 1))
  let strictRowFs : List (List Bool) :=
    match strictRow with
    | none => []
    | some ts =>
      [rawNotGeZeroBits (ts.flatMap (rawEncodeRowTermPolyR W m coeffWidth mRange varRange cwRange (-1)))]
  encNat (1 + m) ++ encList encIntVec2 pairs ++ encNat numVars ++
    rawBigAndBits (wireSignFs ++ gateFs ++ [accF] ++ selFs ++ weakRowFs ++ strictRowFs)

lemma rawRowSystemToPLLETRBitsR_polyTM (P : Polynomial ℕ) :
    PolyTM (fun x : BoundedRawRowSys P => encRawRowSys x.1) _root_.id
      (fun x => rawRowSystemToPLLETRBitsR x.1) := by
  let eB : BoundedRawRowSys P → List Bool := fun x => encRawRowSys x.1
  have hm : PolyTM eB encNat (fun x => x.1.1) := PolyTM.restrict rrs_m_polyTM
  have hvecs : PolyTM eB (encList encIntVec2) (fun x => x.1.2.1) := PolyTM.restrict rrs_vecs_polyTM
  have hni : PolyTM eB encNat (fun x => x.1.2.2.1) := PolyTM.restrict rrs_numInputs_polyTM
  have hng : PolyTM eB encNat (fun x => x.1.2.2.2.1) := PolyTM.restrict rrs_numGates_polyTM
  have hgates : PolyTM eB (encList encUpRawGate) (fun x => x.1.2.2.2.2.1) := PolyTM.restrict rrs_gates_polyTM
  have haccW : PolyTM eB encNat (fun x => x.1.2.2.2.2.2.1) := PolyTM.restrict rrs_accWire_polyTM
  have hcw : PolyTM eB encNat (fun x => x.1.2.2.2.2.2.2.1) := PolyTM.restrict rrs_coeffWidth_polyTM
  have hrowTerms : PolyTM eB (encList (encList encRawRowTerm)) (fun x => x.1.2.2.2.2.2.2.2.2.1) :=
    PolyTM.restrict rrs_rowTerms_polyTM
  have hstrictRow : PolyTM eB (encOption (encList encRawRowTerm)) (fun x => x.1.2.2.2.2.2.2.2.2.2) :=
    PolyTM.restrict rrs_strictRow_polyTM
  have hW : PolyTM eB encNat (fun x => x.1.2.2.1 + x.1.2.2.2.1) := PolyTM.comp₂ hni hng PolyTM.natAdd
  have hnumVars : PolyTM eB encNat (fun x => (x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1) :=
    PolyTM.comp₂ hW (PolyTM.comp₂ hW hm PolyTM.natMul) PolyTM.natAdd
  -- Ranges
  have hmR : PolyTM eB (encList encNat) (fun x => List.range x.1.1) :=
    PolyTM.listRange hm Polynomial.X (fun x => by simpa [eB] using x.2.2.2.1)
  have hwR : PolyTM eB (encList encNat) (fun x => List.range (x.1.2.2.1 + x.1.2.2.2.1)) :=
    PolyTM.listRange hW (P + Polynomial.X) (fun x => rawRowSys_sub_W x)
  have hgR : PolyTM eB (encList encNat) (fun x => List.range x.1.2.2.2.1) :=
    PolyTM.listRange hng Polynomial.X (fun x => by simpa [eB] using x.2.2.2.2)
  have hvarR : PolyTM eB (encList encNat)
      (fun x => List.range ((x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1)) :=
    PolyTM.listRange hnumVars ((P + Polynomial.X) * (Polynomial.X + Polynomial.C 1))
      (fun x => rawRowSys_sub_numVars x)
  have hcwR : PolyTM eB (encList encNat) (fun x => List.range (x.1.2.2.2.2.2.2.1 - 1)) :=
    PolyTM.listRange (PolyTM.of_eq (fun x => by simp [Nat.pred_eq_sub_one]) (PolyTM.comp hcw PolyTM.natPred))
      Polynomial.X (fun x => by simp only [Polynomial.eval_X]; have := x.2.2.1; dsimp only [eB]; omega)
  -- 1. wireSignFs
  have hwireStep : PolyTM (encProd (encList encNat) encNat) encBits
      (fun p => rawAtomEqZeroBits [rawSmSqR p.1 1 p.2, rawSmConstR p.1 (-1)]) := by
    let EW := encProd (encList encNat) encNat
    have hm1 := PolyTM.comp (PolyTM.pair (PolyTM.fst (eb := encList encNat) (ec := encNat))
      (PolyTM.pair (PolyTM.const EW encInt 1) (PolyTM.snd (eb := encList encNat) (ec := encNat)))) rawSmSqR_polyTM
    have hm2 := PolyTM.comp (PolyTM.pair (PolyTM.fst (eb := encList encNat) (ec := encNat))
      (PolyTM.const EW encInt (-1))) rawSmConstR_polyTM
    have hlst := PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil EW encRawMonomial)
      (PolyTM.listCons encRawMonomial)) (PolyTM.listCons encRawMonomial)
    have hcomp := PolyTM.comp hlst rawAtomEqZeroBits_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hcomp
  have hwireSignFs := PolyTM.comp₂ hvarR hwR
    (PolyTM.listMap (f := fun vr w => rawAtomEqZeroBits [rawSmSqR vr 1 w, rawSmConstR vr (-1)]) splitEncNat hwireStep)
  -- 2. gateFs
  have hgateStep : PolyTM (encProd (encProd (encList encNat) (encProd encNat (encList encUpRawGate))) encNat) encBits
      (fun p => rawGateFormBits p.1.1 (p.1.2.1 + p.2) (p.1.2.2.getD p.2 (.const false))) := by
    let E := encProd (encProd (encList encNat) (encProd encNat (encList encUpRawGate))) encNat
    have pvr : PolyTM E (encList encNat) (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
    have pni : PolyTM E encNat (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have pgs : PolyTM E (encList encUpRawGate) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have pk : PolyTM E encNat Prod.snd := PolyTM.snd
    have hg := PolyTM.comp₂ pgs pk (PolyTM.listGetD splitEncUpRawGate (.const false))
    exact PolyTM.comp (PolyTM.pair (PolyTM.pair pvr (PolyTM.comp₂ pni pk PolyTM.natAdd)) hg) rawGateFormBits_polyTM
  have hgateFs := PolyTM.comp₂ (PolyTM.pair hvarR (PolyTM.pair hni hgates)) hgR
    (PolyTM.listMap (f := fun ctx k => rawGateFormBits ctx.1 (ctx.2.1 + k) (ctx.2.2.getD k (.const false)))
      splitEncNat hgateStep)
  -- 3. accF
  have haccF : PolyTM eB (encList encBits) (fun x =>
      let vr := List.range ((x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1)
      [rawAtomEqZeroBits [rawSmLinearR vr 1 x.1.2.2.2.2.2.1, rawSmConstR vr (-1)]]) := by
    have hm1 := PolyTM.comp (PolyTM.pair hvarR (PolyTM.pair (PolyTM.const eB encInt 1) haccW)) rawSmLinearR_polyTM
    have hm2 := PolyTM.comp (PolyTM.pair hvarR (PolyTM.const eB encInt (-1))) rawSmConstR_polyTM
    have hf := PolyTM.comp (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eB encRawMonomial)
      (PolyTM.listCons encRawMonomial)) (PolyTM.listCons encRawMonomial)) rawAtomEqZeroBits_polyTM
    exact PolyTM.comp₂ hf (PolyTM.listNil eB encBits) (PolyTM.listCons encBits)
  -- 4. selFs
  let SelCtx := ((ℕ × ℕ) × (List IntVec2 × (List ℕ × List ℕ))) -- ((W, m), (vecs, (mRange, varRange)))
  let eSelCtx : SelCtx → List Bool :=
    encProd (encProd encNat encNat) (encProd (encList encIntVec2) (encProd (encList encNat) (encList encNat)))
  let selInnerStep : (SelCtx × ℕ) → ℕ → List (List Bool) := fun ctx e =>
    let W := ctx.1.1.1
    let m := ctx.1.1.2
    let vecs := ctx.1.2.1
    let vr := ctx.1.2.2.2
    let w := ctx.2
    let d : ℤ := (vecs.getD e ⟨1, 0, Or.inl one_ne_zero⟩).normSq
    let yV := W + w * m + e
    [ rawAtomGeZeroBits [rawSmLinearR vr 1 yV],
      rawAtomEqZeroBits [rawSmSqR vr 2 yV, rawSmLinearR vr (-(d - 1)) w, rawSmConstR vr (-(d + 1))] ]
  have hselInner : PolyTM (encProd (encProd eSelCtx encNat) encNat) (encList encBits)
      (fun q => selInnerStep q.1 q.2) := by
    let E := encProd (encProd eSelCtx encNat) encNat
    have pW : PolyTM E encNat (fun q => q.1.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
    have pm : PolyTM E encNat (fun q => q.1.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
    have pvecs : PolyTM E (encList encIntVec2) (fun q => q.1.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))
    have pvr : PolyTM E (encList encNat) (fun q => q.1.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
    have pw : PolyTM E encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have pe : PolyTM E encNat Prod.snd := PolyTM.snd
    have hd := PolyTM.comp (PolyTM.comp₂ pvecs pe (PolyTM.listGetD splitEncIntVec2 ⟨1, 0, Or.inl one_ne_zero⟩))
      intVec2NormSq_polyTM
    have hyV := PolyTM.comp₂ (PolyTM.comp₂ pW (PolyTM.comp₂ pw pm PolyTM.natMul) PolyTM.natAdd) pe PolyTM.natAdd
    have hf1 := PolyTM.comp
      (PolyTM.comp₂ (PolyTM.comp (PolyTM.pair pvr (PolyTM.pair (PolyTM.const E encInt 1) hyV)) rawSmLinearR_polyTM)
        (PolyTM.listNil E encRawMonomial) (PolyTM.listCons encRawMonomial))
      rawAtomGeZeroBits_polyTM
    have hc1 := PolyTM.comp (PolyTM.comp₂ hd (PolyTM.const E encInt 1) PolyTM.intSub) PolyTM.intNeg
    have hc2 := PolyTM.comp (PolyTM.comp₂ hd (PolyTM.const E encInt 1) PolyTM.intAdd) PolyTM.intNeg
    have hm1 := PolyTM.comp (PolyTM.pair pvr (PolyTM.pair (PolyTM.const E encInt 2) hyV)) rawSmSqR_polyTM
    have hm2 := PolyTM.comp (PolyTM.pair pvr (PolyTM.pair hc1 pw)) rawSmLinearR_polyTM
    have hm3 := PolyTM.comp (PolyTM.pair pvr hc2) rawSmConstR_polyTM
    have hf2 := PolyTM.comp
      (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.comp₂ hm3 (PolyTM.listNil E encRawMonomial)
        (PolyTM.listCons encRawMonomial)) (PolyTM.listCons encRawMonomial)) (PolyTM.listCons encRawMonomial))
      rawAtomEqZeroBits_polyTM
    exact PolyTM.comp₂ hf1 (PolyTM.comp₂ hf2 (PolyTM.listNil E encBits) (PolyTM.listCons encBits)) (PolyTM.listCons encBits)
  have hselOuter : PolyTM (encProd eSelCtx encNat) (encList encBits)
      (fun p => p.1.2.2.1.flatMap (selInnerStep p)) :=
    PolyTM.comp₂ (PolyTM.id _) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
      (PolyTM.listFlatMap (f := selInnerStep) splitEncNat hselInner)
  have hselCtx : PolyTM eB eSelCtx
      (fun x => ((x.1.2.2.1 + x.1.2.2.2.1, x.1.1),
        (x.1.2.1, (List.range x.1.1, List.range ((x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1))))) :=
    PolyTM.pair (PolyTM.pair hW hm) (PolyTM.pair hvecs (PolyTM.pair hmR hvarR))
  have hselFs := PolyTM.comp₂ hselCtx hwR
    (PolyTM.listFlatMap (f := fun ctx w => ctx.2.2.1.flatMap (selInnerStep (ctx, w))) splitEncNat hselOuter)
  -- 5 & 6. weakRowFs and strictRowFs
  let RowCtx := ((ℕ × ℕ) × ℕ) × (List ℕ × (List ℕ × List ℕ))
  let eRowCtx : RowCtx → List Bool :=
    encProd (encProd (encProd encNat encNat) encNat)
      (encProd (encList encNat) (encProd (encList encNat) (encList encNat)))
  have hrowCtx : PolyTM eB eRowCtx (fun x =>
      (((x.1.2.2.1 + x.1.2.2.2.1, x.1.1), x.1.2.2.2.2.2.2.1),
       (List.range x.1.1,
        (List.range ((x.1.2.2.1 + x.1.2.2.2.1) + (x.1.2.2.1 + x.1.2.2.2.1) * x.1.1),
         List.range (x.1.2.2.2.2.2.2.1 - 1))))) :=
    PolyTM.pair (PolyTM.pair (PolyTM.pair hW hm) hcw) (PolyTM.pair hmR (PolyTM.pair hvarR hcwR))
  have htermPoly : ∀ (sgn : ℤ), PolyTM (encProd eRowCtx encRawRowTerm) (encList encRawMonomial)
      (fun q => rawEncodeRowTermPolyR q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 sgn q.2) := by
    intro sgn
    exact PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.const _ encInt sgn) PolyTM.snd))
      rawEncodeRowTermPolyR_polyTM
  have hweakOne : PolyTM (encProd eRowCtx (encList encRawRowTerm)) encBits
      (fun q => rawAtomGeZeroBits (q.2.flatMap
        (rawEncodeRowTermPolyR q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 1))) := by
    have hflat := PolyTM.listFlatMap
      (f := fun (ctx : RowCtx) t => rawEncodeRowTermPolyR ctx.1.1.1 ctx.1.1.2 ctx.1.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2 1 t)
      splitEncRawRowTerm (htermPoly 1)
    have hcomp := PolyTM.comp hflat rawAtomGeZeroBits_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hcomp
  have hweakRowFs := PolyTM.comp₂ hrowCtx hrowTerms
    (PolyTM.listMap (f := fun (ctx : RowCtx) ts => rawAtomGeZeroBits (ts.flatMap
      (rawEncodeRowTermPolyR ctx.1.1.1 ctx.1.1.2 ctx.1.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2 1)))
      (splitEncList splitEncRawRowTerm) hweakOne)
  have hstrictSome : PolyTM (encProd eRowCtx (encList encRawRowTerm)) (encList encBits)
      (fun q => [rawNotGeZeroBits (q.2.flatMap
        (rawEncodeRowTermPolyR q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (-1)))]) := by
    have hflat := PolyTM.listFlatMap
      (f := fun (ctx : RowCtx) t => rawEncodeRowTermPolyR ctx.1.1.1 ctx.1.1.2 ctx.1.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2 (-1) t)
      splitEncRawRowTerm (htermPoly (-1))
    have h1 := PolyTM.comp hflat rawNotGeZeroBits_polyTM
    exact PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp₂ h1 (PolyTM.listNil _ encBits) (PolyTM.listCons encBits))
  have hstrictRowFs := PolyTM.comp₂ hrowCtx hstrictRow
    (PolyTM.optionElim (PolyTM.listNil eRowCtx encBits) hstrictSome)
  -- Concatenate all formula lists & apply rawBigAndBits
  have hallFs :=
    PolyTM.comp₂
      (PolyTM.comp₂
        (PolyTM.comp₂
          (PolyTM.comp₂
            (PolyTM.comp₂ hwireSignFs hgateFs (PolyTM.listAppend encBits))
            haccF (PolyTM.listAppend encBits))
          hselFs (PolyTM.listAppend encBits))
        hweakRowFs (PolyTM.listAppend encBits))
      hstrictRowFs (PolyTM.listAppend encBits)
  have hformBits := PolyTM.comp hallFs rawBigAndBits_polyTM
  -- Assemble final output bits
  have hm1Bits := PolyTM.comp (PolyTM.comp₂ (PolyTM.const eB encNat 1) hm PolyTM.natAdd)
    (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
  have hpairsBits := PolyTM.comp
    (PolyTM.comp₂ (PolyTM.const eB encIntVec2 ⟨1, 0, Or.inl one_ne_zero⟩) hvecs (PolyTM.listCons encIntVec2))
    (PolyTM.reindex (ea := encList encIntVec2) (eb := _root_.id) (f := encList encIntVec2) (fun _ => rfl))
  have hnvBits := PolyTM.comp hnumVars
    (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
  have hfull := PolyTM.append_bits (PolyTM.append_bits (PolyTM.append_bits hm1Bits hpairsBits) hnvBits) hformBits
  refine PolyTM.of_eq (fun x => ?_) hfull
  unfold rawRowSystemToPLLETRBitsR
  dsimp only [Function.comp_apply, id_eq, selInnerStep]
  cases x.1.2.2.2.2.2.2.2.2.2 <;> simp

/-! ## Section 5: Exact Equivalence to `rowSystemToPLLETR` -/

private def gateToRaw {numInputs k : ℕ} : Gate numInputs k → RawGate
  | .const b => .const b
  | .not s => .not s.1
  | .and s₁ s₂ => .and s₁.1 s₂.1

private lemma encGate_eq_raw {numInputs k : ℕ} (g : Gate numInputs k) :
    encGate g = encUpRawGate (gateToRaw g) := by
  cases g <;> rfl

private def rowTermToRaw {numWires m W : ℕ} (t : RowTermSpec numWires m W) : RowSysRawTerm :=
  ((List.finRange W).map fun i => (t.coeffWires i).1,
   (List.finRange m).map fun e => (t.alphaWires e).1)

private lemma encRowTermSpec_eq_raw {numWires m W : ℕ} (t : RowTermSpec numWires m W) :
    encRowTermSpec t = encRawRowTerm (rowTermToRaw t) := by
  unfold encRowTermSpec encRawRowTerm rowTermToRaw
  rw [encList_ofFn_eq, encList_ofFn_eq]
  congr 1
  · rw [encList_map_eq (fun i : Fin numWires => encNat i.1) encNat Fin.val (fun _ => rfl), List.map_map]; rfl
  · rw [encList_map_eq (fun i : Fin numWires => encNat i.1) encNat Fin.val (fun _ => rfl), List.map_map]; rfl

private def rowSysToRaw (S : LengthProductRowSystem) : RawRowSys :=
  (S.m,
   ((List.finRange S.m).map S.vecs,
    (S.circuit.numInputs,
     (S.circuit.numGates,
      ((List.finRange S.circuit.numGates).map fun k => gateToRaw (S.circuit.gates k),
       (S.accWire.1,
        (S.coeffWidth,
         (S.k,
          ((List.finRange S.k).map fun j => (S.rowTerms j).map rowTermToRaw,
           S.strictRow.map (List.map rowTermToRaw))))))))))

private lemma encodeLengthProductRowSystem_eq_raw (S : LengthProductRowSystem) :
    encodeLengthProductRowSystem S = encRawRowSys (rowSysToRaw S) := by
  unfold encodeLengthProductRowSystem encRawRowSys rowSysToRaw encBoolCircuit
  rw [encList_ofFn_eq, encList_ofFn_eq]
  simp only [List.append_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · rw [encList_map_eq (fun k : Fin S.circuit.numGates => encGate (S.circuit.gates k)) encUpRawGate
      (fun k => gateToRaw (S.circuit.gates k)) (fun k => encGate_eq_raw (S.circuit.gates k))]
  · congr 1; congr 1; congr 1; congr 1
    · rw [encList_map_eq (encList encRowTermSpec) (encList encRawRowTerm) (List.map rowTermToRaw)
        (fun l => encList_map_eq encRowTermSpec encRawRowTerm rowTermToRaw encRowTermSpec_eq_raw l),
        List.map_map]; rfl
    · cases h : S.strictRow with
      | none => rfl
      | some ts =>
        simp only [Option.map_some, encOption]
        congr 1
        exact encList_map_eq encRowTermSpec encRawRowTerm rowTermToRaw encRowTermSpec_eq_raw ts

private lemma rowSysToRaw_bounds (P : Polynomial ℕ) (S : LengthProductRowSystem)
    (hni : S.circuit.numInputs ≤ P.eval (encodeLengthProductRowSystem S).length) :
    let r := rowSysToRaw S
    r.2.2.1 ≤ P.eval (encRawRowSys r).length ∧
    r.2.2.2.2.2.2.1 ≤ (encRawRowSys r).length ∧
    r.1 ≤ (encRawRowSys r).length ∧
    r.2.2.2.1 ≤ (encRawRowSys r).length := by
  dsimp only
  rw [← encodeLengthProductRowSystem_eq_raw]
  refine ⟨hni, ?_, ?_, ?_⟩
  · -- coeffWidth ≤ |enc| via S.hk and S.rowNonempty
    have hj0 : (0 : ℕ) < S.k := S.hk
    have hne := S.rowNonempty ⟨0, hj0⟩
    cases hts : S.rowTerms ⟨0, hj0⟩ with
    | nil => simp [hts] at hne
    | cons t rest =>
      have ht_mem : t ∈ S.rowTerms ⟨0, hj0⟩ := by simp [hts]
      have h1 : S.coeffWidth + 1 ≤ (encRowTermSpec t).length := by
        unfold encRowTermSpec
        rw [List.length_append, encList_ofFn_eq]
        have := encList_length_ge (fun i : Fin (S.circuit.numInputs + S.circuit.numGates) => encNat i.1)
          ((List.finRange S.coeffWidth).map t.coeffWires)
        simp only [List.length_map, List.length_finRange] at this
        omega
      have h2 : (encRowTermSpec t).length ≤ (encList encRowTermSpec (S.rowTerms ⟨0, hj0⟩)).length :=
        encA_le_encList encRowTermSpec ht_mem
      have h3 : (encList encRowTermSpec (S.rowTerms ⟨0, hj0⟩)).length ≤
          (encFinFun (encList encRowTermSpec) S.rowTerms).length := by
        rw [encList_ofFn_eq]
        exact encA_le_encList (encList encRowTermSpec)
          (List.mem_map.mpr ⟨⟨0, hj0⟩, List.mem_finRange _, rfl⟩)
      unfold encodeLengthProductRowSystem rowSysToRaw
      simp only [List.length_append]
      omega
  · -- m ≤ |enc|
    have h1 : S.m + 1 ≤ (encFinFun encIntVec2 S.vecs).length := by
      rw [encList_ofFn_eq]
      have := encList_length_ge encIntVec2 ((List.finRange S.m).map S.vecs)
      simp only [List.length_map, List.length_finRange] at this
      omega
    unfold encodeLengthProductRowSystem rowSysToRaw
    simp only [List.length_append]
    omega
  · -- numGates ≤ |enc|
    have h1 : S.circuit.numGates + 1 ≤ (encBoolCircuit S.circuit).length := by
      unfold encBoolCircuit
      rw [List.length_append, List.length_append]
      have := encList_length_ge (fun k : Fin S.circuit.numGates => encGate (S.circuit.gates k))
        (List.finRange S.circuit.numGates)
      simp only [List.length_finRange] at this
      omega
    unfold encodeLengthProductRowSystem rowSysToRaw
    simp only [List.length_append]
    omega

private lemma encSparseMonomial_eq_raw {n : ℕ} (mon : SparseMonomial n) :
    encSparseMonomial mon = encRawMonomial (mon.coeff, (List.finRange n).map mon.exps) := by
  unfold encSparseMonomial encRawMonomial
  rw [encList_ofFn_eq]

private lemma encRawSmConst {n : ℕ} (c : ℤ) :
    encSparseMonomial (smConst (n := n) c) = encRawMonomial (rawSmConstR (List.range n) c) := by
  rw [encSparseMonomial_eq_raw, ← finRange_map_val]
  simp [smConst, rawSmConstR]

private lemma encRawSmLinear {n : ℕ} (c : ℤ) (v : Fin n) :
    encSparseMonomial (smLinear c v) = encRawMonomial (rawSmLinearR (List.range n) c v.1) := by
  rw [encSparseMonomial_eq_raw, ← finRange_map_val]
  unfold smLinear rawSmLinearR
  congr 1; congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : i.1 = v.1 <;> simp [h]

private lemma encRawSmSq {n : ℕ} (c : ℤ) (v : Fin n) :
    encSparseMonomial (smSq c v) = encRawMonomial (rawSmSqR (List.range n) c v.1) := by
  rw [encSparseMonomial_eq_raw, ← finRange_map_val]
  unfold smSq rawSmSqR
  congr 1; congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h : i.1 = v.1 <;> simp [h]

private lemma encRawSmMul {n : ℕ} (c : ℤ) (u v : Fin n) :
    encSparseMonomial (smMul c u v) = encRawMonomial (rawSmMulR (List.range n) c u.1 v.1) := by
  rw [encSparseMonomial_eq_raw, ← finRange_map_val]
  unfold smMul rawSmMulR
  congr 1; congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Fin.ext_iff]
  by_cases h1 : i.1 = u.1 <;> by_cases h2 : i.1 = v.1 <;> simp [h1, h2]

private lemma foldl_add_if_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private lemma encRowTermPoly_eq_raw (S : LengthProductRowSystem) (sgn : ℤ)
    (term : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) :
    encSparsePoly (encodeRowTermPoly S sgn term) =
      encList encRawMonomial
        (rawEncodeRowTermPolyR (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth
          (List.range S.m) (List.range (rowSysNumVars S)) (List.range (S.coeffWidth - 1))
          sgn (rowTermToRaw term)) := by
  let W := S.circuit.numInputs + S.circuit.numGates
  have hbase : ∀ (v : Fin (rowSysNumVars S)) (addW : Bool) (wVar : Fin (rowSysNumVars S)),
      rawTermExpAt W S.m (List.range S.m) (rowTermToRaw term).2 addW wVar.1 v.1 =
      (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
        (if addW then (if v = wVar then 1 else 0) else 0) := by
    intro v addW wVar
    unfold rawTermExpAt
    congr 1
    · rw [← finRange_map_val, List.foldl_map]
      have hcongr : ∀ (l : List (Fin S.m)) (acc : ℕ),
          l.foldl (fun a (e : Fin S.m) =>
            if v.1 == W + (rowTermToRaw term).2.getD e.1 0 * S.m + e.1 then a + 1 else a) acc =
          l.foldl (fun a (e : Fin S.m) =>
            a + (if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0)) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons e t ih =>
          intro acc
          simp only [List.foldl_cons]
          have hget : (rowTermToRaw term).2.getD e.1 0 = (term.alphaWires e).1 := by
            unfold rowTermToRaw
            rw [List.getD_eq_getElem _ _ (by simp [e.2])]
            simp
          rw [hget]
          have heq : (v.1 == W + (term.alphaWires e).1 * S.m + e.1) =
              decide (v = rowSysSelVar S (term.alphaWires e) e) := by
            unfold rowSysSelVar
            simp only [Fin.ext_iff]
            by_cases h : v.1 = W + (term.alphaWires e).1 * S.m + e.1 <;> simp [h, W]
          rw [heq]
          by_cases h : v = rowSysSelVar S (term.alphaWires e) e
          · rw [if_pos (decide_eq_true h), if_pos h]; exact ih (acc + 1)
          · rw [if_neg (by simp [h]), if_neg h, add_zero]; exact ih acc
      rw [hcongr, foldl_add_if_eq_sum, zero_add, ← Fin.sum_univ_def]
    · cases addW
      · simp
      · simp only [Bool.true_and, ↓reduceIte, Fin.ext_iff]
        by_cases h : v.1 = wVar.1 <;> simp [h]
  unfold encSparsePoly encodeRowTermPoly rawEncodeRowTermPolyR
  by_cases hW : S.coeffWidth = 0
  · simp [hW, encList]
  · simp only [hW, ↓reduceDIte, beq_iff_eq, ↓reduceIte]
    have hlow : encList encSparseMonomial
        ((List.finRange (S.coeffWidth - 1)).map fun i =>
          { coeff := sgn * (2 : ℤ) ^ i.1
            exps := fun v => (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
              if v = rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩) then 1 else 0 }) =
        encList encRawMonomial
        ((List.range (S.coeffWidth - 1)).map fun i =>
          (sgn * ((2 ^ min i (List.range (S.coeffWidth - 1)).length : ℕ) : ℤ),
            (List.range (rowSysNumVars S)).map fun v =>
              rawTermExpAt W S.m (List.range S.m) (rowTermToRaw term).2 true ((rowTermToRaw term).1.getD i 0) v)) := by
      rw [← finRange_map_val (S.coeffWidth - 1), List.map_map]
      refine encList_map_congr encSparseMonomial encRawMonomial _ _ (fun i => ?_) (List.finRange (S.coeffWidth - 1))
      rw [encSparseMonomial_eq_raw]
      congr 1
      simp only [Function.comp_apply, List.length_map, List.length_finRange, Nat.min_eq_left (le_of_lt i.2),
        Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [← finRange_map_val (rowSysNumVars S), List.map_map]
      apply List.map_congr_left
      intro v _
      simp only [Function.comp_apply]
      have hget : (rowTermToRaw term).1.getD i.1 0 = (term.coeffWires ⟨i.1, by omega⟩).1 := by
        unfold rowTermToRaw
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      rw [hget]
      simpa [rowSysWireVar] using (hbase v true (rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩))).symm
    have hmsb : encSparseMonomial
        ({ coeff := -sgn * (2 : ℤ) ^ (S.coeffWidth - 1)
           exps := fun v => (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
             if v = rowSysWireVar S (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩) then 1 else 0 } : SparseMonomial (rowSysNumVars S)) =
        encRawMonomial
        (-sgn * ((2 ^ min (S.coeffWidth - 1) (List.range (S.coeffWidth - 1)).length : ℕ) : ℤ),
          (List.range (rowSysNumVars S)).map fun v =>
            rawTermExpAt W S.m (List.range S.m) (rowTermToRaw term).2 true
              ((rowTermToRaw term).1.getD (S.coeffWidth - 1) 0) v) := by
      rw [encSparseMonomial_eq_raw]
      congr 1
      simp only [List.length_range, min_self, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [← finRange_map_val (rowSysNumVars S), List.map_map]
      apply List.map_congr_left
      intro v _
      simp only [Function.comp_apply]
      have hget : (rowTermToRaw term).1.getD (S.coeffWidth - 1) 0 =
          (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩).1 := by
        unfold rowTermToRaw
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      rw [hget]
      simpa [rowSysWireVar] using (hbase v true (rowSysWireVar S (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩))).symm
    have hconst : encSparseMonomial
        ({ coeff := -sgn
           exps := fun v => ∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0 } :
          SparseMonomial (rowSysNumVars S)) =
        encRawMonomial
        (-sgn, (List.range (rowSysNumVars S)).map fun v =>
          rawTermExpAt W S.m (List.range S.m) (rowTermToRaw term).2 false 0 v) := by
      rw [encSparseMonomial_eq_raw]
      congr 1
      congr 1
      rw [← finRange_map_val (rowSysNumVars S), List.map_map]
      apply List.map_congr_left
      intro v _
      simp only [Function.comp_apply]
      have h0 := hbase v false ⟨0, by unfold rowSysNumVars; have := S.accWire.2; omega⟩
      simpa using h0.symm
    have happ : ∀ {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
        (a₁ a₂ : List α) (b₁ b₂ : List β),
        encList ea a₁ = encList eb b₁ → encList ea a₂ = encList eb b₂ →
        encList ea (a₁ ++ a₂) = encList eb (b₁ ++ b₂) := by
      intro α β ea eb a₁ a₂ b₁ b₂ h1 h2
      have hgen : ∀ {δ : Type} (ed : δ → List Bool) (l₁ l₂ : List δ),
          encList ed (l₁ ++ l₂) = (encList ed l₁).dropLast ++ encList ed l₂ := by
        intro δ ed l₁ l₂
        induction l₁ with
        | nil => simp [encList]
        | cons x t ih =>
          simp only [List.cons_append, encList, ih]
          have hne : encList ed t ≠ [] := by cases t <;> simp [encList]
          rw [List.dropLast_cons_of_ne_nil (by simp [hne]), List.dropLast_append_of_ne_nil hne,
            List.cons_append, List.append_assoc]
      rw [hgen, hgen, h1, h2]
    refine happ encSparseMonomial encRawMonomial _ _ _ _ hlow ?_
    simp only [encList, hmsb, hconst]
    rfl

private lemma encList_flatMap_congr {α β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → List β) (g : α → List γ) (h : ∀ a, encList eb (f a) = encList ec (g a)) (l : List α) :
    encList eb (l.flatMap f) = encList ec (l.flatMap g) := by
  have happ : ∀ (a₁ a₂ : List β) (b₁ b₂ : List γ),
      encList eb a₁ = encList ec b₁ → encList eb a₂ = encList ec b₂ →
      encList eb (a₁ ++ a₂) = encList ec (b₁ ++ b₂) := by
    intro a₁ a₂ b₁ b₂ h1 h2
    have hgen : ∀ {δ : Type} (ed : δ → List Bool) (l₁ l₂ : List δ),
        encList ed (l₁ ++ l₂) = (encList ed l₁).dropLast ++ encList ed l₂ := by
      intro δ ed l₁ l₂
      induction l₁ with
      | nil => simp [encList]
      | cons x t ih =>
        simp only [List.cons_append, encList, ih]
        have hne : encList ed t ≠ [] := by cases t <;> simp [encList]
        rw [List.dropLast_cons_of_ne_nil (by simp [hne]), List.dropLast_append_of_ne_nil hne,
          List.cons_append, List.append_assoc]
    rw [hgen, hgen, h1, h2]
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.flatMap_cons]
    exact happ _ _ _ _ (h x) ih

private lemma encodePLLETR_rowSystemToPLLETR_eq_raw (S : LengthProductRowSystem) :
    encodePLLETR (rowSystemToPLLETR S) = rawRowSystemToPLLETRBitsR (rowSysToRaw S) := by
  unfold encodePLLETR rowSystemToPLLETR rawRowSystemToPLLETRBitsR rowSysToRaw
  dsimp only
  rw [encList_ofFn_eq]
  have hpairs : (List.finRange (1 + S.m)).map (fun idx : Fin (1 + S.m) =>
      if h : idx.1 = 0 then ⟨1, 0, Or.inl one_ne_zero⟩ else S.vecs ⟨idx.1 - 1, by omega⟩) =
      ⟨1, 0, Or.inl one_ne_zero⟩ :: (List.finRange S.m).map S.vecs := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ i => simp
  rw [hpairs]
  congr 1
  let W := S.circuit.numInputs + S.circuit.numGates
  -- 1. wireSignFs
  have h1 : ((List.finRange W).map fun w =>
      QFFormula.atom (.eqZero [smSq 1 (rowSysWireVar S w), smConst (-1)])).map encQFFormula =
      (List.range W).map fun w =>
        rawAtomEqZeroBits [rawSmSqR (List.range (rowSysNumVars S)) 1 w, rawSmConstR (List.range (rowSysNumVars S)) (-1)] := by
    rw [← finRange_map_val W, List.map_map, List.map_map]
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, encQFFormula, encQFAtom, encSparsePoly, rawAtomEqZeroBits, encList,
      encRawSmSq, encRawSmConst, rowSysWireVar]
  -- 2. gateFs
  have h2 : ((List.finRange S.circuit.numGates).map fun k =>
      let outVar := rowSysWireVar S ⟨S.circuit.numInputs + k.1, by omega⟩
      match S.circuit.gates k with
      | .const b => .atom (.eqZero [smLinear 1 outVar, smConst (if b then -1 else 1)])
      | .not src => .atom (.eqZero [smLinear 1 outVar, smLinear 1 (rowSysWireVar S ⟨src.1, by omega⟩)])
      | .and s₁ s₂ => .atom (.eqZero [smMul 1 (rowSysWireVar S ⟨s₁.1, by omega⟩) (rowSysWireVar S ⟨s₂.1, by omega⟩),
          smLinear 1 (rowSysWireVar S ⟨s₁.1, by omega⟩), smLinear 1 (rowSysWireVar S ⟨s₂.1, by omega⟩),
          smLinear (-2) outVar, smConst (-1)])).map encQFFormula =
      (List.range S.circuit.numGates).map fun k =>
        rawGateFormBits (List.range (rowSysNumVars S)) (S.circuit.numInputs + k)
          (((List.finRange S.circuit.numGates).map fun k => gateToRaw (S.circuit.gates k)).getD k (.const false)) := by
    rw [← finRange_map_val S.circuit.numGates, List.map_map, List.map_map]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply]
    have hget : (((List.finRange S.circuit.numGates).map fun k => gateToRaw (S.circuit.gates k)).getD k.1 (.const false)) =
        gateToRaw (S.circuit.gates k) := by
      rw [List.getD_eq_getElem _ _ (by simp [k.2])]
      simp only [List.getElem_map]
      have hk : (List.finRange S.circuit.numGates)[k.1]'(by simp [k.2]) = k := by ext; simp
      rw [hk]
    rw [hget]
    cases hg : S.circuit.gates k with
    | const b =>
      simp only [gateToRaw, rawGateFormBits, encQFFormula, encQFAtom, encSparsePoly, rawAtomEqZeroBits,
        encList, encRawSmLinear, encRawSmConst, rowSysWireVar]
    | not src =>
      simp only [gateToRaw, rawGateFormBits, encQFFormula, encQFAtom, encSparsePoly, rawAtomEqZeroBits,
        encList, encRawSmLinear, rowSysWireVar]
    | and s₁ s₂ =>
      simp only [gateToRaw, rawGateFormBits, encQFFormula, encQFAtom, encSparsePoly, rawAtomEqZeroBits,
        encList, encRawSmMul, encRawSmLinear, encRawSmConst, rowSysWireVar]
  -- 3. accF
  have h3 : ([QFFormula.atom (.eqZero [smLinear 1 (rowSysWireVar S S.accWire), smConst (-1)])]).map encQFFormula =
      [rawAtomEqZeroBits [rawSmLinearR (List.range (rowSysNumVars S)) 1 S.accWire.1,
        rawSmConstR (List.range (rowSysNumVars S)) (-1)]] := by
    simp only [List.map_singleton, encQFFormula, encQFAtom, encSparsePoly, rawAtomEqZeroBits,
      encList, encRawSmLinear, encRawSmConst, rowSysWireVar]
  -- 4. selFs
  have h4 : ((List.finRange W).flatMap fun w =>
      (List.finRange S.m).flatMap fun e =>
        let d : ℤ := (S.vecs e).normSq
        let yV := rowSysSelVar S w e
        let sV := rowSysWireVar S w
        [ QFFormula.atom (.geZero [smLinear 1 yV]),
          QFFormula.atom (.eqZero [smSq 2 yV, smLinear (-(d - 1)) sV, smConst (-(d + 1))]) ]).map encQFFormula =
      (List.range W).flatMap fun w =>
        (List.range S.m).flatMap fun e =>
          let d : ℤ := (((List.finRange S.m).map S.vecs).getD e ⟨1, 0, Or.inl one_ne_zero⟩).normSq
          let yV := W + w * S.m + e
          [ rawAtomGeZeroBits [rawSmLinearR (List.range (rowSysNumVars S)) 1 yV],
            rawAtomEqZeroBits [rawSmSqR (List.range (rowSysNumVars S)) 2 yV,
              rawSmLinearR (List.range (rowSysNumVars S)) (-(d - 1)) w,
              rawSmConstR (List.range (rowSysNumVars S)) (-(d + 1))] ] := by
    rw [List.map_flatMap, ← finRange_map_val W, List.flatMap_map]
    congr 1; funext w
    rw [List.map_flatMap, ← finRange_map_val S.m, List.flatMap_map]
    congr 1; funext e
    have hget : (((List.finRange S.m).map S.vecs).getD e.1 ⟨1, 0, Or.inl one_ne_zero⟩) = S.vecs e := by
      rw [List.getD_eq_getElem _ _ (by simp [e.2])]; simp
    simp only [hget, List.map_cons, List.map_nil, encQFFormula, encQFAtom, encSparsePoly,
      rawAtomGeZeroBits, rawAtomEqZeroBits, encList, encRawSmLinear, encRawSmSq, encRawSmConst,
      rowSysSelVar, rowSysWireVar]
    rfl
  -- 5. weakRowFs
  have h5 : ((List.finRange S.k).map fun j =>
      QFFormula.atom (.geZero ((S.rowTerms j).flatMap (encodeRowTermPoly S 1)))).map encQFFormula =
      ((List.finRange S.k).map fun j => (S.rowTerms j).map rowTermToRaw).map fun terms =>
        rawAtomGeZeroBits (terms.flatMap
          (rawEncodeRowTermPolyR W S.m S.coeffWidth (List.range S.m) (List.range (rowSysNumVars S))
            (List.range (S.coeffWidth - 1)) 1)) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, encQFFormula, encQFAtom, rawAtomGeZeroBits, List.flatMap_map]
    congr 3
    exact encList_flatMap_congr encSparseMonomial encRawMonomial
      (encodeRowTermPoly S 1) _ (fun t => encRowTermPoly_eq_raw S 1 t) (S.rowTerms j)
  -- 6. strictRowFs
  have h6 : (match S.strictRow with
      | none => []
      | some ts => [QFFormula.not (.atom (.geZero (ts.flatMap (encodeRowTermPoly S (-1)))))]).map encQFFormula =
      match S.strictRow.map (List.map rowTermToRaw) with
      | none => []
      | some ts =>
        [rawNotGeZeroBits (ts.flatMap
          (rawEncodeRowTermPolyR W S.m S.coeffWidth (List.range S.m) (List.range (rowSysNumVars S))
            (List.range (S.coeffWidth - 1)) (-1)))] := by
    cases hsr : S.strictRow with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, List.map_singleton, encQFFormula, encQFAtom, rawNotGeZeroBits, List.flatMap_map]
      congr 1; congr 6
      exact encList_flatMap_congr encSparseMonomial encRawMonomial
        (encodeRowTermPoly S (-1)) _ (fun t => encRowTermPoly_eq_raw S (-1) t) ts
  have hnv : S.circuit.numInputs + S.circuit.numGates + (S.circuit.numInputs + S.circuit.numGates) * S.m =
      rowSysNumVars S := rfl
  simp only [hnv]
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  simp only [← List.map_append]
  have hbig : ∀ (big : List (QFFormula (rowSysNumVars S)) → QFFormula (rowSysNumVars S)),
      big [] = .const true → (∀ f t, big (f :: t) = .and f (big t)) →
      ∀ fs, encQFFormula (big fs) = rawBigAndBits (fs.map encQFFormula) := by
    intro big hnil hcons fs
    induction fs with
    | nil => rw [hnil]; rfl
    | cons f t ih =>
      rw [hcons, List.map_cons, rawBigAndBits_cons, encQFFormula, ih]
  exact hbig _ rfl (fun _ _ => rfl) _

/-- `rowSystemToPLLETR` is computable in polynomial time by a `TM2` whenever `S.circuit.numInputs`
is bounded by a polynomial `P` of `(encodeLengthProductRowSystem S).length`. -/
theorem rowSystemToPLLETR_polyTM_of_bound (P : Polynomial ℕ) :
    PolyTM
      (fun S : {S : LengthProductRowSystem // S.circuit.numInputs ≤ P.eval (encodeLengthProductRowSystem S).length} =>
        encodeLengthProductRowSystem S.1)
      encodePLLETR
      (fun S => rowSystemToPLLETR S.1) := by
  obtain ⟨m⟩ := rawRowSystemToPLLETRBitsR_polyTM P
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun S => ?_⟩⟩
  let b : BoundedRawRowSys P := ⟨rowSysToRaw S.1, rowSysToRaw_bounds P S.1 S.2⟩
  have hin : encodeLengthProductRowSystem S.1 = encRawRowSys b.1 :=
    encodeLengthProductRowSystem_eq_raw S.1
  have hout : encodePLLETR (rowSystemToPLLETR S.1) = rawRowSystemToPLLETRBitsR b.1 :=
    encodePLLETR_rowSystemToPLLETR_eq_raw S.1
  rw [hin, hout]
  exact m.outputsFun b

end ConnLean

