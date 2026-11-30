import ConnLean.TM2Core

/-!
# Polynomial-Time `TM2` Standard Library (`PolyTM`)

This file builds a complete standard library of polynomial-time `TM2` primitives purely on top of
`ConnLean.TM2Core` (using `PolyTM.comp`, `PolyTM.pair`, `PolyTM.ite`, `PolyTM.ite_subtype`,
`PolyTM.iter`, and `HasPolySplitter`), with zero raw `FinTM2` constructions and zero `sorry`s.

## Contents
0. General `PolyTM` combinator ergonomics (`encProd`, projections, tuples, `encLen`, etc.).
1. `Bool` & `Option` combinators (`bnot`, `band`, `bor`, `bxor`, `beqBool`, `some`, `isSome`,
   `optionElim`).
2. `ℕ` arithmetic on `encNat` (`natSucc`, `natPred`, `natDiv2`, `natMod2`, `natMul2`, `natTestBit`,
   `natAdd`, `natSub`, `natMul`, `natDiv`, `natMod`, `natGcd`, `natSqrt`, `natLog2`, `natBitLen`,
   `natBeq`, `natBle`, `natBlt`, `natToUnary`, `unaryToNat`).
3. `ℤ` arithmetic on `encInt` (`intOfNat`, `intNeg`, `intNatAbs`, `intAdd`, `intSub`, `intMul`,
   `intEdiv`, `intEmod`, `intBeq`, `intBle`, `intBlt`).
4. `ℚ` arithmetic on `encRat` (`ratOfInt`, `mkRat`, `ratNeg`, `ratAdd`, `ratSub`, `ratMul`,
   `ratDiv`, `ratBeq`, `ratBle`).
5. `GaussianInt` & `GaussianRat` arithmetic (`gIntAdd`, `gIntSub`, `gIntMul`, `gIntConj`,
   `gIntNormSq`, `gRatAdd`, `gRatSub`, `gRatMul`, `gRatConj`, `gRatNormSq`, `gRatCayley`).
6. `List` combinators on `encList` (`listNil`, `listCons`, `listIsEmpty`, `listHeadD`, `listTail`,
   `listLen`, `listAppend`, `listReverse`, `listGetD`, `listTake`, `listDrop`, `listRange`,
   `listMap`, `listFlatMap`, `listFoldl`, `listFilter`).
-/

namespace ConnLean

/-! ## Section 0: General Combinator Ergonomics -/

/-- Self-delimiting product encoding on `α × β`, built from `encPair`. -/
abbrev encProd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool :=
  fun p => encPair (ea p.1) (eb p.2)

lemma encProd_length {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (encProd ea eb p).length = 2 * (ea p.1).length + 1 + (eb p.2).length :=
  encPair_length (ea p.1) (eb p.2)

lemma left_le_encProd_length {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (ea p.1).length ≤ (encProd ea eb p).length :=
  left_le_encPair_length (ea p.1) (eb p.2)

lemma right_le_encProd_length {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (eb p.2).length ≤ (encProd ea eb p).length :=
  right_le_encPair_length (ea p.1) (eb p.2)

lemma PolyTM.restrict {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {P : α → Prop} (hf : PolyTM ea eb f) :
    PolyTM (fun x : Subtype P => ea x.1) eb (fun x => f x.1) := by
  obtain ⟨m⟩ := hf
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => m.outputsFun x.1⟩⟩

lemma PolyTM.fst_of {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β × γ} (hf : PolyTM ea (encProd eb ec) f) :
    PolyTM ea eb (fun a => (f a).1) :=
  PolyTM.comp hf PolyTM.fst

lemma PolyTM.snd_of {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β × γ} (hf : PolyTM ea (encProd eb ec) f) :
    PolyTM ea ec (fun a => (f a).2) :=
  PolyTM.comp hf PolyTM.snd

lemma PolyTM.comp₂ {α β γ δ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    {f : α → β} {g : α → γ} {k : β × γ → δ}
    (hf : PolyTM ea eb f) (hg : PolyTM ea ec g) (hk : PolyTM (encProd eb ec) ed k) :
    PolyTM ea ed (fun a => k (f a, g a)) :=
  PolyTM.comp (PolyTM.pair hf hg) hk

lemma PolyTM.swap {α β : Type} {ea : α → List Bool} {eb : β → List Bool} :
    PolyTM (encProd ea eb) (encProd eb ea) Prod.swap :=
  PolyTM.pair PolyTM.snd PolyTM.fst

lemma PolyTM.diag {α : Type} (ea : α → List Bool) :
    PolyTM ea (encProd ea ea) (fun a => (a, a)) :=
  PolyTM.pair (PolyTM.id ea) (PolyTM.id ea)

lemma PolyTM.prodMap {α β γ δ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    {f : α → γ} {g : β → δ}
    (hf : PolyTM ea ec f) (hg : PolyTM eb ed g) :
    PolyTM (encProd ea eb) (encProd ec ed) (Prod.map f g) :=
  PolyTM.pair (PolyTM.comp PolyTM.fst hf) (PolyTM.comp PolyTM.snd hg)

lemma PolyTM.encLen {α : Type} (ea : α → List Bool) :
    PolyTM ea encNat (fun a => (ea a).length) :=
  PolyTM.comp (PolyTM.reindex (ea := ea) (eb := _root_.id) (f := ea) (fun _ => rfl))
    PolyTM.listLength

lemma PolyTM.append_bits {α : Type} {ea : α → List Bool} {f g : α → List Bool}
    (hf : PolyTM ea _root_.id f) (hg : PolyTM ea _root_.id g) :
    PolyTM ea _root_.id (fun a => f a ++ g a) :=
  PolyTM.comp (PolyTM.pair hf hg) PolyTM.append_pair

lemma PolyTM.cons_bits {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (b : Bool) (hf : PolyTM ea _root_.id f) :
    PolyTM ea _root_.id (fun a => b :: f a) :=
  PolyTM.comp hf (PolyTM.cons b)

lemma PolyTM.tail_bits {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (hf : PolyTM ea _root_.id f) :
    PolyTM ea _root_.id (fun a => (f a).tail) :=
  PolyTM.comp hf PolyTM.tail

lemma PolyTM.headD_bits {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (d : Bool) (hf : PolyTM ea _root_.id f) :
    PolyTM ea encBool (fun a => (f a).headD d) :=
  PolyTM.comp hf (PolyTM.headD d)

lemma PolyTM.isNil_bits {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (hf : PolyTM ea _root_.id f) :
    PolyTM ea encBool (fun a => (f a).isEmpty) :=
  PolyTM.comp hf PolyTM.isNil

lemma PolyTM.reverse_bits {α : Type} {ea : α → List Bool} {f : α → List Bool}
    (hf : PolyTM ea _root_.id f) :
    PolyTM ea _root_.id (fun a => (f a).reverse) :=
  PolyTM.comp hf PolyTM.reverse

lemma PolyTM.output_poly {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (hf : PolyTM ea eb f) :
    ∃ Q : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ Q.eval (ea a).length := by
  obtain ⟨m⟩ := hf
  exact ⟨outputLengthPoly m, output_length_le_poly m⟩

/-! ## Section 1: `Bool` & `Option` Combinators -/

lemma PolyTM.bnot : PolyTM encBool encBool (fun b => !b) :=
  PolyTM.of_eq (fun b => by cases b <;> rfl)
    (PolyTM.ite (PolyTM.id encBool)
      (PolyTM.const encBool encBool false)
      (PolyTM.const encBool encBool true))

lemma PolyTM.band : PolyTM (encProd encBool encBool) encBool (fun p => p.1 && p.2) :=
  PolyTM.of_eq (fun p => by cases p.1 <;> cases p.2 <;> rfl)
    (PolyTM.ite PolyTM.fst PolyTM.snd (PolyTM.const _ encBool false))

lemma PolyTM.bor : PolyTM (encProd encBool encBool) encBool (fun p => p.1 || p.2) :=
  PolyTM.of_eq (fun p => by cases p.1 <;> cases p.2 <;> rfl)
    (PolyTM.ite PolyTM.fst (PolyTM.const _ encBool true) PolyTM.snd)

lemma PolyTM.bxor : PolyTM (encProd encBool encBool) encBool (fun p => xor p.1 p.2) :=
  PolyTM.of_eq (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
    (PolyTM.ite PolyTM.fst (PolyTM.comp PolyTM.snd PolyTM.bnot) PolyTM.snd)

lemma PolyTM.beqBool : PolyTM (encProd encBool encBool) encBool (fun p => p.1 == p.2) :=
  PolyTM.of_eq (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
    (PolyTM.ite PolyTM.fst PolyTM.snd (PolyTM.comp PolyTM.snd PolyTM.bnot))

lemma PolyTM.some {α : Type} (ea : α → List Bool) :
    PolyTM ea (encOption ea) Option.some :=
  PolyTM.comp
    (PolyTM.cons_bits true (PolyTM.reindex (ea := ea) (eb := _root_.id) (f := ea) (fun _ => rfl)))
    (PolyTM.reindex (ea := _root_.id) (eb := _root_.id) (f := _root_.id) (fun _ => rfl))
  |> fun h => by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun a => by simpa [encOption] using m.outputsFun a⟩⟩

lemma PolyTM.isSome {α : Type} (ea : α → List Bool) :
    PolyTM (encOption ea) encBool Option.isSome :=
  PolyTM.of_eq (fun o => by cases o <;> simp [encOption])
    (PolyTM.headD_bits false
      (PolyTM.reindex (ea := encOption ea) (eb := _root_.id) (f := encOption ea) (fun _ => rfl)))

lemma PolyTM.optionElim {α β γ : Type}
    {ea : α → List Bool} {encA : β → List Bool} {eb : γ → List Bool}
    {fNone : α → γ} {fSome : α × β → γ}
    (hNone : PolyTM ea eb fNone)
    (hSome : PolyTM (encProd ea encA) eb fSome) :
    PolyTM (encProd ea (encOption encA)) eb
      (fun p => p.2.elim (fNone p.1) (fun b => fSome (p.1, b))) := by
  have hc : PolyTM (encProd ea (encOption encA)) encBool (fun p => p.2.isSome) :=
    PolyTM.comp PolyTM.snd (PolyTM.isSome encA)
  have ht : PolyTM (fun x : {p : α × Option β // p.2.isSome = true} => encProd ea (encOption encA) x.1)
      eb (fun x => fSome (x.1.1, x.1.2.get x.2)) := by
    have hfst : PolyTM (fun x : {p : α × Option β // p.2.isSome = true} => encProd ea (encOption encA) x.1)
        ea (fun x => x.1.1) := PolyTM.restrict PolyTM.fst
    have hval : PolyTM (fun x : {p : α × Option β // p.2.isSome = true} => encProd ea (encOption encA) x.1)
        encA (fun x => x.1.2.get x.2) := by
      have htail : PolyTM (fun x : {p : α × Option β // p.2.isSome = true} => encProd ea (encOption encA) x.1)
          _root_.id (fun x => (encOption encA x.1.2).tail) :=
        PolyTM.tail_bits (PolyTM.restrict
          (PolyTM.comp PolyTM.snd
            (PolyTM.reindex (ea := encOption encA) (eb := _root_.id) (f := encOption encA) (fun _ => rfl))))
      obtain ⟨m⟩ := htail
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨⟨a, o⟩, ho⟩
      cases o with
      | none => simp at ho
      | some b => simpa [encOption] using m.outputsFun ⟨(a, Option.some b), ho⟩
    exact PolyTM.comp₂ hfst hval hSome
  have hf : PolyTM (fun x : {p : α × Option β // p.2.isSome = false} => encProd ea (encOption encA) x.1)
      eb (fun x => fNone x.1.1) :=
    PolyTM.comp (PolyTM.restrict PolyTM.fst) hNone
  have hite := PolyTM.ite_subtype (f := fun p => match p.2 with | Option.none => fNone p.1 | Option.some b => fSome (p.1, b))
    (g := fun p => fNone p.1) hc
    (PolyTM.of_eq (fun x => by rcases x with ⟨⟨a, o⟩, ho⟩; cases o <;> simp at ho ⊢) ht) hf
  exact PolyTM.of_eq (fun p => by rcases p with ⟨a, o⟩; cases o <;> simp) hite

/-! ## Section 2: `ℕ` Arithmetic (on `encNat`) -/

private lemma natBitsLSB_eq_nil_iff (n : ℕ) : natBitsLSB n = [] ↔ n = 0 := by
  cases n with
  | zero => simp [natBitsLSB]
  | succ m => simp [natBitsLSB]

private lemma encNat_eq_encPair (n : ℕ) : encNat n = encPair (natBitsLSB n) [] := by
  simp [encNat, encPair]

lemma encNat_length_eq (n : ℕ) : (encNat n).length = 2 * (natBitsLSB n).length + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

lemma natBitsLSB_length_le_encNat (n : ℕ) : (natBitsLSB n).length ≤ (encNat n).length := by
  rw [encNat_length_eq]; omega

/-- Extract `natBitsLSB n` from `encNat n`. -/
lemma PolyTM.natToBits : PolyTM encNat _root_.id natBitsLSB := by
  have h := PolyTM.fst (eb := natBitsLSB) (ec := fun _ : Unit => ([] : List Bool))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun n => ?_⟩⟩
  simpa [encNat_eq_encPair] using m.outputsFun (n, ())

/-- Pack canonical `natBitsLSB n` into `encNat n`. -/
lemma PolyTM.bitsToNat_canon : PolyTM natBitsLSB encNat _root_.id := by
  have h := PolyTM.pair (PolyTM.id natBitsLSB)
    (PolyTM.const natBitsLSB (fun _ : Unit => ([] : List Bool)) ())
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun n => ?_⟩⟩
  simpa [encNat_eq_encPair] using m.outputsFun n

private lemma stripLeadingFalse_spec (l : List Bool) :
    let step : List Bool → List Bool := fun xs =>
      if xs.headD true then xs else xs.tail
    ∀ k, l.length ≤ k →
      (step^[k] l).reverse = natBitsLSB (lsbVal l.reverse) := by
  intro step k hk
  have hfix : ∀ (xs : List Bool) (m : ℕ), xs.headD true = true → step^[m] xs = xs := by
    intro xs m hx
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have hs : step xs = xs := by simp only [step, hx, ↓reduceIte]
      rw [hs, ih]
  have hstep_false : ∀ (xs : List Bool) (m : ℕ),
      step^[m + 1] (false :: xs) = step^[m] xs := by
    intro xs m
    rw [Function.iterate_succ_apply]
    rfl
  have hgen : ∀ (r : List Bool) (m : ℕ), r.length ≤ m →
      (step^[m] r).reverse = natBitsLSB (lsbVal r.reverse) := by
    intro r
    induction r with
    | nil =>
      intro m _
      rw [hfix [] m rfl]
      simp [lsbVal, natBitsLSB]
    | cons b t ih =>
      intro m hm
      cases b with
      | false =>
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
        rw [hstep_false, ih m' (by simp at hm; omega)]
        congr 1
        have hlsb : ∀ xs : List Bool, lsbVal (xs ++ [false]) = lsbVal xs := by
          intro xs; induction xs with
          | nil => simp [lsbVal]
          | cons x xt ixt => simp [lsbVal, ixt]
        simp [List.reverse_cons, hlsb]
      | true =>
        rw [hfix (true :: t) m rfl]
        have hcanon : ∀ (xs : List Bool), xs ++ [true] = natBitsLSB (lsbVal (xs ++ [true])) := by
          intro xs
          induction xs with
          | nil => simp [lsbVal, natBitsLSB]
          | cons x xt ixt =>
            have hpos : 0 < lsbVal (xt ++ [true]) := by
              clear ixt
              induction xt with
              | nil => simp [lsbVal]
              | cons _ _ ih2 => simp only [List.cons_append, lsbVal]; omega
            cases x with
            | false =>
              simp only [List.cons_append, lsbVal, Bool.false_eq_true, ↓reduceIte, zero_add]
              obtain ⟨k', hk'⟩ : ∃ k', lsbVal (xt ++ [true]) = k' + 1 :=
                ⟨lsbVal (xt ++ [true]) - 1, by omega⟩
              rw [hk'] at ixt ⊢
              rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, natBitsLSB_succ_even, ← ixt]
            | true =>
              simp only [List.cons_append, lsbVal, ↓reduceIte]
              rw [show 1 + 2 * lsbVal (xt ++ [true]) = 2 * lsbVal (xt ++ [true]) + 1 by omega,
                natBitsLSB_succ_odd, ← ixt]
        simpa [List.reverse_cons] using hcanon t.reverse
  exact hgen l k hk

/-- Convert an arbitrary LSB-first bit list (possibly with trailing `false`s) to `encNat (lsbVal bs)`. -/
lemma PolyTM.ofLsbBits : PolyTM _root_.id encNat lsbVal := by
  let step : List Bool → List Bool := fun xs => if xs.headD true then xs else xs.tail
  have hstep : PolyTM _root_.id _root_.id step :=
    PolyTM.ite (PolyTM.headD true) (PolyTM.id _root_.id) PolyTM.tail
  have hiter : PolyTM _root_.id _root_.id (fun bs : List Bool => step^[bs.length] bs.reverse) := by
    refine PolyTM.iter PolyTM.reverse hstep PolyTM.listLength Polynomial.X Polynomial.X
      (fun bs => by simp) (fun bs k _ => ?_)
    have hlen : ∀ (m : ℕ) (xs : List Bool), (step^[m] xs).length ≤ xs.length := by
      intro m
      induction m with
      | zero => intro xs; simp
      | succ m ih =>
        intro xs
        rw [Function.iterate_succ_apply]
        have h1 : (step xs).length ≤ xs.length := by
          simp only [step]; split_ifs <;> simp
        exact le_trans (ih (step xs)) h1
    simpa using hlen k bs.reverse
  have hcanon : PolyTM _root_.id natBitsLSB lsbVal := by
    have hrev := PolyTM.reverse_bits hiter
    obtain ⟨m⟩ := hrev
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun bs => ?_⟩⟩
    have heq := stripLeadingFalse_spec bs.reverse bs.length (by simp)
    rw [List.reverse_reverse] at heq
    have hout := m.outputsFun bs
    rw [heq] at hout
    exact hout
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (f := lsbVal) (g := _root_.id) hcanon PolyTM.bitsToNat_canon)

lemma PolyTM.natDiv2 : PolyTM encNat encNat (fun n => n / 2) := by
  have h : PolyTM encNat natBitsLSB (fun n => n / 2) := by
    have ht := PolyTM.tail_bits PolyTM.natToBits
    obtain ⟨m⟩ := ht
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun n => ?_⟩⟩
    have heq : (natBitsLSB n).tail = natBitsLSB (n / 2) := by
      cases n with
      | zero => simp [natBitsLSB]
      | succ m => simp [natBitsLSB]
    simpa [heq] using m.outputsFun n
  exact PolyTM.comp h PolyTM.bitsToNat_canon

lemma PolyTM.natOdd : PolyTM encNat encBool (fun n => n % 2 == 1) := by
  have hh := PolyTM.headD_bits false PolyTM.natToBits
  refine PolyTM.of_eq (fun n => ?_) hh
  cases n with
  | zero => simp [natBitsLSB]
  | succ m => simp [natBitsLSB]

lemma PolyTM.natMod2 : PolyTM encNat encNat (fun n => n % 2) := by
  refine PolyTM.of_eq (fun n => ?_)
    (PolyTM.ite PolyTM.natOdd (PolyTM.const encNat encNat 1) (PolyTM.const encNat encNat 0))
  by_cases h : n % 2 = 1
  · simp [h]
  · simp [h]; omega

lemma PolyTM.natMul2 : PolyTM encNat encNat (fun n => 2 * n) := by
  have h : PolyTM encNat _root_.id (fun n => false :: natBitsLSB n) :=
    PolyTM.cons_bits false PolyTM.natToBits
  refine PolyTM.of_eq (fun n => ?_) (PolyTM.comp h PolyTM.ofLsbBits)
  simp [lsbVal, lsbVal_natBitsLSB]

/-- Helper: `fun (b, n) => (if b then 1 else 0) + 2 * n`. -/
lemma PolyTM.natBitCons :
    PolyTM (encProd encBool encNat) encNat (fun p => (if p.1 then 1 else 0) + 2 * p.2) := by
  have h : PolyTM (encProd encBool encNat) _root_.id (fun p => p.1 :: natBitsLSB p.2) :=
    PolyTM.of_eq (fun p => by rcases p with ⟨b, n⟩; cases b <;> rfl)
      (PolyTM.ite PolyTM.fst
        (PolyTM.cons_bits true (PolyTM.comp PolyTM.snd PolyTM.natToBits))
        (PolyTM.cons_bits false (PolyTM.comp PolyTM.snd PolyTM.natToBits)))
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp h PolyTM.ofLsbBits)
  simp [lsbVal, lsbVal_natBitsLSB]

lemma PolyTM.natAdd : PolyTM (encProd encNat encNat) encNat (fun p => p.1 + p.2) := by
  let S := (List Bool × List Bool) × (Bool × List Bool)
  let es : S → List Bool := encProd (encProd _root_.id _root_.id) (encProd encBool _root_.id)
  let init : ℕ × ℕ → S := fun p => ((natBitsLSB p.1, natBitsLSB p.2), (false, []))
  let step : S → S := fun s =>
    let ba := s.1.1.headD false
    let bb := s.1.2.headD false
    let c := s.2.1
    let sumBit := xor (xor ba bb) c
    let newC := (ba && bb) || (c && (ba || bb))
    ((s.1.1.tail, s.1.2.tail), (newC, sumBit :: s.2.2))
  have hinit : PolyTM (encProd encNat encNat) es init :=
    PolyTM.pair
      (PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.natToBits) (PolyTM.comp PolyTM.snd PolyTM.natToBits))
      (PolyTM.const _ (encProd encBool _root_.id) (false, []))
  have hstep : PolyTM es es step := by
    have ha : PolyTM es _root_.id (fun s => s.1.1) := PolyTM.fst_of PolyTM.fst
    have hb : PolyTM es _root_.id (fun s => s.1.2) := PolyTM.snd_of PolyTM.fst
    have hc : PolyTM es encBool (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hacc : PolyTM es _root_.id (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hba : PolyTM es encBool (fun s => s.1.1.headD false) := PolyTM.headD_bits false ha
    have hbb : PolyTM es encBool (fun s => s.1.2.headD false) := PolyTM.headD_bits false hb
    have hsum : PolyTM es encBool (fun s => xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1) :=
      PolyTM.comp₂ (PolyTM.comp₂ hba hbb PolyTM.bxor) hc PolyTM.bxor
    have hnewC : PolyTM es encBool
        (fun s => (s.1.1.headD false && s.1.2.headD false) ||
          (s.2.1 && (s.1.1.headD false || s.1.2.headD false))) :=
      PolyTM.comp₂ (PolyTM.comp₂ hba hbb PolyTM.band)
        (PolyTM.comp₂ hc (PolyTM.comp₂ hba hbb PolyTM.bor) PolyTM.band) PolyTM.bor
    have hacc' : PolyTM es _root_.id
        (fun s => xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1 :: s.2.2) :=
      PolyTM.of_eq (fun s => by cases (xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1) <;> rfl)
        (PolyTM.ite hsum (PolyTM.cons_bits true hacc) (PolyTM.cons_bits false hacc))
    exact PolyTM.pair (PolyTM.pair (PolyTM.tail_bits ha) (PolyTM.tail_bits hb)) (PolyTM.pair hnewC hacc')
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (encProd encNat encNat p).length) :=
    PolyTM.encLen (encProd encNat encNat)
  have hbit_add : ∀ ba bb c : Bool,
      (if xor (xor ba bb) c then 1 else 0) + 2 * (if (ba && bb) || (c && (ba || bb)) then 1 else 0) =
      (if ba then 1 else 0) + (if bb then 1 else 0) + (if c then 1 else 0) := by
    intro ba bb c; cases ba <;> cases bb <;> cases c <;> decide
  have hInv : ∀ (k : ℕ) (a b : List Bool) (c : Bool) (acc : List Bool),
      let s := step^[k] ((a, b), (c, acc))
      s.1.1.length ≤ a.length ∧ s.1.2.length ≤ b.length ∧ s.2.2.length = acc.length + k ∧
      (a.length ≤ k → b.length ≤ k → s.1.1 = [] ∧ s.1.2 = []) ∧
      (a.length + 1 ≤ k → b.length + 1 ≤ k → s.2.1 = false) ∧
      lsbVal s.2.2.reverse + 2 ^ (acc.length + k) * (lsbVal s.1.1 + lsbVal s.1.2 + (if s.2.1 then 1 else 0)) =
        lsbVal acc.reverse + 2 ^ acc.length * (lsbVal a + lsbVal b + (if c then 1 else 0)) := by
    intro k
    induction k with
    | zero =>
      intro a b c acc
      simp only [Function.iterate_zero_apply]
      refine ⟨le_rfl, le_rfl, by simp, fun ha hb => ⟨List.eq_nil_of_length_eq_zero (by omega),
        List.eq_nil_of_length_eq_zero (by omega)⟩, fun ha _ => by omega, by simp⟩
    | succ k ih =>
      intro a b c acc
      rw [Function.iterate_succ_apply]
      set ba := a.headD false
      set bb := b.headD false
      set sb := xor (xor ba bb) c
      set nc := (ba && bb) || (c && (ba || bb))
      have hstep_eq : step ((a, b), (c, acc)) = ((a.tail, b.tail), (nc, sb :: acc)) := rfl
      rw [hstep_eq]
      have hrec := ih a.tail b.tail nc (sb :: acc)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrec
      have ha_eq : lsbVal a = (if ba then 1 else 0) + 2 * lsbVal a.tail := by
        cases a <;> simp [ba, lsbVal]
      have hb_eq : lsbVal b = (if bb then 1 else 0) + 2 * lsbVal b.tail := by
        cases b <;> simp [bb, lsbVal]
      have hbit := hbit_add ba bb c
      have hlsb_app : ∀ (xs : List Bool) (x : Bool),
          lsbVal (xs ++ [x]) = lsbVal xs + 2 ^ xs.length * (if x then 1 else 0) := by
        intro xs x; induction xs with
        | nil => simp [lsbVal]
        | cons y yt iht =>
          simp only [List.cons_append, lsbVal, iht, List.length_cons, pow_succ]
          ring
      refine ⟨le_trans h1 (by simp), le_trans h2 (by simp), by simp only [List.length_cons] at h3; omega,
        fun ha hb => h4 (by simp; omega) (by simp; omega),
        fun ha hb => ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp only [ha0, hb0, List.headD_nil, Bool.and_false, Bool.or_self, nc, ba, bb,
            Function.iterate_zero_apply]
        · exact h5 (by simp; omega) (by simp; omega)
      · simp only [List.length_cons, List.reverse_cons, hlsb_app, List.length_reverse] at h6
        have hexp : acc.length + 1 + k = acc.length + (k + 1) := by omega
        rw [hexp] at h6
        rw [h6, ha_eq, hb_eq, pow_succ]
        have : 2 ^ acc.length * (if sb then 1 else 0) +
            2 ^ acc.length * 2 * (lsbVal a.tail + lsbVal b.tail + (if nc then 1 else 0)) =
            2 ^ acc.length * ((if ba then 1 else 0) + 2 * lsbVal a.tail +
              ((if bb then 1 else 0) + 2 * lsbVal b.tail) + (if c then 1 else 0)) := by
          have := congrArg (fun t => 2 ^ acc.length * t) hbit
          linarith
        linarith
  have hIter : PolyTM (encProd encNat encNat) es
      (fun p => step^[(encProd encNat encNat p).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 12)
      (fun _ => by simp) (fun p k hk => ?_)
    have h1 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).1
    have h2 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).2.1
    have h3 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).2.2.1
    have hna : (natBitsLSB p.1).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p)
    have hnb : (natBitsLSB p.2).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.2) (right_le_encProd_length encNat encNat p)
    dsimp only [es, init]
    rw [encProd_length, encProd_length, encProd_length]
    simp only [encBool, List.length_cons, List.length_nil, _root_.id,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1 h2 h3 ⊢
    omega
  have hRes : PolyTM (encProd encNat encNat) encNat
      (fun p => lsbVal (step^[(encProd encNat encNat p).length] (init p)).2.2.reverse) :=
    PolyTM.comp (PolyTM.reverse_bits (PolyTM.snd_of (PolyTM.snd_of hIter))) PolyTM.ofLsbBits
  refine PolyTM.of_eq (fun p => ?_) hRes
  set K := (encProd encNat encNat p).length
  have hna : (natBitsLSB p.1).length + 1 ≤ K := by
    have := encNat_length_eq p.1
    have := left_le_encProd_length encNat encNat p
    omega
  have hnb : (natBitsLSB p.2).length + 1 ≤ K := by
    have := encNat_length_eq p.2
    have := right_le_encProd_length encNat encNat p
    omega
  obtain ⟨_, _, _, hnil, hc0, hval⟩ := hInv K (natBitsLSB p.1) (natBitsLSB p.2) false []
  obtain ⟨ha0, hb0⟩ := hnil (by omega) (by omega)
  have hc0' := hc0 hna hnb
  simp only [ha0, hb0, hc0', lsbVal, List.reverse_nil, List.length_nil, pow_zero, one_mul,
    zero_add, add_zero, Bool.false_eq_true, ↓reduceIte, mul_zero, lsbVal_natBitsLSB] at hval
  exact hval

lemma PolyTM.natSucc : PolyTM encNat encNat Nat.succ :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat 1) PolyTM.natAdd)

/-- Joint subtraction and `<` comparison: returns `(a < b, a - b)` in a single LSB pass. -/
private lemma PolyTM.natSubBlt :
    PolyTM (encProd encNat encNat) (encProd encBool encNat)
      (fun p => (decide (p.1 < p.2), p.1 - p.2)) := by
  let S := (List Bool × List Bool) × (Bool × List Bool)
  let es : S → List Bool := encProd (encProd _root_.id _root_.id) (encProd encBool _root_.id)
  let init : ℕ × ℕ → S := fun p => ((natBitsLSB p.1, natBitsLSB p.2), (false, []))
  let step : S → S := fun s =>
    let ba := s.1.1.headD false
    let bb := s.1.2.headD false
    let br := s.2.1
    let diffBit := xor (xor ba bb) br
    let newBr := (!ba && (bb || br)) || (bb && br)
    ((s.1.1.tail, s.1.2.tail), (newBr, diffBit :: s.2.2))
  have hinit : PolyTM (encProd encNat encNat) es init :=
    PolyTM.pair
      (PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.natToBits) (PolyTM.comp PolyTM.snd PolyTM.natToBits))
      (PolyTM.const _ (encProd encBool _root_.id) (false, []))
  have hstep : PolyTM es es step := by
    have ha : PolyTM es _root_.id (fun s => s.1.1) := PolyTM.fst_of PolyTM.fst
    have hb : PolyTM es _root_.id (fun s => s.1.2) := PolyTM.snd_of PolyTM.fst
    have hbr : PolyTM es encBool (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hacc : PolyTM es _root_.id (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hba : PolyTM es encBool (fun s => s.1.1.headD false) := PolyTM.headD_bits false ha
    have hbb : PolyTM es encBool (fun s => s.1.2.headD false) := PolyTM.headD_bits false hb
    have hdiff : PolyTM es encBool (fun s => xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1) :=
      PolyTM.comp₂ (PolyTM.comp₂ hba hbb PolyTM.bxor) hbr PolyTM.bxor
    have hnewBr : PolyTM es encBool
        (fun s => (!(s.1.1.headD false) && (s.1.2.headD false || s.2.1)) ||
          (s.1.2.headD false && s.2.1)) :=
      PolyTM.comp₂
        (PolyTM.comp₂ (PolyTM.comp hba PolyTM.bnot) (PolyTM.comp₂ hbb hbr PolyTM.bor) PolyTM.band)
        (PolyTM.comp₂ hbb hbr PolyTM.band) PolyTM.bor
    have hacc' : PolyTM es _root_.id
        (fun s => xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1 :: s.2.2) :=
      PolyTM.of_eq (fun s => by cases (xor (xor (s.1.1.headD false) (s.1.2.headD false)) s.2.1) <;> rfl)
        (PolyTM.ite hdiff (PolyTM.cons_bits true hacc) (PolyTM.cons_bits false hacc))
    exact PolyTM.pair (PolyTM.pair (PolyTM.tail_bits ha) (PolyTM.tail_bits hb)) (PolyTM.pair hnewBr hacc')
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (encProd encNat encNat p).length) :=
    PolyTM.encLen (encProd encNat encNat)
  have hbit_sub : ∀ ba bb br : Bool,
      (if ba then 1 else 0) + 2 * (if (!ba && (bb || br)) || (bb && br) then 1 else 0) =
      (if bb then 1 else 0) + (if br then 1 else 0) + (if xor (xor ba bb) br then 1 else 0) := by
    intro ba bb br; cases ba <;> cases bb <;> cases br <;> decide
  have hlsb_lt : ∀ bs : List Bool, lsbVal bs < 2 ^ bs.length := by
    intro bs; induction bs with
    | nil => simp [lsbVal]
    | cons b t ih =>
      simp only [lsbVal, List.length_cons, pow_succ]
      cases b <;> simp <;> omega
  have hInv : ∀ (k : ℕ) (a b : List Bool) (br : Bool) (acc : List Bool),
      let s := step^[k] ((a, b), (br, acc))
      s.1.1.length ≤ a.length ∧ s.1.2.length ≤ b.length ∧ s.2.2.length = acc.length + k ∧
      (a.length ≤ k → b.length ≤ k → s.1.1 = [] ∧ s.1.2 = []) ∧
      lsbVal acc.reverse + 2 ^ acc.length * (lsbVal a + 2 ^ k * (lsbVal s.1.2 + (if s.2.1 then 1 else 0))) =
        lsbVal s.2.2.reverse + 2 ^ acc.length * (lsbVal b + (if br then 1 else 0) + 2 ^ k * lsbVal s.1.1) := by
    intro k
    induction k with
    | zero =>
      intro a b br acc
      simp only [Function.iterate_zero_apply]
      refine ⟨le_rfl, le_rfl, by simp, fun ha hb => ⟨List.eq_nil_of_length_eq_zero (by omega),
        List.eq_nil_of_length_eq_zero (by omega)⟩, ?_⟩
      cases br <;> simp only [pow_zero, one_mul, Bool.false_eq_true, ↓reduceIte, add_zero] <;> ring
    | succ k ih =>
      intro a b br acc
      rw [Function.iterate_succ_apply]
      set ba := a.headD false
      set bb := b.headD false
      set db := xor (xor ba bb) br
      set nbr := (!ba && (bb || br)) || (bb && br)
      have hstep_eq : step ((a, b), (br, acc)) = ((a.tail, b.tail), (nbr, db :: acc)) := rfl
      rw [hstep_eq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih a.tail b.tail nbr (db :: acc)
      have ha_eq : lsbVal a = (if ba then 1 else 0) + 2 * lsbVal a.tail := by
        cases a <;> simp [ba, lsbVal]
      have hb_eq : lsbVal b = (if bb then 1 else 0) + 2 * lsbVal b.tail := by
        cases b <;> simp [bb, lsbVal]
      have hbit := hbit_sub ba bb br
      have hlsb_app : ∀ (xs : List Bool) (x : Bool),
          lsbVal (xs ++ [x]) = lsbVal xs + 2 ^ xs.length * (if x then 1 else 0) := by
        intro xs x; induction xs with
        | nil => simp [lsbVal]
        | cons y yt iht =>
          simp only [List.cons_append, lsbVal, iht, List.length_cons, pow_succ]
          ring
      refine ⟨le_trans h1 (by simp), le_trans h2 (by simp), by simp only [List.length_cons] at h3; omega,
        fun ha hb => h4 (by simp; omega) (by simp; omega), ?_⟩
      simp only [List.length_cons, List.reverse_cons, hlsb_app, List.length_reverse] at h5
      rw [ha_eq, hb_eq]
      have hpow1 : 2 ^ (acc.length + 1) = 2 ^ acc.length * 2 := pow_succ 2 acc.length
      have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hpow1] at h5
      rw [hpow2]
      have hbit' := congrArg (fun t => 2 ^ acc.length * t) hbit
      linarith
  have hIter : PolyTM (encProd encNat encNat) es
      (fun p => step^[(encProd encNat encNat p).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 12)
      (fun _ => by simp) (fun p k hk => ?_)
    have h1 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).1
    have h2 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).2.1
    have h3 := (hInv k (natBitsLSB p.1) (natBitsLSB p.2) false []).2.2.1
    have hna : (natBitsLSB p.1).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p)
    have hnb : (natBitsLSB p.2).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.2) (right_le_encProd_length encNat encNat p)
    dsimp only [es, init]
    rw [encProd_length, encProd_length, encProd_length]
    simp only [encBool, List.length_cons, List.length_nil, _root_.id,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1 h2 h3 ⊢
    omega
  have hBr : PolyTM (encProd encNat encNat) encBool
      (fun p => (step^[(encProd encNat encNat p).length] (init p)).2.1) :=
    PolyTM.fst_of (PolyTM.snd_of hIter)
  have hDiff : PolyTM (encProd encNat encNat) encNat
      (fun p => lsbVal (step^[(encProd encNat encNat p).length] (init p)).2.2.reverse) :=
    PolyTM.comp (PolyTM.reverse_bits (PolyTM.snd_of (PolyTM.snd_of hIter))) PolyTM.ofLsbBits
  have hOut : PolyTM (encProd encNat encNat) (encProd encBool encNat)
      (fun p => ((step^[(encProd encNat encNat p).length] (init p)).2.1,
        if (step^[(encProd encNat encNat p).length] (init p)).2.1 then 0
        else lsbVal (step^[(encProd encNat encNat p).length] (init p)).2.2.reverse)) :=
    PolyTM.pair hBr (PolyTM.ite hBr (PolyTM.const _ encNat 0) hDiff)
  refine PolyTM.of_eq (fun p => ?_) hOut
  set K := (encProd encNat encNat p).length
  have hna : (natBitsLSB p.1).length ≤ K :=
    le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p)
  have hnb : (natBitsLSB p.2).length ≤ K :=
    le_trans (natBitsLSB_length_le_encNat p.2) (right_le_encProd_length encNat encNat p)
  obtain ⟨_, _, hlen, hnil, hval⟩ := hInv K (natBitsLSB p.1) (natBitsLSB p.2) false []
  obtain ⟨ha0, hb0⟩ := hnil hna hnb
  simp only [ha0, hb0, lsbVal, List.reverse_nil, List.length_nil, pow_zero, one_mul,
    zero_add, add_zero, Bool.false_eq_true, ↓reduceIte, mul_zero, lsbVal_natBitsLSB] at hval hlen
  set s := step^[K] (init p)
  have hlt : lsbVal s.2.2.reverse < 2 ^ K := by
    have h := hlsb_lt s.2.2.reverse
    rw [List.length_reverse, hlen] at h
    exact h
  cases hbr : s.2.1 with
  | true =>
    simp only [hbr, ↓reduceIte, mul_one] at hval ⊢
    have hplt : p.1 < p.2 := by omega
    simp [hplt, Nat.sub_eq_zero_of_le (le_of_lt hplt)]
  | false =>
    simp only [hbr, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hval ⊢
    have hple : p.2 ≤ p.1 := by omega
    have hnotlt : ¬ p.1 < p.2 := by omega
    simp [hnotlt]
    omega

lemma PolyTM.natSub : PolyTM (encProd encNat encNat) encNat (fun p => p.1 - p.2) :=
  PolyTM.snd_of PolyTM.natSubBlt

lemma PolyTM.natBlt : PolyTM (encProd encNat encNat) encBool (fun p => decide (p.1 < p.2)) :=
  PolyTM.fst_of PolyTM.natSubBlt

lemma PolyTM.natBle : PolyTM (encProd encNat encNat) encBool (fun p => decide (p.1 ≤ p.2)) :=
  PolyTM.of_eq (fun p => by
    rcases p with ⟨a, b⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    by_cases h : a ≤ b
    · have hnot : ¬ b < a := by omega
      simp [h, hnot]
    · have hlt : b < a := by omega
      simp [h, hlt])
    (PolyTM.comp (PolyTM.comp PolyTM.swap PolyTM.natBlt) PolyTM.bnot)

lemma PolyTM.natBeq : PolyTM (encProd encNat encNat) encBool (fun p => p.1 == p.2) :=
  PolyTM.of_eq (fun p => by
    rcases p with ⟨a, b⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    by_cases h : a = b
    · subst h; simp
    · by_cases h1 : a ≤ b
      · have h2 : ¬ b ≤ a := by omega
        simp [h, h1, h2]
      · simp [h, h1])
    (PolyTM.comp₂ PolyTM.natBle (PolyTM.comp PolyTM.swap PolyTM.natBle) PolyTM.band)

lemma PolyTM.natPred : PolyTM encNat encNat Nat.pred :=
  PolyTM.of_eq (fun n => by simp [Nat.pred_eq_sub_one])
    (PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat 1) PolyTM.natSub)

lemma PolyTM.natMul : PolyTM (encProd encNat encNat) encNat (fun p => p.1 * p.2) := by
  let S := List Bool × (ℕ × ℕ)
  let es : S → List Bool := encProd _root_.id (encProd encNat encNat)
  let init : ℕ × ℕ → S := fun p => (natBitsLSB p.1, (p.2, 0))
  let step : S → S := fun s =>
    (s.1.tail, (2 * s.2.1, if s.1.headD false then s.2.2 + s.2.1 else s.2.2))
  have hinit : PolyTM (encProd encNat encNat) es init :=
    PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.natToBits)
      (PolyTM.pair PolyTM.snd (PolyTM.const _ encNat 0))
  have hstep : PolyTM es es step := by
    have ha : PolyTM es _root_.id Prod.fst := PolyTM.fst
    have hb : PolyTM es encNat (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hacc : PolyTM es encNat (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    exact PolyTM.pair (PolyTM.tail_bits ha)
      (PolyTM.pair (PolyTM.comp hb PolyTM.natMul2)
        (PolyTM.ite (PolyTM.headD_bits false ha)
          (PolyTM.comp₂ hacc hb PolyTM.natAdd) hacc))
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (natBitsLSB p.1).length) :=
    PolyTM.comp (PolyTM.comp PolyTM.fst PolyTM.natToBits) PolyTM.listLength
  have hInv : ∀ (k : ℕ) (bs : List Bool) (b acc : ℕ),
      let s := step^[k] (bs, (b, acc))
      s.1.length ≤ bs.length ∧
      (bs.length ≤ k → s.1 = []) ∧
      s.2.1 = 2 ^ k * b ∧
      s.2.2 + lsbVal s.1 * s.2.1 = acc + lsbVal bs * b := by
    intro k
    induction k with
    | zero =>
      intro bs b acc
      simp only [Function.iterate_zero_apply]
      exact ⟨le_rfl, fun h => List.eq_nil_of_length_eq_zero (by omega), by simp, by simp⟩
    | succ k ih =>
      intro bs b acc
      rw [Function.iterate_succ_apply]
      set bit := bs.headD false
      obtain ⟨h1, h2, h3, h4⟩ := ih bs.tail (2 * b) (if bit then acc + b else acc)
      have hbs : lsbVal bs = (if bit then 1 else 0) + 2 * lsbVal bs.tail := by
        cases bs <;> simp [bit, lsbVal]
      refine ⟨le_trans h1 (by simp), fun hk => h2 (by simp; omega), ?_, ?_⟩
      · rw [h3, pow_succ]; ring
      · rw [h4, hbs]
        cases bit <;> simp <;> ring
  have hIter : PolyTM (encProd encNat encNat) es
      (fun p => step^[(natBitsLSB p.1).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 16 * Polynomial.X + Polynomial.C 20)
      (fun p => by
        simp only [Polynomial.eval_X]
        exact le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p))
      (fun p k hk => ?_)
    dsimp only [es, init]
    obtain ⟨h1, _, h3, h4⟩ := hInv k (natBitsLSB p.1) p.2 0
    have hna : (natBitsLSB p.1).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p)
    have hnb : natBitLen p.2 ≤ (encProd encNat encNat p).length :=
      le_trans (natBitLen_le_encNat_length p.2) (right_le_encProd_length encNat encNat p)
    have hbit_pow : ∀ (m c : ℕ), natBitLen (2 ^ m * c) ≤ m + natBitLen c := by
      intro m c
      cases c with
      | zero => simp [natBitLen]
      | succ c' =>
        unfold natBitLen
        have hlt : 2 ^ m * (c' + 1) < 2 ^ (m + (Nat.log 2 (c' + 1) + 1)) := by
          rw [pow_add]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num) (c' + 1)) (by positivity)
        have hlog : Nat.log 2 (2 ^ m * (c' + 1)) < m + (Nat.log 2 (c' + 1) + 1) :=
          (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr hlt
        omega
    have hbit_mul : ∀ (x y : ℕ), natBitLen (x * y) ≤ natBitLen x + natBitLen y := by
      intro x y
      by_cases hx : x = 0; · subst hx; simp [natBitLen]
      by_cases hy : y = 0; · subst hy; simp [natBitLen]
      unfold natBitLen
      have hlt : x * y < 2 ^ (Nat.log 2 x + 1 + (Nat.log 2 y + 1)) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x)
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y)
      have hlog := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (mul_ne_zero hx hy)).mpr hlt
      omega
    have hlen_s21 : (encNat (step^[k] (natBitsLSB p.1, (p.2, 0))).2.1).length ≤ 2 * (k + natBitLen p.2) + 1 := by
      rw [h3]
      have := encNat_length_le (2 ^ k * p.2)
      have := hbit_pow k p.2
      omega
    have hs22_le : (step^[k] (natBitsLSB p.1, (p.2, 0))).2.2 ≤ p.1 * p.2 := by
      rw [lsbVal_natBitsLSB, zero_add] at h4; omega
    have hlen_s22 : (encNat (step^[k] (natBitsLSB p.1, (p.2, 0))).2.2).length ≤ 2 * (natBitLen p.1 + natBitLen p.2) + 1 := by
      have hle1 := encNat_length_le (step^[k] (natBitsLSB p.1, (p.2, 0))).2.2
      have hle2 : natBitLen (step^[k] (natBitsLSB p.1, (p.2, 0))).2.2 ≤ natBitLen (p.1 * p.2) := by
        unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right hs22_le) 1
      have hle3 := hbit_mul p.1 p.2
      omega
    have hna2 : natBitLen p.1 ≤ (encProd encNat encNat p).length :=
      le_trans (natBitLen_le_encNat_length p.1) (left_le_encProd_length encNat encNat p)
    rw [encProd_length, encProd_length]
    simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h1 hlen_s21 hlen_s22 ⊢
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.snd_of (PolyTM.snd_of hIter))
  obtain ⟨_, hnil, _, hval⟩ := hInv (natBitsLSB p.1).length (natBitsLSB p.1) p.2 0
  have h1 := hnil le_rfl
  simp only [h1, lsbVal, zero_mul, add_zero, zero_add, lsbVal_natBitsLSB] at hval
  exact hval

/-- Joint Euclidean division and remainder on `ℕ`: `(a / b, a % b)`. -/
private lemma PolyTM.natDivMod :
    PolyTM (encProd encNat encNat) (encProd encNat encNat) (fun p => (p.1 / p.2, p.1 % p.2)) := by
  let S := (ℕ × List Bool) × (ℕ × ℕ)
  let es : S → List Bool := encProd (encProd encNat _root_.id) (encProd encNat encNat)
  let init : ℕ × ℕ → S := fun p => ((p.2, (natBitsLSB p.1).reverse), (0, 0))
  let step : S → S := fun s =>
    let b := s.1.1
    let r1 := (if s.1.2.headD false then 1 else 0) + 2 * s.2.2
    if decide (b ≤ r1) then
      ((b, s.1.2.tail), (1 + 2 * s.2.1, r1 - b))
    else
      ((b, s.1.2.tail), (2 * s.2.1, r1))
  have hinit : PolyTM (encProd encNat encNat) es init :=
    PolyTM.pair
      (PolyTM.pair PolyTM.snd (PolyTM.reverse_bits (PolyTM.comp PolyTM.fst PolyTM.natToBits)))
      (PolyTM.const _ (encProd encNat encNat) (0, 0))
  have hstep : PolyTM es es step := by
    have hb : PolyTM es encNat (fun s => s.1.1) := PolyTM.fst_of PolyTM.fst
    have hbits : PolyTM es _root_.id (fun s => s.1.2) := PolyTM.snd_of PolyTM.fst
    have hq : PolyTM es encNat (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hr : PolyTM es encNat (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hr1 : PolyTM es encNat (fun s => (if s.1.2.headD false then 1 else 0) + 2 * s.2.2) :=
      PolyTM.comp₂ (PolyTM.headD_bits false hbits) hr PolyTM.natBitCons
    have hcond : PolyTM es encBool (fun s => decide (s.1.1 ≤ (if s.1.2.headD false then 1 else 0) + 2 * s.2.2)) :=
      PolyTM.comp₂ hb hr1 PolyTM.natBle
    have hq1 : PolyTM es encNat (fun s => 1 + 2 * s.2.1) :=
      PolyTM.comp₂ (PolyTM.const es encBool true) hq PolyTM.natBitCons
    have hq0 : PolyTM es encNat (fun s => 2 * s.2.1) :=
      PolyTM.comp hq PolyTM.natMul2
    have hnextQR : PolyTM es (encProd encNat encNat)
        (fun s => if decide (s.1.1 ≤ (if s.1.2.headD false then 1 else 0) + 2 * s.2.2)
          then (1 + 2 * s.2.1, ((if s.1.2.headD false then 1 else 0) + 2 * s.2.2) - s.1.1)
          else (2 * s.2.1, (if s.1.2.headD false then 1 else 0) + 2 * s.2.2)) :=
      PolyTM.ite hcond (PolyTM.pair hq1 (PolyTM.comp₂ hr1 hb PolyTM.natSub)) (PolyTM.pair hq0 hr1)
    exact PolyTM.of_eq (fun s => by simp only [step]; split_ifs <;> rfl)
      (PolyTM.pair (PolyTM.pair hb (PolyTM.tail_bits hbits)) hnextQR)
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (natBitsLSB p.1).length) :=
    PolyTM.comp (PolyTM.comp PolyTM.fst PolyTM.natToBits) PolyTM.listLength
  have hInv : ∀ (k : ℕ) (b : ℕ) (msbs : List Bool) (q r : ℕ),
      0 < b → r < b → k ≤ msbs.length →
      let s := step^[k] ((b, msbs), (q, r))
      s.1.1 = b ∧ s.1.2 = msbs.drop k ∧
      s.2.2 < b ∧
      s.2.1 * b + s.2.2 = 2 ^ k * (q * b + r) + lsbVal (msbs.take k).reverse := by
    intro k
    induction k with
    | zero =>
      intro b msbs q r _ hrb _
      exact ⟨rfl, rfl, hrb, by simp [lsbVal]⟩
    | succ k ih =>
      intro b msbs q r hb hrb hk
      rw [Function.iterate_succ_apply]
      cases msbs with
      | nil => simp at hk
      | cons bit rest =>
        simp only [List.length_cons] at hk
        set r1 := (if bit then 1 else 0) + 2 * r
        have hlsb_app : ∀ (xs : List Bool) (x : Bool),
            lsbVal (xs ++ [x]) = lsbVal xs + 2 ^ xs.length * (if x then 1 else 0) := by
          intro xs x; induction xs with
          | nil => simp [lsbVal]
          | cons y yt iht =>
            simp only [List.cons_append, lsbVal, iht, List.length_cons, pow_succ]
            ring
        by_cases hle : b ≤ r1
        · have hs : step ((b, bit :: rest), (q, r)) = ((b, rest), (1 + 2 * q, r1 - b)) := by
            change (if decide (b ≤ r1) = true then ((b, rest), (1 + 2 * q, r1 - b))
              else ((b, rest), (2 * q, r1))) = _
            simp [hle]
          rw [hs]
          have hr1_le : r1 ≤ 2 * r + 1 := by
            cases bit
            · simp [r1]
            · simp [r1]; omega
          have hr' : r1 - b < b := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih b rest (1 + 2 * q) (r1 - b) hb hr' (by omega)
          refine ⟨h1, by simpa using h2, h3, ?_⟩
          rw [h4]
          simp only [List.take_succ_cons, List.reverse_cons, hlsb_app, List.length_reverse,
            List.length_take, Nat.min_eq_left (by omega : k ≤ rest.length)]
          have hsub : r1 - b + b = r1 := Nat.sub_add_cancel hle
          have hr1_eq : r1 = (if bit then 1 else 0) + 2 * r := rfl
          have hmul : (1 + 2 * q) * b + (r1 - b) = 2 * (q * b + r) + (if bit then 1 else 0) := by
            nlinarith
          rw [hmul, pow_succ]
          ring
        · have hs : step ((b, bit :: rest), (q, r)) = ((b, rest), (2 * q, r1)) := by
            change (if decide (b ≤ r1) = true then ((b, rest), (1 + 2 * q, r1 - b))
              else ((b, rest), (2 * q, r1))) = _
            simp [hle]
          rw [hs]
          have hr' : r1 < b := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih b rest (2 * q) r1 hb hr' (by omega)
          refine ⟨h1, by simpa using h2, h3, ?_⟩
          rw [h4]
          simp only [List.take_succ_cons, List.reverse_cons, hlsb_app, List.length_reverse,
            List.length_take, Nat.min_eq_left (by omega : k ≤ rest.length)]
          rw [pow_succ]
          have : 2 * q * b + r1 = 2 * (q * b + r) + (if bit then 1 else 0) := by ring
          rw [this]
          ring
  have hPos : PolyTM (fun x : {p : ℕ × ℕ // (p.2 == 0) = false} => encProd encNat encNat x.1)
      (encProd encNat encNat) (fun x => (x.1.1 / x.1.2, x.1.1 % x.1.2)) := by
    have hIter : PolyTM (fun x : {p : ℕ × ℕ // (p.2 == 0) = false} => encProd encNat encNat x.1) es
        (fun x => step^[(natBitsLSB x.1.1).length] (init x.1)) := by
      refine PolyTM.iter (PolyTM.restrict hinit) hstep (PolyTM.restrict hbound)
        Polynomial.X (Polynomial.C 14 * Polynomial.X + Polynomial.C 20)
        (fun x => by
          simp only [Polynomial.eval_X]
          exact le_trans (natBitsLSB_length_le_encNat x.1.1) (left_le_encProd_length encNat encNat x.1))
        (fun x k hk => ?_)
      dsimp only [es, init]
      have hbpos : 0 < x.1.2 := by
        have hne : x.1.2 ≠ 0 := by simpa using x.2
        omega
      have hlen_rev : (natBitsLSB x.1.1).reverse.length = (natBitsLSB x.1.1).length := List.length_reverse
      obtain ⟨h1, h2, h3, h4⟩ := hInv k x.1.2 (natBitsLSB x.1.1).reverse 0 0 hbpos hbpos (by omega)
      have hlsb_le : lsbVal ((natBitsLSB x.1.1).reverse.take k).reverse ≤ x.1.1 := by
        have hsplit : (natBitsLSB x.1.1).reverse =
            (natBitsLSB x.1.1).reverse.take k ++ (natBitsLSB x.1.1).reverse.drop k :=
          (List.take_append_drop k _).symm
        have hrev : natBitsLSB x.1.1 =
            ((natBitsLSB x.1.1).reverse.drop k).reverse ++ ((natBitsLSB x.1.1).reverse.take k).reverse := by
          have h := congrArg List.reverse hsplit
          rw [List.reverse_reverse, List.reverse_append] at h
          exact h
        have hlsb_app2 : ∀ u v : List Bool, lsbVal (u ++ v) = lsbVal u + 2 ^ u.length * lsbVal v := by
          intro u v; induction u with
          | nil => simp [lsbVal]
          | cons y yt ihu => simp only [List.cons_append, lsbVal, ihu, List.length_cons, pow_succ]; ring
        have hval := congrArg lsbVal hrev
        rw [lsbVal_natBitsLSB, hlsb_app2] at hval
        have hpow : 1 ≤ 2 ^ ((natBitsLSB x.1.1).reverse.drop k).reverse.length := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      simp only [zero_mul, add_zero, mul_zero] at h4
      have hq_le : (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1 ≤ x.1.1 := by
        have : (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1 * 1 ≤
            (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1 * x.1.2 :=
          Nat.mul_le_mul_left _ hbpos
        omega
      have hr_le : (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.2 ≤ x.1.1 := by omega
      have hlen_q : (encNat (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1).length ≤ 2 * natBitLen x.1.1 + 1 := by
        have := encNat_length_le (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1
        have : natBitLen (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.1 ≤ natBitLen x.1.1 := by
          unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right hq_le) 1
        omega
      have hlen_r : (encNat (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.2).length ≤ 2 * natBitLen x.1.1 + 1 := by
        have := encNat_length_le (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.2
        have : natBitLen (step^[k] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2.2 ≤ natBitLen x.1.1 := by
          unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right hr_le) 1
        omega
      have hna : natBitLen x.1.1 ≤ (encProd encNat encNat x.1).length :=
        le_trans (natBitLen_le_encNat_length x.1.1) (left_le_encProd_length encNat encNat x.1)
      have hnb : (encNat x.1.2).length ≤ (encProd encNat encNat x.1).length :=
        right_le_encProd_length encNat encNat x.1
      have hdrop_len : ((natBitsLSB x.1.1).reverse.drop k).length ≤ (encProd encNat encNat x.1).length := by
        have := le_trans (natBitsLSB_length_le_encNat x.1.1) (left_le_encProd_length encNat encNat x.1)
        simp only [List.length_drop, List.length_reverse]; omega
      rw [encProd_length, encProd_length, encProd_length, h1, h2]
      simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hlen_q hlen_r ⊢
      omega
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.snd_of hIter)
    have hbpos : 0 < x.1.2 := by
      have hne : x.1.2 ≠ 0 := by simpa using x.2
      omega
    obtain ⟨_, _, hlt, hval⟩ := hInv (natBitsLSB x.1.1).length x.1.2 (natBitsLSB x.1.1).reverse 0 0
      hbpos hbpos (by simp)
    have htake : ((natBitsLSB x.1.1).reverse.take (natBitsLSB x.1.1).length).reverse = natBitsLSB x.1.1 := by
      rw [← List.length_reverse (as := natBitsLSB x.1.1), List.take_length, List.reverse_reverse]
    simp only [zero_mul, add_zero, mul_zero, htake, lsbVal_natBitsLSB] at hval
    set qr := (step^[(natBitsLSB x.1.1).length] ((x.1.2, (natBitsLSB x.1.1).reverse), (0, 0))).2
    have hval' : qr.1 * x.1.2 + qr.2 = x.1.1 := by simpa [Nat.zero_add] using hval
    have hq : qr.1 = x.1.1 / x.1.2 := by
      have hdiv := Nat.div_add_mod x.1.1 x.1.2
      have hmod := Nat.mod_lt x.1.1 hbpos
      have hcomm : qr.1 * x.1.2 = x.1.2 * qr.1 := Nat.mul_comm _ _
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : x.1.2 * (qr.1 + 1) ≤ x.1.2 * (x.1.1 / x.1.2) := Nat.mul_le_mul_left _ h
        have h2 : x.1.2 * (qr.1 + 1) = x.1.2 * qr.1 + x.1.2 := by ring
        omega
      · have h1 : x.1.2 * (x.1.1 / x.1.2 + 1) ≤ x.1.2 * qr.1 := Nat.mul_le_mul_left _ h
        have h2 : x.1.2 * (x.1.1 / x.1.2 + 1) = x.1.2 * (x.1.1 / x.1.2) + x.1.2 := by ring
        omega
    have hr : qr.2 = x.1.1 % x.1.2 := by
      have hdiv := Nat.div_add_mod x.1.1 x.1.2
      rw [hq, Nat.mul_comm] at hval'
      nlinarith
    exact Prod.ext hq hr
  have hZero : PolyTM (fun x : {p : ℕ × ℕ // (p.2 == 0) = true} => encProd encNat encNat x.1)
      (encProd encNat encNat) (fun x => (x.1.1 / x.1.2, x.1.1 % x.1.2)) := by
    refine PolyTM.of_eq (fun x => ?_)
      (PolyTM.pair (PolyTM.const _ encNat 0) (PolyTM.restrict PolyTM.fst))
    have h0 : x.1.2 = 0 := by simpa using x.2
    simp [h0]
  have hCond : PolyTM (encProd encNat encNat) encBool (fun p => p.2 == 0) :=
    PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq
  exact PolyTM.of_eq (fun p => by cases (p.2 == 0) <;> rfl)
    (PolyTM.ite_subtype hCond hZero hPos)

lemma PolyTM.natDiv : PolyTM (encProd encNat encNat) encNat (fun p => p.1 / p.2) :=
  PolyTM.fst_of PolyTM.natDivMod

lemma PolyTM.natMod : PolyTM (encProd encNat encNat) encNat (fun p => p.1 % p.2) :=
  PolyTM.snd_of PolyTM.natDivMod

lemma PolyTM.natGcd : PolyTM (encProd encNat encNat) encNat (fun p => Nat.gcd p.1 p.2) := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p => if p.2 == 0 then (p.1, 0) else (p.2, p.1 % p.2)
  have hstep : PolyTM (encProd encNat encNat) (encProd encNat encNat) step :=
    PolyTM.ite (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq)
      (PolyTM.pair PolyTM.fst (PolyTM.const _ encNat 0))
      (PolyTM.pair PolyTM.snd PolyTM.natMod)
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (encProd encNat encNat p).length) :=
    PolyTM.encLen (encProd encNat encNat)
  have hInv : ∀ (k a b : ℕ),
      let s := step^[k] (a, b)
      Nat.gcd s.1 s.2 = Nat.gcd a b ∧
      s.1 ≤ max a b ∧ s.2 ≤ max a b := by
    intro k
    induction k with
    | zero => intro a b; exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply]
      by_cases hb : b = 0
      · subst hb
        simpa [step] using ih a 0
      · have hs : step (a, b) = (b, a % b) := by simp [step, hb]
        rw [hs]
        obtain ⟨hg, h1, h2⟩ := ih b (a % b)
        have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
        refine ⟨hg.trans ((Nat.gcd_comm b (a % b)).trans ((Nat.gcd_rec b a).symm.trans (Nat.gcd_comm b a))), ?_, ?_⟩
        · exact le_trans h1 (max_le (le_max_right _ _) (le_trans (le_of_lt hmod) (le_max_right _ _)))
        · exact le_trans h2 (max_le (le_max_right _ _) (le_trans (le_of_lt hmod) (le_max_right _ _)))
  have hTerm : ∀ (k a b : ℕ), b ≤ a → a * b < 2 ^ k → (step^[k] (a, b)).2 = 0 := by
    intro k
    induction k with
    | zero =>
      intro a b _ hmul
      simp only [pow_zero] at hmul
      have h0 : a * b = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with rfl | rfl
      · have : b = 0 := by omega
        subst this; rfl
      · rfl
    | succ k ih =>
      intro a b hba hmul
      rw [Function.iterate_succ_apply]
      by_cases hb : b = 0
      · subst hb
        have hs : step (a, 0) = (a, 0) := rfl
        rw [hs]
        exact ih a 0 (Nat.zero_le _) (by simp)
      · have hs : step (a, b) = (b, a % b) := by simp [step, hb]
        rw [hs]
        have hbpos : 0 < b := Nat.pos_of_ne_zero hb
        have hmod_lt : a % b < b := Nat.mod_lt a hbpos
        have h2mod : 2 * (a % b) < a := by
          by_cases hhalf : 2 * b ≤ a
          · omega
          · have hdiv1 : a / b = 1 := by
              have h1 : 1 ≤ a / b := Nat.div_pos hba hbpos
              have h2 : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
              omega
            have hdm := Nat.div_add_mod a b
            rw [hdiv1, mul_one] at hdm
            omega
        have hprod : 2 * (b * (a % b)) < a * b := by
          have := Nat.mul_lt_mul_of_pos_left h2mod hbpos
          linarith
        rw [pow_succ] at hmul
        exact ih b (a % b) (le_of_lt hmod_lt) (by omega)
  have hIter : PolyTM (encProd encNat encNat) (encProd encNat encNat)
      (fun p => step^[(encProd encNat encNat p).length] p) := by
    refine PolyTM.iter (PolyTM.id _) hstep hbound Polynomial.X
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 10)
      (fun _ => by simp) (fun p k _ => ?_)
    obtain ⟨_, h1, h2⟩ := hInv k p.1 p.2
    have hmax : natBitLen (max p.1 p.2) ≤ (encProd encNat encNat p).length := by
      rcases le_total p.1 p.2 with h | h
      · rw [max_eq_right h]
        exact le_trans (natBitLen_le_encNat_length p.2) (right_le_encProd_length encNat encNat p)
      · rw [max_eq_left h]
        exact le_trans (natBitLen_le_encNat_length p.1) (left_le_encProd_length encNat encNat p)
    have hl1 : (encNat (step^[k] p).1).length ≤ 2 * (encProd encNat encNat p).length + 1 := by
      have := encNat_length_le (step^[k] p).1
      have : natBitLen (step^[k] p).1 ≤ natBitLen (max p.1 p.2) := by
        unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h1) 1
      omega
    have hl2 : (encNat (step^[k] p).2).length ≤ 2 * (encProd encNat encNat p).length + 1 := by
      have := encNat_length_le (step^[k] p).2
      have : natBitLen (step^[k] p).2 ≤ natBitLen (max p.1 p.2) := by
        unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h2) 1
      omega
    rw [encProd_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hl1 hl2 ⊢
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.fst_of hIter)
  rcases p with ⟨a, b⟩
  set K := (encProd encNat encNat (a, b)).length
  obtain ⟨hg, _, _⟩ := hInv K a b
  have hKeq : K = 2 * (encNat a).length + 1 + (encNat b).length := encProd_length encNat encNat (a, b)
  have hKpos : 1 ≤ K := by omega
  have hKbig : natBitLen a + natBitLen b + 1 ≤ K := by
    have h1 := natBitLen_le_encNat_length a
    have h2 := natBitLen_le_encNat_length b
    omega
  have hzero : (step^[K] (a, b)).2 = 0 := by
    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [hK', Function.iterate_succ_apply]
    by_cases hb : b = 0
    · subst hb
      have hs : step (a, 0) = (a, 0) := rfl
      rw [hs]
      exact hTerm K' a 0 (Nat.zero_le _) (by simp)
    · have hs : step (a, b) = (b, a % b) := by simp [step, hb]
      rw [hs]
      have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hprod_le : b * (a % b) ≤ a * b := by
        have : a % b ≤ a := Nat.mod_le a b
        have := Nat.mul_le_mul_left b this
        linarith
      have hlt : a * b < 2 ^ K' := by
        have h1 : a < 2 ^ natBitLen a := by
          unfold natBitLen
          by_cases h0 : a = 0
          · subst h0; simp
          · exact Nat.lt_pow_succ_log_self (by norm_num) a
        have h2 : b < 2 ^ natBitLen b := by
          unfold natBitLen
          exact Nat.lt_pow_succ_log_self (by norm_num) b
        have hm : a * b < 2 ^ (natBitLen a + natBitLen b) := by
          rw [pow_add]
          exact Nat.mul_lt_mul'' h1 h2
        exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact hTerm K' b (a % b) (le_of_lt hmod) (lt_of_le_of_lt hprod_le hlt)
  rw [hzero, Nat.gcd_zero_right] at hg
  exact hg

lemma PolyTM.natTestBit : PolyTM (encProd encNat encNat) encBool (fun p => p.1.testBit p.2) := by
  let S := List Bool × ℕ
  let es : S → List Bool := encProd _root_.id encNat
  let init : ℕ × ℕ → S := fun p => (natBitsLSB p.1, p.2)
  let step : S → S := fun s => if s.2 == 0 then s else (s.1.tail, s.2.pred)
  have hinit : PolyTM (encProd encNat encNat) es init :=
    PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.natToBits) PolyTM.snd
  have hstep : PolyTM es es step :=
    PolyTM.ite (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq)
      (PolyTM.id es)
      (PolyTM.pair (PolyTM.tail_bits PolyTM.fst) (PolyTM.comp PolyTM.snd PolyTM.natPred))
  have hbound : PolyTM (encProd encNat encNat) encNat (fun p => (natBitsLSB p.1).length) :=
    PolyTM.comp (PolyTM.comp PolyTM.fst PolyTM.natToBits) PolyTM.listLength
  have hInv : ∀ (k : ℕ) (bs : List Bool) (i : ℕ),
      let s := step^[k] (bs, i)
      s.1.length ≤ bs.length ∧ s.2 ≤ i ∧
      s.1 = bs.drop (min k i) ∧ s.2 = i - k := by
    intro k
    induction k with
    | zero => intro bs i; simp
    | succ k ih =>
      intro bs i
      rw [Function.iterate_succ_apply]
      cases i with
      | zero =>
        have hs : step (bs, 0) = (bs, 0) := rfl
        rw [hs]
        simpa using ih bs 0
      | succ i' =>
        have hs : step (bs, i' + 1) = (bs.tail, i') := by simp [step]
        rw [hs]
        obtain ⟨h1, h2, h3, h4⟩ := ih bs.tail i'
        refine ⟨le_trans h1 (by simp), by omega, ?_, by omega⟩
        rw [h3]
        have hmin : min (k + 1) (i' + 1) = min k i' + 1 := Nat.succ_min_succ k i'
        rw [hmin, ← List.drop_one, List.drop_drop, Nat.add_comm]
  have hIter : PolyTM (encProd encNat encNat) es
      (fun p => step^[(natBitsLSB p.1).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 6)
      (fun p => by
        simp only [Polynomial.eval_X]
        exact le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p))
      (fun p k _ => ?_)
    dsimp only [es, init]
    obtain ⟨h1, h2, _, _⟩ := hInv k (natBitsLSB p.1) p.2
    have hna : (natBitsLSB p.1).length ≤ (encProd encNat encNat p).length :=
      le_trans (natBitsLSB_length_le_encNat p.1) (left_le_encProd_length encNat encNat p)
    have hnb : (encNat (step^[k] (natBitsLSB p.1, p.2)).2).length ≤ 2 * (encProd encNat encNat p).length + 1 := by
      have := encNat_length_le (step^[k] (natBitsLSB p.1, p.2)).2
      have : natBitLen (step^[k] (natBitsLSB p.1, p.2)).2 ≤ natBitLen p.2 := by
        unfold natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h2) 1
      have := natBitLen_le_encNat_length p.2
      have := right_le_encProd_length encNat encNat p
      omega
    rw [encProd_length]
    simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h1 hnb ⊢
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.headD_bits false (PolyTM.fst_of hIter))
  obtain ⟨_, _, h3, _⟩ := hInv (natBitsLSB p.1).length (natBitsLSB p.1) p.2
  rw [h3]
  have htb : ∀ (i n : ℕ), ((natBitsLSB n).drop i).headD false = n.testBit i := by
    intro i
    induction i with
    | zero =>
      intro n
      cases n with
      | zero => simp [natBitsLSB]
      | succ m =>
        simp only [List.drop_zero, natBitsLSB, List.headD_cons, Nat.testBit_zero]
        have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hmod with h | h <;> simp [h]
    | succ i ih =>
      intro n
      rw [Nat.testBit_succ, ← ih (n / 2)]
      cases n with
      | zero => simp [natBitsLSB]
      | succ m => simp [natBitsLSB]
  by_cases hle : p.2 ≤ (natBitsLSB p.1).length
  · rw [Nat.min_eq_right hle, htb]
  · rw [Nat.min_eq_left (le_of_not_ge hle), List.drop_length, List.headD_nil]
    have hdrop : (natBitsLSB p.1).drop p.2 = [] := List.drop_eq_nil_of_le (le_of_not_ge hle)
    rw [← htb p.2 p.1, hdrop]; rfl

lemma PolyTM.natLog2 : PolyTM encNat encNat (Nat.log 2) := by
  have hlen : PolyTM encNat encNat (fun n => (natBitsLSB n).length) :=
    PolyTM.comp PolyTM.natToBits PolyTM.listLength
  refine PolyTM.of_eq (fun n => ?_) (PolyTM.comp hlen PolyTM.natPred)
  have hbits_len : ∀ m, 0 < m → (natBitsLSB m).length = Nat.log 2 m + 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      cases m with
      | zero => omega
      | succ m' =>
        rw [natBitsLSB, List.length_cons]
        by_cases h1 : m' + 1 = 1
        · rw [h1]; simp [natBitsLSB]
        · have h2 : 2 ≤ m' + 1 := by omega
          have hdiv_pos : 0 < (m' + 1) / 2 := by omega
          have hdiv_lt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (Nat.succ_pos m') (by norm_num)
          rw [ih _ hdiv_lt hdiv_pos]
          have hlog : Nat.log 2 ((m' + 1) / 2) + 1 = Nat.log 2 (m' + 1) := by
            have := Nat.log_div_base 2 (m' + 1)
            have hpos : 1 ≤ Nat.log 2 (m' + 1) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
            omega
          omega
  cases n with
  | zero => simp [natBitsLSB]
  | succ m =>
    simp only [Function.comp_apply]
    rw [hbits_len (m + 1) (Nat.succ_pos m)]
    simp

lemma PolyTM.natBitLen : PolyTM encNat encNat natBitLen :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp PolyTM.natLog2 PolyTM.natSucc)

lemma PolyTM.natSqrt : PolyTM encNat encNat Nat.sqrt := by
  let S := ℕ × (ℕ × ℕ)
  let es : S → List Bool := encProd encNat (encProd encNat encNat)
  let init : ℕ → S := fun n => (n, (0, n + 1))
  let step : S → S := fun s =>
    let n := s.1; let lo := s.2.1; let hi := s.2.2
    if decide (hi - lo ≤ 1) then s
    else
      let mid := (lo + hi) / 2
      if decide (mid * mid ≤ n) then (n, (mid, hi)) else (n, (lo, mid))
  have hinit : PolyTM encNat es init :=
    PolyTM.pair (PolyTM.id encNat) (PolyTM.pair (PolyTM.const encNat encNat 0) PolyTM.natSucc)
  have hstep : PolyTM es es step := by
    have hn : PolyTM es encNat Prod.fst := PolyTM.fst
    have hlo : PolyTM es encNat (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hhi : PolyTM es encNat (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hdone : PolyTM es encBool (fun s => decide (s.2.2 - s.2.1 ≤ 1)) :=
      PolyTM.comp₂ (PolyTM.comp₂ hhi hlo PolyTM.natSub) (PolyTM.const es encNat 1) PolyTM.natBle
    have hmid : PolyTM es encNat (fun s => (s.2.1 + s.2.2) / 2) :=
      PolyTM.comp (PolyTM.comp₂ hlo hhi PolyTM.natAdd) PolyTM.natDiv2
    have hle : PolyTM es encBool (fun s => decide (((s.2.1 + s.2.2) / 2) * ((s.2.1 + s.2.2) / 2) ≤ s.1)) :=
      PolyTM.comp₂ (PolyTM.comp₂ hmid hmid PolyTM.natMul) hn PolyTM.natBle
    exact PolyTM.ite hdone (PolyTM.id es)
      (PolyTM.ite hle (PolyTM.pair hn (PolyTM.pair hmid hhi)) (PolyTM.pair hn (PolyTM.pair hlo hmid)))
  have hbound : PolyTM encNat encNat ConnLean.natBitLen := PolyTM.natBitLen
  have hInv : ∀ (k n lo hi : ℕ),
      lo < hi → lo * lo ≤ n → n < hi * hi →
      let s := step^[k] (n, (lo, hi))
      s.1 = n ∧ s.2.1 < s.2.2 ∧ s.2.2 ≤ hi ∧
      s.2.1 * s.2.1 ≤ n ∧ n < s.2.2 * s.2.2 ∧
      s.2.2 - s.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro n lo hi hlt hlo hhi
      exact ⟨rfl, hlt, le_rfl, hlo, hhi, by simp⟩
    | succ k ih =>
      intro n lo hi hlt hlo hhi
      rw [Function.iterate_succ_apply]
      by_cases hd : hi - lo ≤ 1
      · have hs : step (n, (lo, hi)) = (n, (lo, hi)) := by simp only [step, hd, decide_true, ↓reduceIte]
        rw [hs]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih n lo hi hlt hlo hhi
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        have h0 : hi - lo - 1 = 0 := by omega
        rw [h0] at h6 ⊢; simpa using h6
      · set mid := (lo + hi) / 2
        have hmid_gt : lo < mid := by omega
        have hmid_lt : mid < hi := by omega
        have hdiv_pow : ∀ a, a / 2 / 2 ^ k = a / 2 ^ (k + 1) := by
          intro a; rw [Nat.div_div_eq_div_mul, ← pow_succ']
        by_cases hm : mid * mid ≤ n
        · have hs : step (n, (lo, hi)) = (n, (mid, hi)) := by
            simp only [step, hd, decide_false, Bool.false_eq_true, ↓reduceIte, mid, hm, decide_true]
          rw [hs]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih n mid hi hmid_lt hm hhi
          refine ⟨h1, h2, h3, h4, h5, ?_⟩
          have hd1 : hi - mid - 1 ≤ (hi - lo - 1) / 2 := by omega
          exact le_trans h6 (le_trans (Nat.div_le_div_right hd1) (le_of_eq (hdiv_pow _)))
        · have hs : step (n, (lo, hi)) = (n, (lo, mid)) := by
            simp only [step, hd, decide_false, Bool.false_eq_true, ↓reduceIte, mid, hm]
          rw [hs]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih n lo mid hmid_gt hlo (by omega)
          refine ⟨h1, h2, le_trans h3 (le_of_lt hmid_lt), h4, h5, ?_⟩
          have hd1 : mid - lo - 1 ≤ (hi - lo - 1) / 2 := by omega
          exact le_trans h6 (le_trans (Nat.div_le_div_right hd1) (le_of_eq (hdiv_pow _)))
  have hIter : PolyTM encNat es (fun n => step^[ConnLean.natBitLen n] (init n)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 14 * Polynomial.X + Polynomial.C 20)
      (fun n => by simpa using natBitLen_le_encNat_length n)
      (fun n k _ => ?_)
    have hhi0 : n < (n + 1) * (n + 1) := by nlinarith
    obtain ⟨h1, h2, h3, _, _, _⟩ := hInv k n 0 (n + 1) (Nat.succ_pos n) (by simp) hhi0
    have hbl_succ : ConnLean.natBitLen (n + 1) ≤ ConnLean.natBitLen n + 1 := by
      unfold ConnLean.natBitLen
      by_cases h0 : n = 0
      · subst h0; simp
      · have hlt : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          rw [pow_succ]; omega
        have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega : n + 1 ≠ 0)).mpr hlt
        omega
    have hna : ConnLean.natBitLen n ≤ (encNat n).length := natBitLen_le_encNat_length n
    have hl2 : (encNat (step^[k] (init n)).2.2).length ≤ 2 * (encNat n).length + 3 := by
      have := encNat_length_le (step^[k] (init n)).2.2
      have : ConnLean.natBitLen (step^[k] (init n)).2.2 ≤ ConnLean.natBitLen (n + 1) := by
        unfold ConnLean.natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h3) 1
      omega
    have hl1 : (encNat (step^[k] (init n)).2.1).length ≤ 2 * (encNat n).length + 3 := by
      have := encNat_length_le (step^[k] (init n)).2.1
      have : ConnLean.natBitLen (step^[k] (init n)).2.1 ≤ ConnLean.natBitLen (n + 1) := by
        unfold ConnLean.natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right (le_trans (le_of_lt h2) h3)) 1
      omega
    simp only [es, encProd_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, init] at h1 hl1 hl2 ⊢
    rw [h1]
    omega
  refine PolyTM.of_eq (fun n => ?_) (PolyTM.fst_of (PolyTM.snd_of hIter))
  have hhi0 : n < (n + 1) * (n + 1) := by nlinarith
  obtain ⟨_, hlt, _, hlo, hhi, hdiff⟩ := hInv (ConnLean.natBitLen n) n 0 (n + 1) (Nat.succ_pos n) (by simp) hhi0
  have hlt_pow : n < 2 ^ ConnLean.natBitLen n := by
    unfold ConnLean.natBitLen
    by_cases h0 : n = 0
    · subst h0; simp
    · exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hdiv0 : (n + 1 - 0 - 1) / 2 ^ ConnLean.natBitLen n = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv0] at hdiff
  set lo := (step^[ConnLean.natBitLen n] (init n)).2.1
  set hi := (step^[ConnLean.natBitLen n] (init n)).2.2
  have hhi_eq : hi = lo + 1 := by omega
  rw [hhi_eq] at hhi
  exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩

lemma PolyTM.unaryToNat : PolyTM encUnary encNat _root_.id :=
  PolyTM.of_eq (fun n => by simp [encUnary])
    (PolyTM.comp (PolyTM.encLen encUnary) PolyTM.natPred)

lemma PolyTM.natToUnary {α : Type} {ea : α → List Bool} {f : α → ℕ}
    (hf : PolyTM ea encNat f) (P : Polynomial ℕ) (hP : ∀ a, f a ≤ P.eval (ea a).length) :
    PolyTM ea encUnary f := by
  have hIter : PolyTM ea _root_.id (fun a => (fun l : List Bool => true :: l)^[f a] [false]) := by
    refine PolyTM.iter (PolyTM.const ea _root_.id [false]) (PolyTM.cons true) hf P
      (P + Polynomial.C 1) hP (fun a k hk => ?_)
    have hlen : ∀ m (l : List Bool), ((fun xs : List Bool => true :: xs)^[m] l).length = m + l.length := by
      intro m; induction m with
      | zero => intro l; simp
      | succ m ih => intro l; rw [Function.iterate_succ_apply, ih]; simp; omega
    dsimp only [_root_.id]
    rw [hlen k [false]]
    simp only [List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_C]
    have := hP a
    omega
  obtain ⟨m⟩ := hIter
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
  have heq : ∀ n : ℕ, (fun l : List Bool => true :: l)^[n] [false] = encUnary n := by
    intro n; induction n with
    | zero => simp [encUnary]
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [encUnary, List.replicate_succ]
  simpa [heq] using m.outputsFun a

/-! ## Section 3: `ℤ` Arithmetic (on `encInt`) -/

private lemma PolyTM.intIsNeg : PolyTM encInt encBool (fun z => decide (z < 0)) :=
  PolyTM.of_eq (fun z => by simp [encInt])
    (PolyTM.headD_bits false
      (PolyTM.reindex (ea := encInt) (eb := _root_.id) (f := encInt) (fun _ => rfl)))

lemma PolyTM.intNatAbs : PolyTM encInt encNat Int.natAbs := by
  have ht := PolyTM.tail_bits
    (PolyTM.reindex (ea := encInt) (eb := _root_.id) (f := encInt) (fun _ => rfl))
  obtain ⟨m⟩ := ht
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun z => ?_⟩⟩
  simpa [encInt] using m.outputsFun z

/-- Pack `(isNeg, mag)` into `ℤ` (normalizing `-0` to `0`). -/
private lemma PolyTM.intOfSignAbs :
    PolyTM (encProd encBool encNat) encInt (fun p => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) := by
  have hSign : PolyTM (encProd encBool encNat) encBool (fun p => p.1 && !(p.2 == 0)) :=
    PolyTM.comp₂ PolyTM.fst
      (PolyTM.comp (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq) PolyTM.bnot)
      PolyTM.band
  have hMagBits : PolyTM (encProd encBool encNat) _root_.id (fun p => encNat p.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
  have hRaw : PolyTM (encProd encBool encNat) _root_.id
      (fun p => (p.1 && !(p.2 == 0)) :: encNat p.2) :=
    PolyTM.of_eq (fun p => by cases (p.1 && !(p.2 == 0)) <;> rfl)
      (PolyTM.ite hSign (PolyTM.cons_bits true hMagBits) (PolyTM.cons_bits false hMagBits))
  obtain ⟨m⟩ := hRaw
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  have heq : (p.1 && !(p.2 == 0)) :: encNat p.2 = encInt (if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) := by
    rcases p with ⟨s, n⟩
    cases s with
    | false => simp [encInt]
    | true =>
      cases n with
      | zero => simp [encInt]
      | succ m =>
        have hlt : -((m + 1 : ℕ) : ℤ) < 0 := by omega
        simp only [encInt, ↓reduceIte, hlt, decide_true, Int.natAbs_neg, Int.natAbs_natCast]
        rfl
  have hout := m.outputsFun p
  rwa [heq] at hout

lemma PolyTM.intOfNat : PolyTM encNat encInt (fun n => (n : ℤ)) := by
  have h := PolyTM.cons_bits false
    (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun n => ?_⟩⟩
  have heq : false :: encNat n = encInt (n : ℤ) := by simp [encInt]
  have hout := m.outputsFun n
  rwa [heq] at hout

lemma PolyTM.intNeg : PolyTM encInt encInt Neg.neg := by
  have h := PolyTM.comp₂ (PolyTM.comp PolyTM.intIsNeg PolyTM.bnot) PolyTM.intNatAbs PolyTM.intOfSignAbs
  refine PolyTM.of_eq (fun z => ?_) h
  simp only [Function.comp_apply]
  by_cases hz : z < 0
  · simp [hz]; omega
  · simp [hz]; omega

lemma PolyTM.intAdd : PolyTM (encProd encInt encInt) encInt (fun p => p.1 + p.2) := by
  have hs1 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 < 0)) :=
    PolyTM.comp PolyTM.fst PolyTM.intIsNeg
  have hs2 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.2 < 0)) :=
    PolyTM.comp PolyTM.snd PolyTM.intIsNeg
  have ha1 : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs) :=
    PolyTM.comp PolyTM.fst PolyTM.intNatAbs
  have ha2 : PolyTM (encProd encInt encInt) encNat (fun p => p.2.natAbs) :=
    PolyTM.comp PolyTM.snd PolyTM.intNatAbs
  have hSame : PolyTM (encProd encInt encInt) encInt
      (fun p => if decide (p.1 < 0) then -((p.1.natAbs + p.2.natAbs : ℕ) : ℤ)
                else ((p.1.natAbs + p.2.natAbs : ℕ) : ℤ)) :=
    PolyTM.comp₂ hs1 (PolyTM.comp₂ ha1 ha2 PolyTM.natAdd) PolyTM.intOfSignAbs
  have hDiff : PolyTM (encProd encInt encInt) encInt
      (fun p => if decide (p.1.natAbs < p.2.natAbs) then
          (if decide (p.2 < 0) then -((p.2.natAbs - p.1.natAbs : ℕ) : ℤ)
           else ((p.2.natAbs - p.1.natAbs : ℕ) : ℤ))
        else
          (if decide (p.1 < 0) then -((p.1.natAbs - p.2.natAbs : ℕ) : ℤ)
           else ((p.1.natAbs - p.2.natAbs : ℕ) : ℤ))) :=
    PolyTM.ite (PolyTM.comp₂ ha1 ha2 PolyTM.natBlt)
      (PolyTM.comp₂ hs2 (PolyTM.comp₂ ha2 ha1 PolyTM.natSub) PolyTM.intOfSignAbs)
      (PolyTM.comp₂ hs1 (PolyTM.comp₂ ha1 ha2 PolyTM.natSub) PolyTM.intOfSignAbs)
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite (PolyTM.comp₂ hs1 hs2 PolyTM.beqBool) hSame hDiff)
  rcases p with ⟨x, y⟩
  dsimp only
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hxa : (x.natAbs : ℤ) = -x := by omega
    have hya : (y.natAbs : ℤ) = -y := by omega
    simp only [hx, hy, decide_true, beq_self_eq_true, ↓reduceIte, Nat.cast_add, hxa, hya]; ring
  · have hxa : (x.natAbs : ℤ) = -x := by omega
    have hya : (y.natAbs : ℤ) = y := by omega
    have htf : (true == false) = false := rfl
    simp only [hx, hy, decide_true, decide_false, htf, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : x.natAbs < y.natAbs
    · simp only [hlt, decide_true, ↓reduceIte]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hxa : (x.natAbs : ℤ) = x := by omega
    have hya : (y.natAbs : ℤ) = -y := by omega
    have hft : (false == true) = false := rfl
    simp only [hx, hy, decide_false, decide_true, hft, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : x.natAbs < y.natAbs
    · simp only [hlt, decide_true, ↓reduceIte]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hxa : (x.natAbs : ℤ) = x := by omega
    have hya : (y.natAbs : ℤ) = y := by omega
    simp only [hx, hy, decide_false, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, hxa, hya]

lemma PolyTM.intSub : PolyTM (encProd encInt encInt) encInt (fun p => p.1 - p.2) :=
  PolyTM.of_eq (fun p => by simp [sub_eq_add_neg])
    (PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd PolyTM.intNeg) PolyTM.intAdd)

lemma PolyTM.intMul : PolyTM (encProd encInt encInt) encInt (fun p => p.1 * p.2) := by
  have hs1 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 < 0)) :=
    PolyTM.comp PolyTM.fst PolyTM.intIsNeg
  have hs2 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.2 < 0)) :=
    PolyTM.comp PolyTM.snd PolyTM.intIsNeg
  have ha1 : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs) :=
    PolyTM.comp PolyTM.fst PolyTM.intNatAbs
  have ha2 : PolyTM (encProd encInt encInt) encNat (fun p => p.2.natAbs) :=
    PolyTM.comp PolyTM.snd PolyTM.intNatAbs
  have h := PolyTM.comp₂ (PolyTM.comp₂ hs1 hs2 PolyTM.bxor)
    (PolyTM.comp₂ ha1 ha2 PolyTM.natMul) PolyTM.intOfSignAbs
  refine PolyTM.of_eq (fun p => ?_) h
  rcases p with ⟨x, y⟩
  dsimp only
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hx' : x = -(x.natAbs : ℤ) := by omega
    have hy' : y = -(y.natAbs : ℤ) := by omega
    simp only [hx, hy, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
    conv_rhs => rw [hx', hy']
    ring
  · have hx' : x = -(x.natAbs : ℤ) := by omega
    have hy' : y = (y.natAbs : ℤ) := by omega
    simp only [hx, hy, decide_true, decide_false, Bool.xor_false, ↓reduceIte, Nat.cast_mul]
    conv_rhs => rw [hx', hy']
    ring
  · have hx' : x = (x.natAbs : ℤ) := by omega
    have hy' : y = -(y.natAbs : ℤ) := by omega
    simp only [hx, hy, decide_false, decide_true, Bool.false_xor, ↓reduceIte, Nat.cast_mul]
    conv_rhs => rw [hx', hy']
    ring
  · have hx' : x = (x.natAbs : ℤ) := by omega
    have hy' : y = (y.natAbs : ℤ) := by omega
    simp only [hx, hy, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
    conv_rhs => rw [hx', hy']

private lemma int_ediv_emod_unique {a b q r : ℤ} (hb : b ≠ 0)
    (h1 : b * q + r = a) (h2 : 0 ≤ r) (h3 : r < (b.natAbs : ℤ)) :
    a.ediv b = q ∧ a.emod b = r := by
  have hdiv : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
  have hnn : 0 ≤ a.emod b := Int.emod_nonneg a hb
  have hlt : a.emod b < (b.natAbs : ℤ) := Int.emod_lt a hb
  have habs_b : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
  have hdiff : b * (a.ediv b - q) = r - a.emod b := by linarith
  have hq : a.ediv b = q := by
    by_contra hne
    have hge1 : 1 ≤ |a.ediv b - q| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hmul : |b| ≤ |b| * |a.ediv b - q| := le_mul_of_one_le_right (abs_nonneg b) hge1
    rw [← abs_mul, hdiff] at hmul
    have habs : |r - a.emod b| < |b| := by
      rw [abs_lt, habs_b]; constructor <;> linarith
    linarith
  exact ⟨hq, by rw [hq] at hdiv; linarith⟩

lemma PolyTM.intEdiv : PolyTM (encProd encInt encInt) encInt (fun p => p.1.ediv p.2) := by
  have hs1 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 < 0)) :=
    PolyTM.comp PolyTM.fst PolyTM.intIsNeg
  have hs2 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.2 < 0)) :=
    PolyTM.comp PolyTM.snd PolyTM.intIsNeg
  have ha1 : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs) :=
    PolyTM.comp PolyTM.fst PolyTM.intNatAbs
  have ha2 : PolyTM (encProd encInt encInt) encNat (fun p => p.2.natAbs) :=
    PolyTM.comp PolyTM.snd PolyTM.intNatAbs
  have hq : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs / p.2.natAbs) :=
    PolyTM.comp₂ ha1 ha2 PolyTM.natDiv
  have hr : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs % p.2.natAbs) :=
    PolyTM.comp₂ ha1 ha2 PolyTM.natMod
  have hb0 : PolyTM (encProd encInt encInt) encBool (fun p => p.2.natAbs == 0) :=
    PolyTM.comp₂ ha2 (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hr0 : PolyTM (encProd encInt encInt) encBool (fun p => (p.1.natAbs % p.2.natAbs) == 0) :=
    PolyTM.comp₂ hr (PolyTM.const _ encNat 0) PolyTM.natBeq
  have hMag : PolyTM (encProd encInt encInt) encNat
      (fun p => if decide (p.1 < 0) && !((p.1.natAbs % p.2.natAbs) == 0)
        then p.1.natAbs / p.2.natAbs + 1 else p.1.natAbs / p.2.natAbs) :=
    PolyTM.ite (PolyTM.comp₂ hs1 (PolyTM.comp hr0 PolyTM.bnot) PolyTM.band)
      (PolyTM.comp hq PolyTM.natSucc) hq
  have hNonzero := PolyTM.comp₂ (PolyTM.comp₂ hs1 hs2 PolyTM.bxor) hMag PolyTM.intOfSignAbs
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hb0 (PolyTM.const _ encInt 0) hNonzero)
  rcases p with ⟨a, b⟩
  dsimp only
  by_cases hbz : b = 0
  · subst hbz; simp; exact (Int.ediv_zero a).symm
  · set na := a.natAbs
    set nb := b.natAbs
    have hbnz : nb ≠ 0 := Int.natAbs_ne_zero.mpr hbz
    have hbpos : 0 < nb := Nat.pos_of_ne_zero hbnz
    have hdm : nb * (na / nb) + na % nb = na := Nat.div_add_mod na nb
    have hdmZ : (nb : ℤ) * ((na / nb : ℕ) : ℤ) + ((na % nb : ℕ) : ℤ) = (na : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hdm]
    have hmlt : na % nb < nb := Nat.mod_lt na hbpos
    simp only [beq_iff_eq, hbnz, ↓reduceIte]
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · have ha' : a = -(na : ℤ) := by omega
      have hb' : b = -(nb : ℤ) := by omega
      by_cases hrm : na % nb = 0
      · simp only [ha, hb, hrm, decide_true, beq_self_eq_true, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
        rw [hrm, Nat.cast_zero, add_zero] at hdmZ
        exact (int_ediv_emod_unique hbz (r := 0) (by rw [ha', hb']; linarith)
          le_rfl (by omega)).1.symm
      · have hrmb : (na % nb == 0) = false := beq_eq_false_iff_ne.mpr hrm
        simp only [ha, hb, hrmb, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte,
          Bool.xor_self, Bool.false_eq_true]
        exact (int_ediv_emod_unique hbz (r := ((nb - na % nb : ℕ) : ℤ))
          (by
            have hle : na % nb ≤ nb := le_of_lt hmlt
            rw [ha', hb']; push_cast [hle]; linarith)
          (Nat.cast_nonneg _) (by omega)).1.symm
    · have ha' : a = -(na : ℤ) := by omega
      have hb' : b = (nb : ℤ) := by omega
      by_cases hrm : na % nb = 0
      · simp only [ha, hb, hrm, decide_true, decide_false, beq_self_eq_true, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        rw [hrm, Nat.cast_zero, add_zero] at hdmZ
        exact (int_ediv_emod_unique hbz (r := 0) (by rw [ha', hb']; linarith)
          le_rfl (by omega)).1.symm
      · have hrmb : (na % nb == 0) = false := beq_eq_false_iff_ne.mpr hrm
        simp only [ha, hb, hrmb, decide_true, decide_false, Bool.not_false, Bool.and_self,
          ↓reduceIte, Bool.xor_false]
        exact (int_ediv_emod_unique hbz (r := ((nb - na % nb : ℕ) : ℤ))
          (by
            have hle : na % nb ≤ nb := le_of_lt hmlt
            rw [ha', hb']; push_cast [hle]; linarith)
          (Nat.cast_nonneg _) (by omega)).1.symm
    · have ha' : a = (na : ℤ) := by omega
      have hb' : b = -(nb : ℤ) := by omega
      simp only [ha, hb, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.false_xor]
      exact (int_ediv_emod_unique hbz (r := ((na % nb : ℕ) : ℤ))
        (by rw [ha', hb']; linarith) (Nat.cast_nonneg _) (by omega)).1.symm
    · have ha' : a = (na : ℤ) := by omega
      have hb' : b = (nb : ℤ) := by omega
      simp only [ha, hb, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
      exact (int_ediv_emod_unique hbz (r := ((na % nb : ℕ) : ℤ))
        (by rw [ha', hb']; linarith) (Nat.cast_nonneg _) (by omega)).1.symm

lemma PolyTM.intEmod : PolyTM (encProd encInt encInt) encInt (fun p => p.1.emod p.2) := by
  have h := PolyTM.comp₂ PolyTM.fst
    (PolyTM.comp₂ PolyTM.snd PolyTM.intEdiv PolyTM.intMul) PolyTM.intSub
  refine PolyTM.of_eq (fun p => ?_) h
  have hdm : p.2 * p.1.ediv p.2 + p.1.emod p.2 = p.1 := Int.mul_ediv_add_emod p.1 p.2
  change p.1 - p.2 * p.1.ediv p.2 = p.1.emod p.2
  linarith

lemma PolyTM.intBlt : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 < p.2)) := by
  have hs1 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 < 0)) :=
    PolyTM.comp PolyTM.fst PolyTM.intIsNeg
  have hs2 : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.2 < 0)) :=
    PolyTM.comp PolyTM.snd PolyTM.intIsNeg
  have ha1 : PolyTM (encProd encInt encInt) encNat (fun p => p.1.natAbs) :=
    PolyTM.comp PolyTM.fst PolyTM.intNatAbs
  have ha2 : PolyTM (encProd encInt encInt) encNat (fun p => p.2.natAbs) :=
    PolyTM.comp PolyTM.snd PolyTM.intNatAbs
  have h := PolyTM.ite hs1
    (PolyTM.ite hs2 (PolyTM.comp₂ ha2 ha1 PolyTM.natBlt) (PolyTM.const _ encBool true))
    (PolyTM.ite hs2 (PolyTM.const _ encBool false) (PolyTM.comp₂ ha1 ha2 PolyTM.natBlt))
  refine PolyTM.of_eq (fun p => ?_) h
  rcases p with ⟨x, y⟩
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega

lemma PolyTM.intBle : PolyTM (encProd encInt encInt) encBool (fun p => decide (p.1 ≤ p.2)) :=
  PolyTM.of_eq (fun p => by
    rcases p with ⟨a, b⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    by_cases h : a ≤ b
    · have hnot : ¬ b < a := by omega
      simp [h, hnot]
    · have hlt : b < a := by omega
      simp [h, hlt])
    (PolyTM.comp (PolyTM.comp PolyTM.swap PolyTM.intBlt) PolyTM.bnot)

lemma PolyTM.intBeq : PolyTM (encProd encInt encInt) encBool (fun p => p.1 == p.2) :=
  PolyTM.of_eq (fun p => by
    rcases p with ⟨a, b⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    by_cases h : a = b
    · subst h; simp
    · by_cases h1 : a ≤ b
      · have h2 : ¬ b ≤ a := by omega
        simp [h, h1, h2]
      · simp [h, h1])
    (PolyTM.comp₂ PolyTM.intBle (PolyTM.comp PolyTM.swap PolyTM.intBle) PolyTM.band)

/-! ## Section 4: `ℚ` Arithmetic (on `encRat`) -/

private lemma PolyTM.ratNum : PolyTM encRat encInt Rat.num := by
  have h := splitEncInt.fst_concat (eb := encNat)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun q => ?_⟩⟩
  exact m.outputsFun (q.num, q.den)

private lemma PolyTM.ratDen : PolyTM encRat encNat Rat.den := by
  have h := splitEncInt.snd_concat (eb := encNat)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun q => ?_⟩⟩
  exact m.outputsFun (q.num, q.den)

lemma PolyTM.ratOfInt : PolyTM encInt encRat (fun z => (z : ℚ)) := by
  have h := PolyTM.concat (PolyTM.id encInt) (PolyTM.const encInt encNat 1)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun z => ?_⟩⟩
  have heq : encInt z ++ encNat 1 = encRat (z : ℚ) := by simp [encRat]
  have hout := m.outputsFun z
  dsimp only [_root_.id] at hout
  rwa [heq] at hout

lemma PolyTM.mkRat : PolyTM (encProd encInt encNat) encRat (fun p => _root_.mkRat p.1 p.2) := by
  have hnum : PolyTM (encProd encInt encNat) encInt Prod.fst := PolyTM.fst
  have hden : PolyTM (encProd encInt encNat) encNat Prod.snd := PolyTM.snd
  have hg : PolyTM (encProd encInt encNat) encNat (fun p => Nat.gcd p.1.natAbs p.2) :=
    PolyTM.comp₂ (PolyTM.comp hnum PolyTM.intNatAbs) hden PolyTM.natGcd
  have hnum' : PolyTM (encProd encInt encNat) encInt
      (fun p => p.1.ediv (Nat.gcd p.1.natAbs p.2 : ℤ)) :=
    PolyTM.comp₂ hnum (PolyTM.comp hg PolyTM.intOfNat) PolyTM.intEdiv
  have hden' : PolyTM (encProd encInt encNat) encNat
      (fun p => p.2 / Nat.gcd p.1.natAbs p.2) :=
    PolyTM.comp₂ hden hg PolyTM.natDiv
  have hNorm : PolyTM (encProd encInt encNat) (fun q : ℤ × ℕ => encInt q.1 ++ encNat q.2)
      (fun p => if p.2 == 0 then (0, 1) else (p.1.ediv (Nat.gcd p.1.natAbs p.2 : ℤ), p.2 / Nat.gcd p.1.natAbs p.2)) :=
    PolyTM.ite (PolyTM.comp₂ hden (PolyTM.const _ encNat 0) PolyTM.natBeq)
      (PolyTM.const _ (fun q : ℤ × ℕ => encInt q.1 ++ encNat q.2) (0, 1))
      (PolyTM.concat hnum' hden')
  obtain ⟨m⟩ := hNorm
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  have heq : encInt (if p.2 == 0 then (0, 1) else (p.1.ediv (Nat.gcd p.1.natAbs p.2 : ℤ), p.2 / Nat.gcd p.1.natAbs p.2)).1 ++
      encNat (if p.2 == 0 then (0, 1) else (p.1.ediv (Nat.gcd p.1.natAbs p.2 : ℤ), p.2 / Nat.gcd p.1.natAbs p.2)).2 =
      encRat (_root_.mkRat p.1 p.2) := by
    rcases p with ⟨n, d⟩
    by_cases hd : d = 0
    · subst hd; simp [encRat]
    · simp only [beq_iff_eq, hd, ↓reduceIte, encRat]
      set g := Nat.gcd n.natAbs d
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs (Nat.pos_of_ne_zero hd)
      have hgd_dvd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
      have hgn_dvd : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
      have hgn_int : (g : ℤ) ∣ n := Int.natCast_dvd.mpr hgn_dvd
      have hden_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hgd_dvd) hg_pos
      have hdiv_mul : n.ediv (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hgn_int
      have hnatAbs_div : (n.ediv (g : ℤ)).natAbs = n.natAbs / g := by
        have h1 := congrArg Int.natAbs hdiv_mul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact Nat.eq_of_mul_eq_mul_right hg_pos (by rw [h1, Nat.div_mul_cancel hgn_dvd])
      have hcop : Nat.Coprime (n.ediv (g : ℤ)).natAbs (d / g) := by
        rw [hnatAbs_div]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      let q : ℚ := ⟨n.ediv (g : ℤ), d / g, Nat.ne_of_gt hden_pos, hcop⟩
      have hq_eq : q = _root_.mkRat n d := by
        rw [Rat.mkRat_eq_div]
        have hq_div : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        rw [← hq_div]
        have hgnz : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
        have hdd : (d : ℚ) = ((d / g : ℕ) : ℚ) * (g : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hgd_dvd).symm
        have hnn : (n : ℚ) = (n.ediv (g : ℤ) : ℚ) * (g : ℚ) := by
          exact_mod_cast hdiv_mul.symm
        change (n.ediv (g : ℤ) : ℚ) / ((d / g : ℕ) : ℚ) = (n : ℚ) / (d : ℚ)
        rw [hnn, hdd, mul_div_mul_right _ _ hgnz]
      rw [← hq_eq]
  have hout := m.outputsFun p
  rwa [heq] at hout

lemma PolyTM.ratNeg : PolyTM encRat encRat Neg.neg := by
  have h := PolyTM.concat (PolyTM.comp PolyTM.ratNum PolyTM.intNeg) PolyTM.ratDen
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun q => ?_⟩⟩
  have heq : encInt (-q.num) ++ encNat q.den = encRat (-q) := by simp [encRat]
  have hout := m.outputsFun q
  dsimp only [Function.comp_apply] at hout
  rwa [heq] at hout

lemma PolyTM.ratAdd : PolyTM (encProd encRat encRat) encRat (fun p => p.1 + p.2) := by
  have hn1 : PolyTM (encProd encRat encRat) encInt (fun p => p.1.num) := PolyTM.comp PolyTM.fst PolyTM.ratNum
  have hd1 : PolyTM (encProd encRat encRat) encNat (fun p => p.1.den) := PolyTM.comp PolyTM.fst PolyTM.ratDen
  have hn2 : PolyTM (encProd encRat encRat) encInt (fun p => p.2.num) := PolyTM.comp PolyTM.snd PolyTM.ratNum
  have hd2 : PolyTM (encProd encRat encRat) encNat (fun p => p.2.den) := PolyTM.comp PolyTM.snd PolyTM.ratDen
  have hnum := PolyTM.comp₂
    (PolyTM.comp₂ hn1 (PolyTM.comp hd2 PolyTM.intOfNat) PolyTM.intMul)
    (PolyTM.comp₂ hn2 (PolyTM.comp hd1 PolyTM.intOfNat) PolyTM.intMul) PolyTM.intAdd
  have hden := PolyTM.comp₂ hd1 hd2 PolyTM.natMul
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp₂ hnum hden PolyTM.mkRat)
  rcases p with ⟨x, y⟩
  dsimp only [Function.comp_apply]
  rw [Rat.mkRat_eq_div]
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  push_cast
  conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  field_simp [hdx, hdy]

lemma PolyTM.ratSub : PolyTM (encProd encRat encRat) encRat (fun p => p.1 - p.2) :=
  PolyTM.of_eq (fun p => by simp [sub_eq_add_neg])
    (PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd PolyTM.ratNeg) PolyTM.ratAdd)

lemma PolyTM.ratMul : PolyTM (encProd encRat encRat) encRat (fun p => p.1 * p.2) := by
  have hn1 : PolyTM (encProd encRat encRat) encInt (fun p => p.1.num) := PolyTM.comp PolyTM.fst PolyTM.ratNum
  have hd1 : PolyTM (encProd encRat encRat) encNat (fun p => p.1.den) := PolyTM.comp PolyTM.fst PolyTM.ratDen
  have hn2 : PolyTM (encProd encRat encRat) encInt (fun p => p.2.num) := PolyTM.comp PolyTM.snd PolyTM.ratNum
  have hd2 : PolyTM (encProd encRat encRat) encNat (fun p => p.2.den) := PolyTM.comp PolyTM.snd PolyTM.ratDen
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.comp₂ (PolyTM.comp₂ hn1 hn2 PolyTM.intMul) (PolyTM.comp₂ hd1 hd2 PolyTM.natMul) PolyTM.mkRat)
  rcases p with ⟨x, y⟩
  dsimp only [Function.comp_apply]
  rw [Rat.mkRat_eq_div]
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  push_cast
  conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  field_simp [hdx, hdy]

lemma PolyTM.ratDiv : PolyTM (encProd encRat encRat) encRat (fun p => p.1 / p.2) := by
  have hn1 : PolyTM (encProd encRat encRat) encInt (fun p => p.1.num) := PolyTM.comp PolyTM.fst PolyTM.ratNum
  have hd1 : PolyTM (encProd encRat encRat) encNat (fun p => p.1.den) := PolyTM.comp PolyTM.fst PolyTM.ratDen
  have hn2 : PolyTM (encProd encRat encRat) encInt (fun p => p.2.num) := PolyTM.comp PolyTM.snd PolyTM.ratNum
  have hd2 : PolyTM (encProd encRat encRat) encNat (fun p => p.2.den) := PolyTM.comp PolyTM.snd PolyTM.ratDen
  have hnumRaw := PolyTM.comp₂ hn1 (PolyTM.comp hd2 PolyTM.intOfNat) PolyTM.intMul
  have hden := PolyTM.comp₂ hd1 (PolyTM.comp hn2 PolyTM.intNatAbs) PolyTM.natMul
  have hnum := PolyTM.ite (PolyTM.comp hn2 PolyTM.intIsNeg)
    (PolyTM.comp hnumRaw PolyTM.intNeg) hnumRaw
  have hRes := PolyTM.ite (PolyTM.comp₂ hn2 (PolyTM.const _ encInt 0) PolyTM.intBeq)
    (PolyTM.const _ encRat 0) (PolyTM.comp₂ hnum hden PolyTM.mkRat)
  refine PolyTM.of_eq (fun p => ?_) hRes
  rcases p with ⟨x, y⟩
  dsimp only [Function.comp_apply]
  by_cases hy0 : y.num = 0
  · have hyz : y = 0 := Rat.num_eq_zero.mp hy0
    simp [hyz]
  · simp only [beq_iff_eq, hy0, ↓reduceIte]
    rw [Rat.mkRat_eq_div]
    have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hny : (y.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    by_cases hneg : y.num < 0
    · have hyabsZ : (y.num.natAbs : ℤ) = -y.num := by omega
      have hyabs : (y.num.natAbs : ℚ) = -(y.num : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ), hyabsZ, Int.cast_neg]
      simp only [hneg, decide_true, ↓reduceIte]
      push_cast
      rw [hyabs]
      conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      field_simp [hdx, hdy, hny]
    · have hyabsZ : (y.num.natAbs : ℤ) = y.num := by omega
      have hyabs : (y.num.natAbs : ℚ) = (y.num : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ), hyabsZ]
      simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [hyabs]
      conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      field_simp [hdx, hdy, hny]

lemma PolyTM.ratBeq : PolyTM (encProd encRat encRat) encBool (fun p => p.1 == p.2) := by
  have hn := PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.ratNum)
    (PolyTM.comp PolyTM.snd PolyTM.ratNum) PolyTM.intBeq
  have hd := PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.ratDen)
    (PolyTM.comp PolyTM.snd PolyTM.ratDen) PolyTM.natBeq
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp₂ hn hd PolyTM.band)
  rcases p with ⟨x, y⟩
  dsimp only [Function.comp_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : x.num ≠ y.num ∨ x.den ≠ y.den := by
      by_contra hall; push Not at hall
      exact h (Rat.ext hall.1 hall.2)
    rcases hne with h1 | h2
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h1]; rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]; simp

lemma PolyTM.ratBle : PolyTM (encProd encRat encRat) encBool (fun p => decide (p.1 ≤ p.2)) := by
  have lhs := PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.ratNum)
    (PolyTM.comp (PolyTM.comp PolyTM.snd PolyTM.ratDen) PolyTM.intOfNat) PolyTM.intMul
  have rhs := PolyTM.comp₂ (PolyTM.comp PolyTM.snd PolyTM.ratNum)
    (PolyTM.comp (PolyTM.comp PolyTM.fst PolyTM.ratDen) PolyTM.intOfNat) PolyTM.intMul
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp₂ lhs rhs PolyTM.intBle)
  rcases p with ⟨x, y⟩
  have hiff : x ≤ y ↔ x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ) := Rat.le_iff_sub_nonneg _ _ |>.trans (by
    rw [sub_nonneg]
    have hdx : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
    have hdy : (0 : ℚ) < (y.den : ℚ) := Nat.cast_pos.mpr y.den_pos
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    rw [div_le_div_iff₀ hdx hdy]
    exact_mod_cast Iff.rfl)
  by_cases h : x ≤ y
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-! ## Section 5: `GaussianInt` & `GaussianRat` Arithmetic -/

private lemma PolyTM.gIntRe : PolyTM encGaussianInt encInt GaussianInt.re := by
  have h := splitEncInt.fst_concat (eb := encInt)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun g => ?_⟩⟩
  exact m.outputsFun (g.re, g.im)

private lemma PolyTM.gIntIm : PolyTM encGaussianInt encInt GaussianInt.im := by
  have h := splitEncInt.snd_concat (eb := encInt)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun g => ?_⟩⟩
  exact m.outputsFun (g.re, g.im)

private lemma PolyTM.gIntMk :
    PolyTM (encProd encInt encInt) encGaussianInt (fun p => GaussianInt.mk p.1 p.2) := by
  have h := PolyTM.concat (PolyTM.fst (eb := encInt) (ec := encInt))
    (PolyTM.snd (eb := encInt) (ec := encInt))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  exact m.outputsFun p

lemma PolyTM.gIntAdd :
    PolyTM (encProd encGaussianInt encGaussianInt) encGaussianInt (fun p => p.1 + p.2) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gIntRe) (PolyTM.comp PolyTM.snd PolyTM.gIntRe) PolyTM.intAdd)
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gIntIm) (PolyTM.comp PolyTM.snd PolyTM.gIntIm) PolyTM.intAdd)
    PolyTM.gIntMk

lemma PolyTM.gIntSub :
    PolyTM (encProd encGaussianInt encGaussianInt) encGaussianInt (fun p => p.1 - p.2) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gIntRe) (PolyTM.comp PolyTM.snd PolyTM.gIntRe) PolyTM.intSub)
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gIntIm) (PolyTM.comp PolyTM.snd PolyTM.gIntIm) PolyTM.intSub)
    PolyTM.gIntMk

lemma PolyTM.gIntMul :
    PolyTM (encProd encGaussianInt encGaussianInt) encGaussianInt (fun p => p.1 * p.2) := by
  have r1 := PolyTM.comp (PolyTM.fst (eb := encGaussianInt) (ec := encGaussianInt)) PolyTM.gIntRe
  have i1 := PolyTM.comp (PolyTM.fst (eb := encGaussianInt) (ec := encGaussianInt)) PolyTM.gIntIm
  have r2 := PolyTM.comp (PolyTM.snd (eb := encGaussianInt) (ec := encGaussianInt)) PolyTM.gIntRe
  have i2 := PolyTM.comp (PolyTM.snd (eb := encGaussianInt) (ec := encGaussianInt)) PolyTM.gIntIm
  exact PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ r1 r2 PolyTM.intMul) (PolyTM.comp₂ i1 i2 PolyTM.intMul) PolyTM.intSub)
    (PolyTM.comp₂ (PolyTM.comp₂ r1 i2 PolyTM.intMul) (PolyTM.comp₂ i1 r2 PolyTM.intMul) PolyTM.intAdd)
    PolyTM.gIntMk

lemma PolyTM.gIntConj : PolyTM encGaussianInt encGaussianInt GaussianInt.conj :=
  PolyTM.comp₂ PolyTM.gIntRe (PolyTM.comp PolyTM.gIntIm PolyTM.intNeg) PolyTM.gIntMk

lemma PolyTM.gIntNormSq : PolyTM encGaussianInt encNat GaussianInt.normSq := by
  have hr := PolyTM.comp PolyTM.gIntRe PolyTM.intNatAbs
  have hi := PolyTM.comp PolyTM.gIntIm PolyTM.intNatAbs
  refine PolyTM.of_eq (fun g => by simp [GaussianInt.normSq, sq])
    (PolyTM.comp₂ (PolyTM.comp₂ hr hr PolyTM.natMul) (PolyTM.comp₂ hi hi PolyTM.natMul) PolyTM.natAdd)

private lemma PolyTM.gRatRe : PolyTM encGaussianRat encRat GaussianRat.re := by
  have h := splitEncRat.fst_concat (eb := encRat)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun g => ?_⟩⟩
  exact m.outputsFun (g.re, g.im)

private lemma PolyTM.gRatIm : PolyTM encGaussianRat encRat GaussianRat.im := by
  have h := splitEncRat.snd_concat (eb := encRat)
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun g => ?_⟩⟩
  exact m.outputsFun (g.re, g.im)

private lemma PolyTM.gRatMk :
    PolyTM (encProd encRat encRat) encGaussianRat (fun p => GaussianRat.mk p.1 p.2) := by
  have h := PolyTM.concat (PolyTM.fst (eb := encRat) (ec := encRat))
    (PolyTM.snd (eb := encRat) (ec := encRat))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  exact m.outputsFun p

lemma PolyTM.gRatAdd :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat (fun p => p.1 + p.2) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gRatRe) (PolyTM.comp PolyTM.snd PolyTM.gRatRe) PolyTM.ratAdd)
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gRatIm) (PolyTM.comp PolyTM.snd PolyTM.gRatIm) PolyTM.ratAdd)
    PolyTM.gRatMk

lemma PolyTM.gRatSub :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat (fun p => p.1 - p.2) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gRatRe) (PolyTM.comp PolyTM.snd PolyTM.gRatRe) PolyTM.ratSub)
    (PolyTM.comp₂ (PolyTM.comp PolyTM.fst PolyTM.gRatIm) (PolyTM.comp PolyTM.snd PolyTM.gRatIm) PolyTM.ratSub)
    PolyTM.gRatMk

lemma PolyTM.gRatMul :
    PolyTM (encProd encGaussianRat encGaussianRat) encGaussianRat (fun p => p.1 * p.2) := by
  have r1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) PolyTM.gRatRe
  have i1 := PolyTM.comp (PolyTM.fst (eb := encGaussianRat) (ec := encGaussianRat)) PolyTM.gRatIm
  have r2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) PolyTM.gRatRe
  have i2 := PolyTM.comp (PolyTM.snd (eb := encGaussianRat) (ec := encGaussianRat)) PolyTM.gRatIm
  exact PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ r1 r2 PolyTM.ratMul) (PolyTM.comp₂ i1 i2 PolyTM.ratMul) PolyTM.ratSub)
    (PolyTM.comp₂ (PolyTM.comp₂ r1 i2 PolyTM.ratMul) (PolyTM.comp₂ i1 r2 PolyTM.ratMul) PolyTM.ratAdd)
    PolyTM.gRatMk

lemma PolyTM.gRatConj : PolyTM encGaussianRat encGaussianRat GaussianRat.conj :=
  PolyTM.comp₂ PolyTM.gRatRe (PolyTM.comp PolyTM.gRatIm PolyTM.ratNeg) PolyTM.gRatMk

lemma PolyTM.gRatNormSq : PolyTM encGaussianRat encRat GaussianRat.normSq :=
  PolyTM.of_eq (fun g => by simp [GaussianRat.normSq, sq])
    (PolyTM.comp₂
      (PolyTM.comp₂ PolyTM.gRatRe PolyTM.gRatRe PolyTM.ratMul)
      (PolyTM.comp₂ PolyTM.gRatIm PolyTM.gRatIm PolyTM.ratMul) PolyTM.ratAdd)

lemma PolyTM.gRatCayley : PolyTM encRat encGaussianRat GaussianRat.cayley := by
  have hs2 : PolyTM encRat encRat (fun s => s * s) :=
    PolyTM.comp₂ (PolyTM.id encRat) (PolyTM.id encRat) PolyTM.ratMul
  have hden : PolyTM encRat encRat (fun s => 1 + s * s) :=
    PolyTM.comp₂ (PolyTM.const encRat encRat 1) hs2 PolyTM.ratAdd
  have hre : PolyTM encRat encRat (fun s => (1 - s * s) / (1 + s * s)) :=
    PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const encRat encRat 1) hs2 PolyTM.ratSub) hden PolyTM.ratDiv
  have him : PolyTM encRat encRat (fun s => (2 * s) / (1 + s * s)) :=
    PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const encRat encRat 2) (PolyTM.id encRat) PolyTM.ratMul) hden PolyTM.ratDiv
  refine PolyTM.of_eq (fun s => ?_) (PolyTM.comp₂ hre him PolyTM.gRatMk)
  simp [GaussianRat.cayley, sq]

/-! ## Section 6: `List` Combinators (on `encList encA`) -/

private lemma encList_append_eq {α : Type} (encA : α → List Bool) (l₁ l₂ : List α) :
    encList encA (l₁ ++ l₂) = (encList encA l₁).reverse.tail.reverse ++ encList encA l₂ := by
  induction l₁ with
  | nil => simp [encList]
  | cons a t ih =>
    have ht_ne : (encList encA t) ≠ [] := by
      cases t <;> simp [encList]
    have hrev : (true :: (encA a ++ encList encA t)).reverse.tail.reverse =
        true :: (encA a ++ (encList encA t).reverse.tail.reverse) := by
      have hne : (encList encA t).reverse ≠ [] := by simpa using ht_ne
      cases htr : (encList encA t).reverse with
      | nil => exact absurd htr hne
      | cons x xs =>
        simp [List.reverse_cons, List.reverse_append, htr, List.append_assoc]
    simp only [List.cons_append, encList, hrev, ih, List.append_assoc]

private lemma encList_length_append {α : Type} (encA : α → List Bool) (l₁ l₂ : List α) :
    (encList encA (l₁ ++ l₂)).length + 1 = (encList encA l₁).length + (encList encA l₂).length := by
  induction l₁ with
  | nil => simp [encList]; omega
  | cons a t ih => simp only [List.cons_append, encList, List.length_cons, List.length_append]; omega

private lemma encList_length_reverse {α : Type} (encA : α → List Bool) (l : List α) :
    (encList encA l.reverse).length = (encList encA l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := encList_length_append encA t.reverse [a]
    simp only [List.reverse_cons, encList, List.length_cons, List.length_append, List.length_nil] at h ⊢
    omega

private lemma encList_length_tail_le {α : Type} (encA : α → List Bool) (l : List α) :
    (encList encA l.tail).length ≤ (encList encA l).length := by
  cases l with
  | nil => simp
  | cons a t => simp [encList]; omega

private lemma encList_length_drop_le {α : Type} (encA : α → List Bool) (l : List α) (k : ℕ) :
    (encList encA (l.drop k)).length ≤ (encList encA l).length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.drop_succ_cons]
      exact le_trans (ih t) (by simpa using encList_length_tail_le encA (a :: t))

private lemma encA_length_le_encList {α : Type} (encA : α → List Bool) {a : α} {l : List α}
    (h : a ∈ l) : (encA a).length ≤ (encList encA l).length := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

lemma PolyTM.listNil {α β : Type} (ea : α → List Bool) (encA : β → List Bool) :
    PolyTM ea (encList encA) (fun _ => []) :=
  PolyTM.const ea (encList encA) []

lemma PolyTM.listCons {α : Type} (encA : α → List Bool) :
    PolyTM (encProd encA (encList encA)) (encList encA) (fun p => p.1 :: p.2) := by
  have h := PolyTM.cons_bits true
    (PolyTM.append_bits
      (PolyTM.comp PolyTM.fst (PolyTM.reindex (ea := encA) (eb := _root_.id) (f := encA) (fun _ => rfl)))
      (PolyTM.comp PolyTM.snd (PolyTM.reindex (ea := encList encA) (eb := _root_.id) (f := encList encA) (fun _ => rfl))))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  exact m.outputsFun p

lemma PolyTM.listIsEmpty {α : Type} (encA : α → List Bool) :
    PolyTM (encList encA) encBool List.isEmpty :=
  PolyTM.of_eq (fun l => by cases l <;> simp [encList])
    (PolyTM.comp
      (PolyTM.headD_bits false
        (PolyTM.reindex (ea := encList encA) (eb := _root_.id) (f := encList encA) (fun _ => rfl)))
      PolyTM.bnot)

/-- Uncons a non-empty `List α` encoded by `encList encA` into `(head, tail)`. -/
private lemma PolyTM.listUncons {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (fun x : {l : List α // l.isEmpty = false} => encList encA x.1)
      (encProd encA (encList encA))
      (fun x => match h : x.1 with
        | [] => False.elim (by have h2 := x.2; simp [h] at h2)
        | a :: t => (a, t)) := by
  have htail : PolyTM (fun x : {l : List α // l.isEmpty = false} => encList encA x.1)
      (fun p : α × List α => encA p.1 ++ encList encA p.2)
      (fun x => match h : x.1 with
        | [] => False.elim (by have h2 := x.2; simp [h] at h2)
        | a :: t => (a, t)) := by
    have ht := PolyTM.tail_bits
      (PolyTM.reindex (ea := fun x : {l : List α // l.isEmpty = false} => encList encA x.1)
        (eb := _root_.id) (f := fun x => encList encA x.1) (fun _ => rfl))
    obtain ⟨m⟩ := ht
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    rcases x with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons a t => simpa [encList] using m.outputsFun ⟨a :: t, hl⟩
  exact PolyTM.comp htail (hA.split_concat (eb := encList encA))

lemma PolyTM.listHeadD {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) (d : α) :
    PolyTM (encList encA) encA (fun l => l.headD d) := by
  have ht : PolyTM (fun x : {l : List α // l.isEmpty = true} => encList encA x.1) encA (fun _ => d) :=
    PolyTM.const _ encA d
  have hf : PolyTM (fun x : {l : List α // l.isEmpty = false} => encList encA x.1) encA
      (fun x => x.1.headD d) := by
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.fst_of (PolyTM.listUncons hA))
    rcases x with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons a t => rfl
  exact PolyTM.of_eq (fun l => by cases l <;> rfl)
    (PolyTM.ite_subtype (f := fun _ => d) (g := fun l => l.headD d) (PolyTM.listIsEmpty encA) ht hf)

lemma PolyTM.listTail {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encList encA) (encList encA) List.tail := by
  have ht : PolyTM (fun x : {l : List α // l.isEmpty = true} => encList encA x.1) (encList encA)
      (fun _ => []) := PolyTM.const _ (encList encA) []
  have hf : PolyTM (fun x : {l : List α // l.isEmpty = false} => encList encA x.1) (encList encA)
      (fun x => x.1.tail) := by
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.snd_of (PolyTM.listUncons hA))
    rcases x with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons a t => rfl
  exact PolyTM.of_eq (fun l => by cases l <;> rfl)
    (PolyTM.ite_subtype (f := fun _ => []) (g := List.tail) (PolyTM.listIsEmpty encA) ht hf)

lemma PolyTM.listAppend {α : Type} (encA : α → List Bool) :
    PolyTM (encProd (encList encA) (encList encA)) (encList encA) (fun p => p.1 ++ p.2) := by
  have h1 : PolyTM (encProd (encList encA) (encList encA)) _root_.id
      (fun p => (encList encA p.1).reverse.tail.reverse) :=
    PolyTM.reverse_bits (PolyTM.tail_bits (PolyTM.reverse_bits
      (PolyTM.comp PolyTM.fst
        (PolyTM.reindex (ea := encList encA) (eb := _root_.id) (f := encList encA) (fun _ => rfl)))))
  have h2 : PolyTM (encProd (encList encA) (encList encA)) _root_.id (fun p => encList encA p.2) :=
    PolyTM.comp PolyTM.snd
      (PolyTM.reindex (ea := encList encA) (eb := _root_.id) (f := encList encA) (fun _ => rfl))
  have h := PolyTM.append_bits h1 h2
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  have heq := (encList_append_eq encA p.1 p.2).symm
  have hout := m.outputsFun p
  rwa [heq] at hout

lemma PolyTM.listLen {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encList encA) encNat List.length := by
  let S := List α × ℕ
  let es : S → List Bool := encProd (encList encA) encNat
  let init : List α → S := fun l => (l, 0)
  let step : S → S := fun s => if s.1.isEmpty then s else (s.1.tail, s.2 + 1)
  have hinit : PolyTM (encList encA) es init :=
    PolyTM.pair (PolyTM.id _) (PolyTM.const _ encNat 0)
  have hstep : PolyTM es es step :=
    PolyTM.ite (PolyTM.comp PolyTM.fst (PolyTM.listIsEmpty encA))
      (PolyTM.id es)
      (PolyTM.pair (PolyTM.comp PolyTM.fst (PolyTM.listTail hA))
        (PolyTM.comp PolyTM.snd PolyTM.natSucc))
  have hInv : ∀ (k : ℕ) (l : List α) (acc : ℕ),
      let s := step^[k] (l, acc)
      s.1 = l.drop k ∧ s.2 = acc + min k l.length := by
    intro k
    induction k with
    | zero => intro l acc; simp
    | succ k ih =>
      intro l acc
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have hs : step ([], acc) = ([], acc) := rfl
        rw [hs]; simpa using ih [] acc
      | cons a t =>
        have hs : step (a :: t, acc) = (t, acc + 1) := rfl
        rw [hs]
        obtain ⟨h1, h2⟩ := ih t (acc + 1)
        refine ⟨by simpa using h1, ?_⟩
        rw [h2, List.length_cons, Nat.succ_min_succ]; omega
  have hIter : PolyTM (encList encA) es (fun l => step^[(encList encA l).length] (init l)) := by
    refine PolyTM.iter hinit hstep (PolyTM.encLen (encList encA)) Polynomial.X
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) (fun _ => by simp) (fun l k hk => ?_)
    dsimp only [es, init]
    obtain ⟨h1, h2⟩ := hInv k l 0
    rw [encProd_length, h1, h2]
    have hl1 := encList_length_drop_le encA l k
    have hmin : min k l.length ≤ (encList encA l).length := by
      have := encList_length_ge encA l; omega
    have hl2 : (encNat (0 + min k l.length)).length ≤ 2 * (encList encA l).length + 1 := by
      have hle1 := encNat_length_le (0 + min k l.length)
      have hle3 : ConnLean.natBitLen (0 + min k l.length) ≤ (encList encA l).length := by
        unfold ConnLean.natBitLen
        by_cases hm : min k l.length = 0
        · rw [Nat.zero_add, hm]; have := encList_length_ge encA l; simp; omega
        · have : Nat.log 2 (min k l.length) < min k l.length := Nat.log_lt_self 2 hm
          simp only [Nat.zero_add]; omega
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine PolyTM.of_eq (fun l => ?_) (PolyTM.snd_of hIter)
  obtain ⟨_, h2⟩ := hInv (encList encA l).length l 0
  have hge := encList_length_ge encA l
  rw [h2, Nat.zero_add, Nat.min_eq_right (by omega)]

lemma PolyTM.listReverse {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encList encA) (encList encA) List.reverse := by
  let S := List α × List α
  let es : S → List Bool := encProd (encList encA) (encList encA)
  let init : List α → S := fun l => (l, [])
  let step : S → S := fun s =>
    match s.1 with
    | [] => s
    | a :: t => (t, a :: s.2)
  have hinit : PolyTM (encList encA) es init :=
    PolyTM.pair (PolyTM.id _) (PolyTM.const _ (encList encA) [])
  have hstep : PolyTM es es step := by
    have hc : PolyTM es encBool (fun s => s.1.isEmpty) :=
      PolyTM.comp PolyTM.fst (PolyTM.listIsEmpty encA)
    have ht : PolyTM (fun x : {s : S // s.1.isEmpty = true} => es x.1) es (fun x => x.1) :=
      PolyTM.reindex (fun _ => rfl)
    have hf : PolyTM (fun x : {s : S // s.1.isEmpty = false} => es x.1) es (fun x => step x.1) := by
      have huncons : PolyTM (fun x : {s : S // s.1.isEmpty = false} => es x.1)
          (encProd encA (encList encA))
          (fun x => match h : x.1.1 with
            | [] => False.elim (by have h2 := x.2; simp [h] at h2)
            | a :: t => (a, t)) := by
        have hfst : PolyTM (fun x : {s : S // s.1.isEmpty = false} => es x.1)
            (fun y : {l : List α // l.isEmpty = false} => encList encA y.1)
            (fun x => ⟨x.1.1, x.2⟩) := by
          obtain ⟨m⟩ := PolyTM.restrict (P := fun s : S => s.1.isEmpty = false)
            (PolyTM.fst (eb := encList encA) (ec := encList encA))
          exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
        exact PolyTM.comp hfst (PolyTM.listUncons hA)
      have hres := PolyTM.pair (PolyTM.snd_of huncons)
        (PolyTM.comp₂ (PolyTM.fst_of huncons) (PolyTM.restrict PolyTM.snd) (PolyTM.listCons encA))
      refine PolyTM.of_eq (fun x => ?_) hres
      rcases x with ⟨⟨l, acc⟩, hl⟩
      cases l with
      | nil => simp at hl
      | cons a t => rfl
    exact PolyTM.of_eq (fun s => by rcases s with ⟨l, acc⟩; cases l <;> rfl)
      (PolyTM.ite_subtype (f := _root_.id) (g := step) hc ht hf)
  have hInv : ∀ (k : ℕ) (l acc : List α),
      let s := step^[k] (l, acc)
      s.1.reverse ++ s.2 = l.reverse ++ acc ∧
      (encList encA s.1).length + (encList encA s.2).length = (encList encA l).length + (encList encA acc).length ∧
      (l.length ≤ k → s.1 = []) := by
    intro k
    induction k with
    | zero =>
      intro l acc
      simp only [Function.iterate_zero_apply]
      exact ⟨by simp, by simp, fun h => List.eq_nil_of_length_eq_zero (by omega)⟩
    | succ k ih =>
      intro l acc
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have hs : step ([], acc) = ([], acc) := rfl
        rw [hs]
        obtain ⟨h1, h2, h3⟩ := ih [] acc
        exact ⟨h1, h2, fun _ => h3 (Nat.zero_le _)⟩
      | cons a t =>
        have hs : step (a :: t, acc) = (t, a :: acc) := rfl
        rw [hs]
        obtain ⟨h1, h2, h3⟩ := ih t (a :: acc)
        refine ⟨by rw [h1]; simp, ?_, fun hk => h3 (by simp at hk; omega)⟩
        rw [h2]; simp [encList]; omega
  have hIter : PolyTM (encList encA) es (fun l => step^[(encList encA l).length] (init l)) := by
    refine PolyTM.iter hinit hstep (PolyTM.encLen (encList encA)) Polynomial.X
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) (fun _ => by simp) (fun l k _ => ?_)
    dsimp only [es, init]
    obtain ⟨_, h2, _⟩ := hInv k l []
    rw [encProd_length]
    simp only [encList, List.length_cons, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h2 ⊢
    omega
  refine PolyTM.of_eq (fun l => ?_) (PolyTM.snd_of hIter)
  obtain ⟨h1, _, h3⟩ := hInv (encList encA l).length l []
  have hnil := h3 (by have := encList_length_ge encA l; omega)
  simp [hnil] at h1
  exact h1

lemma PolyTM.listDrop {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encProd (encList encA) encNat) (encList encA) (fun p => p.1.drop p.2) := by
  let S := List α × ℕ
  let es : S → List Bool := encProd (encList encA) encNat
  let step : S → S := fun s =>
    if s.1.isEmpty || (s.2 == 0) then s else (s.1.tail, s.2.pred)
  have hstep : PolyTM es es step :=
    PolyTM.ite
      (PolyTM.comp₂ (PolyTM.comp PolyTM.fst (PolyTM.listIsEmpty encA))
        (PolyTM.comp₂ PolyTM.snd (PolyTM.const _ encNat 0) PolyTM.natBeq) PolyTM.bor)
      (PolyTM.id es)
      (PolyTM.pair (PolyTM.comp PolyTM.fst (PolyTM.listTail hA))
        (PolyTM.comp PolyTM.snd PolyTM.natPred))
  have hbound : PolyTM es encNat (fun p => (encList encA p.1).length) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun l => (encList encA l).length)
        (PolyTM.fst (eb := encList encA) (ec := encNat)) (PolyTM.encLen (encList encA)))
  have hInv : ∀ (k : ℕ) (l : List α) (n : ℕ),
      let s := step^[k] (l, n)
      s.1 = l.drop (min k n) ∧ s.2 ≤ n := by
    intro k
    induction k with
    | zero => intro l n; simp
    | succ k ih =>
      intro l n
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have hs : step ([], n) = ([], n) := rfl
        rw [hs]; simpa using ih [] n
      | cons a t =>
        cases n with
        | zero =>
          have hs : step (a :: t, 0) = (a :: t, 0) := rfl
          rw [hs]; simpa using ih (a :: t) 0
        | succ n' =>
          have hs : step (a :: t, n' + 1) = (t, n') := rfl
          rw [hs]
          obtain ⟨h1, h2⟩ := ih t n'
          refine ⟨?_, by omega⟩
          rw [h1, Nat.succ_min_succ, List.drop_succ_cons]
  have hIter : PolyTM es es (fun p => step^[(encList encA p.1).length] p) := by
    refine PolyTM.iter (PolyTM.id es) hstep hbound Polynomial.X
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 6)
      (fun p => by simpa using left_le_encProd_length (encList encA) encNat p)
      (fun p k _ => ?_)
    dsimp only [es]
    obtain ⟨h1, h2⟩ := hInv k p.1 p.2
    rw [encProd_length, h1]
    have hl1 := le_trans (encList_length_drop_le encA p.1 (min k p.2))
      (left_le_encProd_length (encList encA) encNat p)
    have hl2 : (encNat (step^[k] p).2).length ≤ 2 * (encProd (encList encA) encNat p).length + 1 := by
      have := encNat_length_le (step^[k] p).2
      have : ConnLean.natBitLen (step^[k] p).2 ≤ ConnLean.natBitLen p.2 := by
        unfold ConnLean.natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h2) 1
      have := le_trans (natBitLen_le_encNat_length p.2) (right_le_encProd_length (encList encA) encNat p)
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.fst_of hIter)
  obtain ⟨h1, _⟩ := hInv (encList encA p.1).length p.1 p.2
  rw [h1]
  by_cases hle : p.2 ≤ (encList encA p.1).length
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (le_of_not_ge hle)]
    have hge := encList_length_ge encA p.1
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

lemma PolyTM.listGetD {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) (d : α) :
    PolyTM (encProd (encList encA) encNat) encA (fun p => p.1.getD p.2 d) := by
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp (PolyTM.listDrop hA) (PolyTM.listHeadD hA d))
  rcases p with ⟨l, i⟩
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => simp

lemma PolyTM.listTake {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encProd (encList encA) encNat) (encList encA) (fun p => p.1.take p.2) := by
  let S := (List α × ℕ) × List α
  let es : S → List Bool := encProd (encProd (encList encA) encNat) (encList encA)
  let init : List α × ℕ → S := fun p => (p, [])
  let step : S → S := fun s =>
    match s.1.1 with
    | [] => s
    | a :: t => if s.1.2 == 0 then s else ((t, s.1.2.pred), a :: s.2)
  have hinit : PolyTM (encProd (encList encA) encNat) es init :=
    PolyTM.pair (PolyTM.id _) (PolyTM.const _ (encList encA) [])
  have hstep : PolyTM es es step := by
    have hc : PolyTM es encBool (fun s => s.1.1.isEmpty || (s.1.2 == 0)) :=
      PolyTM.comp₂ (PolyTM.comp (PolyTM.fst_of PolyTM.fst) (PolyTM.listIsEmpty encA))
        (PolyTM.comp₂ (PolyTM.snd_of PolyTM.fst) (PolyTM.const _ encNat 0) PolyTM.natBeq) PolyTM.bor
    have ht : PolyTM (fun x : {s : S // (s.1.1.isEmpty || (s.1.2 == 0)) = true} => es x.1) es
        (fun x => x.1) := PolyTM.reindex (fun _ => rfl)
    have hf : PolyTM (fun x : {s : S // (s.1.1.isEmpty || (s.1.2 == 0)) = false} => es x.1) es
        (fun x => step x.1) := by
      have huncons : PolyTM (fun x : {s : S // (s.1.1.isEmpty || (s.1.2 == 0)) = false} => es x.1)
          (encProd encA (encList encA))
          (fun x => match h : x.1.1.1 with
            | [] => False.elim (by have h2 := x.2; simp [h] at h2)
            | a :: t => (a, t)) := by
        have hfst : PolyTM (fun x : {s : S // (s.1.1.isEmpty || (s.1.2 == 0)) = false} => es x.1)
            (fun y : {l : List α // l.isEmpty = false} => encList encA y.1)
            (fun x => ⟨x.1.1.1, by have h := x.2; cases h1 : x.1.1.1 <;> simp [h1] at h ⊢⟩) := by
          obtain ⟨m⟩ := PolyTM.restrict (P := fun s : S => (s.1.1.isEmpty || (s.1.2 == 0)) = false)
            (PolyTM.fst_of (PolyTM.fst (eb := encProd (encList encA) encNat) (ec := encList encA)))
          exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
        exact PolyTM.comp hfst (PolyTM.listUncons hA)
      have hres := PolyTM.pair
        (PolyTM.pair (PolyTM.snd_of huncons)
          (PolyTM.comp (PolyTM.restrict (PolyTM.snd_of PolyTM.fst)) PolyTM.natPred))
        (PolyTM.comp₂ (PolyTM.fst_of huncons) (PolyTM.restrict PolyTM.snd) (PolyTM.listCons encA))
      refine PolyTM.of_eq (fun x => ?_) hres
      rcases x with ⟨⟨⟨l, n⟩, acc⟩, hne⟩
      cases l with
      | nil => simp at hne
      | cons a t =>
        have hn0 : n ≠ 0 := by simp at hne; exact hne
        simp [step, hn0]
    exact PolyTM.of_eq (fun s => by
      rcases s with ⟨⟨l, n⟩, acc⟩
      cases l with
      | nil => rfl
      | cons a t => cases n <;> simp [step])
      (PolyTM.ite_subtype (f := _root_.id) (g := step) hc ht hf)
  have hbound : PolyTM (encProd (encList encA) encNat) encNat (fun p => (encList encA p.1).length) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun l => (encList encA l).length)
        (PolyTM.fst (eb := encList encA) (ec := encNat)) (PolyTM.encLen (encList encA)))
  have hInv : ∀ (k : ℕ) (l : List α) (n : ℕ) (acc : List α),
      let s := step^[k] ((l, n), acc)
      s.2.reverse = acc.reverse ++ l.take (min k n) ∧
      s.1.2 ≤ n ∧
      (encList encA s.1.1).length + (encList encA s.2).length = (encList encA l).length + (encList encA acc).length := by
    intro k
    induction k with
    | zero => intro l n acc; simp
    | succ k ih =>
      intro l n acc
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have hs : step (([], n), acc) = (([], n), acc) := rfl
        rw [hs]; simpa using ih [] n acc
      | cons a t =>
        cases n with
        | zero =>
          have hs : step ((a :: t, 0), acc) = ((a :: t, 0), acc) := rfl
          rw [hs]; simpa using ih (a :: t) 0 acc
        | succ n' =>
          have hs : step ((a :: t, n' + 1), acc) = ((t, n'), a :: acc) := rfl
          rw [hs]
          obtain ⟨h1, h2, h3⟩ := ih t n' (a :: acc)
          refine ⟨?_, by omega, ?_⟩
          · rw [h1, Nat.succ_min_succ]; simp
          · rw [h3]; simp [encList]; omega
  have hIter : PolyTM (encProd (encList encA) encNat) es
      (fun p => step^[(encList encA p.1).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X
      (Polynomial.C 10 * Polynomial.X + Polynomial.C 14)
      (fun p => by simpa using left_le_encProd_length (encList encA) encNat p)
      (fun p k _ => ?_)
    rcases p with ⟨l, n⟩
    dsimp only [es, init]
    obtain ⟨_, h2, h3⟩ := hInv k l n []
    rw [encProd_length, encProd_length]
    have hl1 : (encList encA l).length ≤ (encProd (encList encA) encNat (l, n)).length :=
      left_le_encProd_length (encList encA) encNat (l, n)
    have hl2 : (encNat (step^[k] ((l, n), [])).1.2).length ≤ 2 * (encProd (encList encA) encNat (l, n)).length + 1 := by
      have := encNat_length_le (step^[k] ((l, n), [])).1.2
      have : ConnLean.natBitLen (step^[k] ((l, n), [])).1.2 ≤ ConnLean.natBitLen n := by
        unfold ConnLean.natBitLen; exact Nat.add_le_add_right (Nat.log_mono_right h2) 1
      have := le_trans (natBitLen_le_encNat_length n) (right_le_encProd_length (encList encA) encNat (l, n))
      omega
    simp only [encList, List.length_cons, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3 hl2 ⊢
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp (PolyTM.snd_of hIter) (PolyTM.listReverse hA))
  obtain ⟨h1, _, _⟩ := hInv (encList encA p.1).length p.1 p.2 []
  simp only [Function.comp_apply, List.reverse_nil, List.nil_append] at h1 ⊢
  rw [h1]
  by_cases hle : p.2 ≤ (encList encA p.1).length
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (le_of_not_ge hle)]
    have hge := encList_length_ge encA p.1
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

lemma PolyTM.listRange {α : Type} {ea : α → List Bool} {n : α → ℕ}
    (hn : PolyTM ea encNat n) (P : Polynomial ℕ) (hP : ∀ a, n a ≤ P.eval (ea a).length) :
    PolyTM ea (encList encNat) (fun a => List.range (n a)) := by
  let S := ℕ × List ℕ
  let es : S → List Bool := encProd encNat (encList encNat)
  let init : α → S := fun _ => (0, [])
  let step : S → S := fun s => (s.1 + 1, s.1 :: s.2)
  have hinit : PolyTM ea es init := PolyTM.const ea es (0, [])
  have hstep : PolyTM es es step :=
    PolyTM.pair (PolyTM.comp PolyTM.fst PolyTM.natSucc) (PolyTM.listCons encNat)
  have hInv : ∀ (k i : ℕ) (acc : List ℕ),
      let s := step^[k] (i, acc)
      s.1 = i + k ∧ s.2.reverse = acc.reverse ++ (List.range k).map (i + ·) ∧
      (encList encNat s.2).length ≤ (encList encNat acc).length + k * (2 * (i + k + 1) + 2) := by
    intro k
    induction k with
    | zero => intro i acc; simp
    | succ k ih =>
      intro i acc
      rw [Function.iterate_succ_apply]
      have hs : step (i, acc) = (i + 1, i :: acc) := rfl
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (i :: acc)
      refine ⟨by omega, ?_, ?_⟩
      · rw [h2, List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map]
        simp [Nat.add_comm, Nat.add_left_comm]
      · have hi_len : (encNat i).length ≤ 2 * (i + (k + 1) + 1) + 1 := by
          have := encNat_length_le i
          have : ConnLean.natBitLen i ≤ i + 1 := by unfold ConnLean.natBitLen; have := Nat.log_le_self 2 i; omega
          omega
        have hstep_len : (encList encNat (i :: acc)).length = 1 + (encNat i).length + (encList encNat acc).length := by
          simp [encList]; omega
        have hmul : k * (2 * (i + 1 + k + 1) + 2) = k * (2 * (i + (k + 1) + 1) + 2) := by ring
        have hmul2 : (k + 1) * (2 * (i + (k + 1) + 1) + 2) =
            k * (2 * (i + (k + 1) + 1) + 2) + (2 * (i + (k + 1) + 1) + 2) := by ring
        omega
  have hIter : PolyTM ea es (fun a => step^[n a] (init a)) := by
    refine PolyTM.iter hinit hstep hn P
      (Polynomial.C 2 * P * P + Polynomial.C 8 * P + Polynomial.C 8) hP (fun a k hk => ?_)
    dsimp only [es, init]
    obtain ⟨h1, _, h3⟩ := hInv k 0 []
    rw [encProd_length, h1, Nat.zero_add]
    have hPa := hP a
    have hk_len : (encNat k).length ≤ 2 * (P.eval (ea a).length + 1) + 1 := by
      have := encNat_length_le k
      have : ConnLean.natBitLen k ≤ k + 1 := by unfold ConnLean.natBitLen; have := Nat.log_le_self 2 k; omega
      omega
    have hlist_len : (encList encNat (step^[k] (0, [])).2).length ≤
        1 + P.eval (ea a).length * (2 * (P.eval (ea a).length + 1) + 2) := by
      simp only [encList, List.length_cons, List.length_nil, Nat.zero_add] at h3
      have hmul : k * (2 * (k + 1) + 2) ≤ P.eval (ea a).length * (2 * (P.eval (ea a).length + 1) + 2) :=
        Nat.mul_le_mul (le_trans hk hPa) (by omega)
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    nlinarith
  refine PolyTM.of_eq (fun a => ?_) (PolyTM.comp (PolyTM.snd_of hIter) (PolyTM.listReverse splitEncNat))
  obtain ⟨_, h2, _⟩ := hInv (n a) 0 []
  simpa using h2

lemma PolyTM.listFoldl {α σ β : Type}
    {ea : α → List Bool} {es : σ → List Bool} {encA : β → List Bool}
    (hA : HasPolySplitter encA)
    {step : α × σ × β → σ}
    (hstep : PolyTM (encProd ea (encProd es encA)) es step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (s₀ : σ) (l : List β) (k : ℕ), k ≤ l.length →
      (es ((l.take k).foldl (fun s b => step (a, s, b)) s₀)).length ≤
        B.eval (encProd ea (encProd es (encList encA)) (a, s₀, l)).length) :
    PolyTM (encProd ea (encProd es (encList encA))) es
      (fun p => p.2.2.foldl (fun s b => step (p.1, s, b)) p.2.1) := by
  let S := α × (σ × List β)
  let eS : S → List Bool := encProd ea (encProd es (encList encA))
  let fstep : S → S := fun s =>
    match s.2.2 with
    | [] => s
    | b :: t => (s.1, (step (s.1, s.2.1, b), t))
  have hfstep : PolyTM eS eS fstep := by
    have hc : PolyTM eS encBool (fun s => s.2.2.isEmpty) :=
      PolyTM.comp (PolyTM.snd_of PolyTM.snd) (PolyTM.listIsEmpty encA)
    have ht : PolyTM (fun x : {s : S // s.2.2.isEmpty = true} => eS x.1) eS (fun x => x.1) :=
      PolyTM.reindex (fun _ => rfl)
    have hf : PolyTM (fun x : {s : S // s.2.2.isEmpty = false} => eS x.1) eS (fun x => fstep x.1) := by
      have huncons : PolyTM (fun x : {s : S // s.2.2.isEmpty = false} => eS x.1)
          (encProd encA (encList encA))
          (fun x => match h : x.1.2.2 with
            | [] => False.elim (by have h2 := x.2; simp [h] at h2)
            | b :: t => (b, t)) := by
        have hrem : PolyTM (fun x : {s : S // s.2.2.isEmpty = false} => eS x.1)
            (fun y : {l : List β // l.isEmpty = false} => encList encA y.1)
            (fun x => ⟨x.1.2.2, x.2⟩) := by
          obtain ⟨m⟩ := PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
            (PolyTM.snd_of (PolyTM.snd (eb := ea) (ec := encProd es (encList encA))))
          exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
        exact PolyTM.comp hrem (PolyTM.listUncons hA)
      have ha := PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
        (PolyTM.fst (eb := ea) (ec := encProd es (encList encA)))
      have hs := PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
        (PolyTM.fst_of (PolyTM.snd (eb := ea) (ec := encProd es (encList encA))))
      have hs' := PolyTM.comp (PolyTM.pair ha (PolyTM.pair hs (PolyTM.fst_of huncons))) hstep
      have hres := PolyTM.pair ha (PolyTM.pair hs' (PolyTM.snd_of huncons))
      refine PolyTM.of_eq (fun x => ?_) hres
      rcases x with ⟨⟨a, s, l⟩, hl⟩
      cases l with
      | nil => simp at hl
      | cons b t => rfl
    exact PolyTM.of_eq (fun s => by rcases s with ⟨a, st, l⟩; cases l <;> rfl)
      (PolyTM.ite_subtype (f := _root_.id) (g := fstep) hc ht hf)
  have hbound : PolyTM eS encNat (fun p => (encList encA p.2.2).length) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun l => (encList encA l).length)
        (PolyTM.snd_of (PolyTM.snd (eb := ea) (ec := encProd es (encList encA))))
        (PolyTM.encLen (encList encA)))
  have hInv : ∀ (k : ℕ) (a : α) (s₀ : σ) (l : List β),
      let st := fstep^[k] (a, (s₀, l))
      st.1 = a ∧
      st.2.1 = (l.take k).foldl (fun s b => step (a, s, b)) s₀ ∧
      st.2.2 = l.drop k := by
    intro k
    induction k with
    | zero => intro a s₀ l; simp
    | succ k ih =>
      intro a s₀ l
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have hs : fstep (a, (s₀, [])) = (a, (s₀, [])) := rfl
        rw [hs]; simpa using ih a s₀ []
      | cons b t =>
        have hs : fstep (a, (s₀, b :: t)) = (a, (step (a, s₀, b), t)) := rfl
        rw [hs]
        obtain ⟨h1, h2, h3⟩ := ih a (step (a, s₀, b)) t
        exact ⟨h1, by simpa using h2, by simpa using h3⟩
  have hIter : PolyTM eS eS (fun p => fstep^[(encList encA p.2.2).length] p) := by
    refine PolyTM.iter (PolyTM.id eS) hfstep hbound Polynomial.X
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 4)
      (fun p => by
        simp only [Polynomial.eval_X]
        exact le_trans (right_le_encProd_length es (encList encA) p.2)
          (right_le_encProd_length ea (encProd es (encList encA)) p))
      (fun p k _ => ?_)
    obtain ⟨h1, h2, h3⟩ := hInv k p.1 p.2.1 p.2.2
    dsimp only [eS]
    rw [encProd_length, encProd_length, h1, h2, h3]
    have ha_le : (ea p.1).length ≤ (encProd ea (encProd es (encList encA)) p).length :=
      left_le_encProd_length ea _ p
    have hl_le : (encList encA (p.2.2.drop k)).length ≤ (encProd ea (encProd es (encList encA)) p).length :=
      le_trans (encList_length_drop_le encA p.2.2 k)
        (le_trans (right_le_encProd_length es (encList encA) p.2)
          (right_le_encProd_length ea (encProd es (encList encA)) p))
    have hs_le : (es ((p.2.2.take k).foldl (fun s b => step (p.1, s, b)) p.2.1)).length ≤
        B.eval (encProd ea (encProd es (encList encA)) p).length := by
      by_cases hk : k ≤ p.2.2.length
      · exact hB p.1 p.2.1 p.2.2 k hk
      · rw [List.take_of_length_le (le_of_not_ge hk)]
        simpa using hB p.1 p.2.1 p.2.2 p.2.2.length le_rfl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.fst_of (PolyTM.snd_of hIter))
  obtain ⟨_, h2, _⟩ := hInv (encList encA p.2.2).length p.1 p.2.1 p.2.2
  have hge := encList_length_ge encA p.2.2
  rw [h2, List.take_of_length_le (by omega)]

lemma PolyTM.listFlatMap {α β γ : Type}
    {ea : α → List Bool} {encA : β → List Bool} {encB : γ → List Bool}
    (hA : HasPolySplitter encA)
    {f : α → β → List γ}
    (hf : PolyTM (encProd ea encA) (encList encB) (fun p => f p.1 p.2)) :
    PolyTM (encProd ea (encList encA)) (encList encB) (fun p => p.2.flatMap (f p.1)) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hf
  let step : α × List γ × β → List γ := fun t => t.2.1 ++ f t.1 t.2.2
  have hstep : PolyTM (encProd ea (encProd (encList encB) encA)) (encList encB) step :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd)
      (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd)) hf)
      (PolyTM.listAppend encB)
  have hfold := PolyTM.listFoldl hA hstep (Polynomial.X + Polynomial.X * Q) (fun a s₀ l k hk => by
    have hgen : ∀ (xs : List β) (acc : List γ),
        (∀ b ∈ xs, b ∈ l) →
        (encList encB (xs.foldl (fun s b => s ++ f a b) acc)).length ≤
          (encList encB acc).length + xs.length *
            Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length := by
      intro xs
      induction xs with
      | nil => intro acc _; simp
      | cons b t ih =>
        intro acc hmem
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (acc ++ f a b) (fun x hx => hmem x (List.mem_cons_of_mem b hx))
        have h2 := encList_length_append encB acc (f a b)
        have h3 : (encList encB (f a b)).length ≤
            Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length := by
          have hb_in : b ∈ l := hmem b List.mem_cons_self
          have hlen_le : (encProd ea encA (a, b)).length ≤
              (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length := by
            rw [encProd_length, encProd_length, encProd_length]
            dsimp only
            have := encA_length_le_encList encA hb_in
            omega
          exact le_trans (hQ (a, b)) (poly_eval_mono Q hlen_le)
        have hmul : (t.length + 1) * Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length =
            t.length * Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length +
            Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length := by ring
        omega
    have h1 := hgen (l.take k) s₀ (fun b hb => List.mem_of_mem_take hb)
    have hs0_le : (encList encB s₀).length ≤
        (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length :=
      le_trans (left_le_encProd_length (encList encB) (encList encA) (s₀, l))
        (right_le_encProd_length ea (encProd (encList encB) (encList encA)) (a, s₀, l))
    have htake_le : (l.take k).length ≤
        (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length := by
      have htk : (l.take k).length ≤ l.length := by simp
      have hl1 := encList_length_ge encA l
      have hl2 : (encList encA l).length ≤
          (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length :=
        le_trans (right_le_encProd_length (encList encB) (encList encA) (s₀, l))
          (right_le_encProd_length ea (encProd (encList encB) (encList encA)) (a, s₀, l))
      omega
    have hmul := Nat.mul_le_mul_right
      (Q.eval (encProd ea (encProd (encList encB) (encList encA)) (a, s₀, l)).length) htake_le
    dsimp only [step]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega)
  have hprep : PolyTM (encProd ea (encList encA))
      (encProd ea (encProd (encList encB) (encList encA))) (fun p => (p.1, ([], p.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.listNil _ encB) PolyTM.snd)
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp hprep hfold)
  have hfold_eq : ∀ (xs : List β) (acc : List γ),
      xs.foldl (fun s b => s ++ f p.1 b) acc = acc ++ xs.flatMap (f p.1) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons b t ih => intro acc; simp [ih, List.append_assoc]
  dsimp only [Function.comp_apply, step]
  simpa using hfold_eq p.2 []

lemma PolyTM.listMap {α β γ : Type}
    {ea : α → List Bool} {encA : β → List Bool} {encB : γ → List Bool}
    (hA : HasPolySplitter encA)
    {f : α → β → γ}
    (hf : PolyTM (encProd ea encA) encB (fun p => f p.1 p.2)) :
    PolyTM (encProd ea (encList encA)) (encList encB) (fun p => p.2.map (f p.1)) := by
  have hsing : PolyTM (encProd ea encA) (encList encB) (fun p => [f p.1 p.2]) :=
    PolyTM.comp₂ hf (PolyTM.listNil _ encB) (PolyTM.listCons encB)
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.listFlatMap (f := fun a b => [f a b]) hA hsing)
  induction p.2 with
  | nil => rfl
  | cons b t ih => simp [ih]

lemma PolyTM.listFilter {α β : Type}
    {ea : α → List Bool} {encA : β → List Bool}
    (hA : HasPolySplitter encA)
    {pred : α → β → Bool}
    (hp : PolyTM (encProd ea encA) encBool (fun p => pred p.1 p.2)) :
    PolyTM (encProd ea (encList encA)) (encList encA) (fun p => p.2.filter (pred p.1)) := by
  have hf : PolyTM (encProd ea encA) (encList encA) (fun p => if pred p.1 p.2 then [p.2] else []) :=
    PolyTM.ite hp (PolyTM.comp₂ PolyTM.snd (PolyTM.listNil _ encA) (PolyTM.listCons encA))
      (PolyTM.listNil _ encA)
  refine PolyTM.of_eq (fun p => ?_)
    (PolyTM.listFlatMap (f := fun a b => if pred a b then [b] else []) hA hf)
  induction p.2 with
  | nil => rfl
  | cons b t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases pred p.1 b <;> simp [ih]

end ConnLean
