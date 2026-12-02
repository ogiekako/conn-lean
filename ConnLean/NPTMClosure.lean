import ConnLean.NPTM
import ConnLean.TM2RowToPLLETR

/-!
# `NP^NP ⊆ NP` for positive queries, over Mathlib's polynomial-time Turing machines

If `A ∈ NP^O` in the positive-query sense of `NPOracleTM` and `O ∈ NP` in the sense of
`NPVerifierTM`, then `A ∈ NP` (`InNPOracleTM.to_inNP`).

The new witness is a bit-string that is parsed, by a total polynomial-time function
`parseChunks`, into a list of chunks.  The first chunk is the witness of the oracle machine; the
remaining chunks are the witnesses of the `O`-verifier, the `i`-th chunk for the `i`-th query
(missing chunks default to `[]`).  The new verifier accepts iff the oracle machine outputs a
list of queries and every query is accepted by the `O`-verifier with its chunk.
-/

namespace ConnLean

/-! ## A total chunk parser on raw bit-strings -/

/-- State of the chunk parser: (a data bit is expected, current chunk (reversed), finished
chunks). -/
abbrev ParseState : Type := Bool × List Bool × List (List Bool)

/-- One step of the chunk parser.  The symbols are `true, b` (data bit `b`) and `false`
(end of chunk). -/
def parseStep (s : ParseState) (b : Bool) : ParseState :=
  if s.1 then (false, b :: s.2.1, s.2.2)
  else if b then (true, s.2.1, s.2.2)
  else (false, [], s.2.1 :: s.2.2)

/-- Total parser from raw bit-strings to lists of chunks. -/
def parseChunks (w : List Bool) : List (List Bool) :=
  (w.foldl parseStep (false, [], [])).2.2

/-- A right inverse of `parseChunks`. -/
def encChunks : List (List Bool) → List Bool
  | [] => []
  | v :: vs => encChunks vs ++ encBits v.reverse

lemma encBits_cons (b : Bool) (u : List Bool) : encBits (b :: u) = true :: b :: encBits u := by
  simp [encBits, encPair]

lemma encBits_nil : encBits [] = [false] := by
  simp [encBits, encPair]

lemma foldl_parseStep_encBits (u cur : List Bool) (done : List (List Bool)) (rest : List Bool) :
    (encBits u ++ rest).foldl parseStep (false, cur, done) =
      rest.foldl parseStep (false, [], (u.reverse ++ cur) :: done) := by
  induction u generalizing cur with
  | nil => simp [encBits_nil, parseStep]
  | cons b u ih =>
    rw [encBits_cons]
    simp only [List.cons_append, List.foldl_cons]
    have h1 : parseStep (false, cur, done) true = (true, cur, done) := by simp [parseStep]
    have h2 : parseStep (true, cur, done) b = (false, b :: cur, done) := by simp [parseStep]
    rw [h1, h2, ih]
    simp

lemma foldl_parseStep_encChunks (vs done : List (List Bool)) (rest : List Bool) :
    (encChunks vs ++ rest).foldl parseStep (false, [], done) =
      rest.foldl parseStep (false, [], vs ++ done) := by
  induction vs generalizing rest with
  | nil => simp [encChunks]
  | cons v vs ih =>
    simp only [encChunks, List.append_assoc]
    rw [ih, foldl_parseStep_encBits]
    simp

lemma parseChunks_encChunks (vs : List (List Bool)) : parseChunks (encChunks vs) = vs := by
  have h := foldl_parseStep_encChunks vs [] []
  simp only [List.append_nil, List.foldl_nil] at h
  simp [parseChunks, h]

lemma encChunks_length_cons (v : List Bool) (vs : List (List Bool)) :
    (encChunks (v :: vs)).length = (encChunks vs).length + (2 * v.length + 1) := by
  simp [encChunks, encBits_length]

/-! ## Checking all queries against their chunks -/

/-- One step of the check: consume one chunk (default `[]`) and verify the query with it. -/
def checkStep {β : Type} (verify : β × List Bool → Bool) (s : List (List Bool) × Bool) (q : β) :
    List (List Bool) × Bool :=
  (s.1.tail, s.2 && verify (q, s.1.headD []))

/-- Verify the `i`-th query with the `i`-th chunk, for all queries. -/
def checkAll {β : Type} (verify : β × List Bool → Bool) (us : List (List Bool)) (qs : List β) :
    Bool :=
  (qs.foldl (checkStep verify) (us, true)).2

lemma foldl_checkStep_sound {β : Type} (verify : β × List Bool → Bool) (qs : List β)
    (us : List (List Bool)) (acc : Bool)
    (h : (qs.foldl (checkStep verify) (us, acc)).2 = true) :
    acc = true ∧ ∀ q ∈ qs, ∃ u, verify (q, u) = true := by
  induction qs generalizing us acc with
  | nil => exact ⟨by simpa using h, by simp⟩
  | cons q t ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨hacc, ht⟩ := ih _ _ h
    simp only [Bool.and_eq_true] at hacc
    refine ⟨hacc.1, fun q' hq' => ?_⟩
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact ⟨_, hacc.2⟩
    · exact ht q' hq'

lemma checkAll_sound {β : Type} (verify : β × List Bool → Bool) (us : List (List Bool))
    (qs : List β) (h : checkAll verify us qs = true) :
    ∀ q ∈ qs, ∃ u, verify (q, u) = true :=
  (foldl_checkStep_sound verify qs us true h).2

lemma checkAll_complete {β : Type} (verify : β × List Bool → Bool) (us : List (List Bool))
    (qs : List β) (h : List.Forall₂ (fun q u => verify (q, u) = true) qs us) :
    checkAll verify us qs = true := by
  unfold checkAll
  induction h with
  | nil => rfl
  | cons hqu _ ih =>
    simp only [List.foldl_cons, checkStep, List.tail_cons, List.headD_cons, hqu, Bool.and_self]
    exact ih

/-- The verifier for `A` obtained from an oracle machine `gen` and a verifier for the oracle. -/
def closureVerify {α β : Type} (gen : α × List Bool → Option (List β))
    (verify : β × List Bool → Bool) (p : α × List Bool) : Bool :=
  (gen (p.1, (parseChunks p.2).headD [])).elim false
    (fun qs => checkAll verify (parseChunks p.2).tail qs)

/-! ## Polynomial-time Turing machines -/

lemma encBits_eq_encList (bs : List Bool) : encBits bs = encList encBool bs := by
  induction bs with
  | nil => simp [encBits_nil, encList]
  | cons b t ih => rw [encBits_cons, ih]; simp [encList, encBool]

/-- Encoding of the parser state. -/
abbrev encParseState : ParseState → List Bool :=
  encProd encBool (encProd _root_.id (encList encBits))

lemma encParseState_length (s : ParseState) :
    (encParseState s).length = 2 * s.2.1.length + (encList encBits s.2.2).length + 4 := by
  simp only [encParseState, encProd, encPair_length, encBool, List.length_cons, List.length_nil,
    _root_.id]
  omega

lemma parseStep_size (s : ParseState) (b : Bool) :
    (encParseState (parseStep s b)).length ≤ (encParseState s).length + 2 := by
  rcases s with ⟨f, cur, done⟩
  rw [encParseState_length, encParseState_length]
  cases f <;> cases b <;>
    simp [parseStep, encList, encBits_length] <;> omega

lemma foldl_parseStep_size (xs : List Bool) (s : ParseState) :
    (encParseState (xs.foldl parseStep s)).length ≤ (encParseState s).length + 2 * xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (parseStep s b)
    have h2 := parseStep_size s b
    omega

lemma parseChunks_polyTM : PolyTM _root_.id (encList encBits) parseChunks := by
  let eU : Unit → List Bool := fun _ => []
  let E := encProd eU (encProd encParseState encBool)
  have hs : PolyTM E encParseState (fun t : Unit × ParseState × Bool => t.2.1) :=
    PolyTM.fst_of PolyTM.snd
  have hb : PolyTM E encBool (fun t : Unit × ParseState × Bool => t.2.2) :=
    PolyTM.snd_of PolyTM.snd
  have hflag : PolyTM E encBool (fun t : Unit × ParseState × Bool => t.2.1.1) :=
    PolyTM.fst_of hs
  have hcur : PolyTM E _root_.id (fun t : Unit × ParseState × Bool => t.2.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of hs)
  have hdone : PolyTM E (encList encBits) (fun t : Unit × ParseState × Bool => t.2.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of hs)
  have hpush : PolyTM E _root_.id (fun t : Unit × ParseState × Bool => t.2.2 :: t.2.1.2.1) :=
    PolyTM.of_eq (fun t => by cases t.2.2 <;> rfl)
      (PolyTM.ite hb (PolyTM.cons_bits true hcur) (PolyTM.cons_bits false hcur))
  have hcase1 : PolyTM E encParseState
      (fun t : Unit × ParseState × Bool => ((false, t.2.2 :: t.2.1.2.1, t.2.1.2.2) : ParseState)) :=
    PolyTM.pair (PolyTM.const E encBool false) (PolyTM.pair hpush hdone)
  have hcase2 : PolyTM E encParseState
      (fun t : Unit × ParseState × Bool => ((true, t.2.1.2.1, t.2.1.2.2) : ParseState)) :=
    PolyTM.pair (PolyTM.const E encBool true) (PolyTM.pair hcur hdone)
  have hcons : PolyTM E (encList encBits)
      (fun t : Unit × ParseState × Bool => t.2.1.2.1 :: t.2.1.2.2) :=
    PolyTM.comp₂ (PolyTM.comp hcur encBits_of_bits) hdone (PolyTM.listCons encBits)
  have hcase3 : PolyTM E encParseState
      (fun t : Unit × ParseState × Bool => ((false, [], t.2.1.2.1 :: t.2.1.2.2) : ParseState)) :=
    PolyTM.pair (PolyTM.const E encBool false)
      (PolyTM.pair (PolyTM.const E _root_.id ([] : List Bool)) hcons)
  have hstep : PolyTM E encParseState
      (fun t : Unit × ParseState × Bool => parseStep t.2.1 t.2.2) :=
    PolyTM.of_eq (fun t => by simp only [parseStep])
      (PolyTM.ite hflag hcase1 (PolyTM.ite hb hcase2 hcase3))
  have hfold := PolyTM.listFoldl (ea := eU) splitEncBool hstep
    (Polynomial.C 3 * Polynomial.X)
    (fun u s₀ l k _ => by
      have h1 := foldl_parseStep_size (l.take k) s₀
      have hk : (l.take k).length ≤ l.length := by simp
      have hl := encList_length_ge encBool l
      have hs0 : (encParseState s₀).length ≤
          (encProd eU (encProd encParseState (encList encBool)) (u, s₀, l)).length :=
        le_trans (left_le_encProd_length encParseState (encList encBool) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      have hl' : (encList encBool l).length ≤
          (encProd eU (encProd encParseState (encList encBool)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length encParseState (encList encBool) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      refine le_trans h1 ?_
      omega)
  have hbits : PolyTM _root_.id (encList encBool) (_root_.id : List Bool → List Bool) :=
    PolyTM.of_enc_eq (fun _ => rfl) encBits_eq_encList encBits_of_bits
  have hprep : PolyTM _root_.id (encProd eU (encProd encParseState (encList encBool)))
      (fun w : List Bool => ((), (((false, [], []) : ParseState), w))) :=
    PolyTM.pair (PolyTM.const _ eU ())
      (PolyTM.pair (PolyTM.const _ encParseState (false, [], [])) hbits)
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of (PolyTM.snd_of hcomp))

lemma encList_length_tail_le' {α : Type} (encA : α → List Bool) (l : List α) :
    (encList encA l.tail).length ≤ (encList encA l).length := by
  cases l with
  | nil => simp
  | cons a t => simp [encList]; omega

lemma checkStep_size {β : Type} (verify : β × List Bool → Bool) (s : List (List Bool) × Bool)
    (q : β) :
    (encProd (encList encBits) encBool (checkStep verify s q)).length ≤
      (encProd (encList encBits) encBool s).length := by
  have h := encList_length_tail_le' encBits s.1
  simp only [encProd_length, checkStep, encBool, List.length_cons, List.length_nil]
  omega

lemma foldl_checkStep_size {β : Type} (verify : β × List Bool → Bool) (qs : List β)
    (s : List (List Bool) × Bool) :
    (encProd (encList encBits) encBool (qs.foldl (checkStep verify) s)).length ≤
      (encProd (encList encBits) encBool s).length := by
  induction qs generalizing s with
  | nil => simp
  | cons q t ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih _) (checkStep_size verify s q)

lemma checkAll_polyTM {β : Type} {eb : β → List Bool} (hsplit : HasPolySplitter eb)
    {verify : β × List Bool → Bool} (hv : PolyTM (encProd eb _root_.id) encBool verify) :
    PolyTM (encProd (encList encBits) (encList eb)) encBool
      (fun p : List (List Bool) × List β => checkAll verify p.1 p.2) := by
  let eU : Unit → List Bool := fun _ => []
  let S := List (List Bool) × Bool
  let eS : S → List Bool := encProd (encList encBits) encBool
  let E := encProd eU (encProd eS eb)
  have hs : PolyTM E eS (fun t : Unit × S × β => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hq : PolyTM E eb (fun t : Unit × S × β => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hrest : PolyTM E (encList encBits) (fun t : Unit × S × β => t.2.1.1) := PolyTM.fst_of hs
  have hacc : PolyTM E encBool (fun t : Unit × S × β => t.2.1.2) := PolyTM.snd_of hs
  have htail : PolyTM E (encList encBits) (fun t : Unit × S × β => t.2.1.1.tail) :=
    PolyTM.comp hrest (PolyTM.listTail splitEncBits)
  have hhead : PolyTM E _root_.id (fun t : Unit × S × β => t.2.1.1.headD []) :=
    PolyTM.comp (PolyTM.comp hrest (PolyTM.listHeadD splitEncBits [])) bits_of_encBits
  have hver : PolyTM E encBool (fun t : Unit × S × β => verify (t.2.2, t.2.1.1.headD [])) :=
    PolyTM.comp (PolyTM.pair hq hhead) hv
  have hand : PolyTM E encBool
      (fun t : Unit × S × β => t.2.1.2 && verify (t.2.2, t.2.1.1.headD [])) :=
    PolyTM.comp₂ hacc hver PolyTM.band
  have hstep : PolyTM E eS (fun t : Unit × S × β => checkStep verify t.2.1 t.2.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.pair htail hand)
  have hfold := PolyTM.listFoldl (ea := eU) hsplit hstep Polynomial.X
    (fun u s₀ l k _ => by
      have h1 := foldl_checkStep_size verify (l.take k) s₀
      have hs0 : (eS s₀).length ≤ (encProd eU (encProd eS (encList eb)) (u, s₀, l)).length :=
        le_trans (left_le_encProd_length eS (encList eb) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      simp only [Polynomial.eval_X]
      exact le_trans h1 hs0)
  have hprep : PolyTM (encProd (encList encBits) (encList eb))
      (encProd eU (encProd eS (encList eb)))
      (fun p : List (List Bool) × List β => ((), ((p.1, true), p.2))) :=
    PolyTM.pair (PolyTM.const _ eU ())
      (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.const _ encBool true)) PolyTM.snd)
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of hcomp)

lemma closureVerify_polyTM {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (hsplit : HasPolySplitter eb)
    {gen : α × List Bool → Option (List β)}
    (hgen : PolyTM (encProd ea _root_.id) (encOption (encList eb)) gen)
    {verify : β × List Bool → Bool} (hv : PolyTM (encProd eb _root_.id) encBool verify) :
    PolyTM (encProd ea _root_.id) encBool (closureVerify gen verify) := by
  have hcs : PolyTM (encProd ea _root_.id) (encList encBits)
      (fun p : α × List Bool => parseChunks p.2) :=
    PolyTM.comp (f := Prod.snd) (g := parseChunks)
      (PolyTM.snd (eb := ea) (ec := _root_.id)) parseChunks_polyTM
  have hw0 : PolyTM (encProd ea _root_.id) _root_.id
      (fun p : α × List Bool => (parseChunks p.2).headD []) :=
    PolyTM.comp (PolyTM.comp hcs (PolyTM.listHeadD splitEncBits [])) bits_of_encBits
  have hus : PolyTM (encProd ea _root_.id) (encList encBits)
      (fun p : α × List Bool => (parseChunks p.2).tail) :=
    PolyTM.comp hcs (PolyTM.listTail splitEncBits)
  have hg : PolyTM (encProd ea _root_.id) (encOption (encList eb))
      (fun p : α × List Bool => gen (p.1, (parseChunks p.2).headD [])) :=
    PolyTM.comp (PolyTM.pair PolyTM.fst hw0) hgen
  have hopt := PolyTM.optionElim (ea := encList encBits) (encA := encList eb) (eb := encBool)
    (fNone := fun _ => false)
    (fSome := fun p : List (List Bool) × List β => checkAll verify p.1 p.2)
    (PolyTM.const _ _ false) (checkAll_polyTM hsplit hv)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hus hg) hopt)

/-! ## The closure theorem -/

lemma length_le_encList {α : Type} (e : α → List Bool) {a : α} {l : List α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

lemma exists_chunk_witnesses {β : Type} {eb : β → List Bool} {O : β → Prop}
    (V : NPVerifierTM eb O) (K : ℕ) (qs : List β)
    (hO : ∀ q ∈ qs, O q) (hK : ∀ q ∈ qs, V.bound.eval (eb q).length ≤ K) :
    ∃ us : List (List Bool),
      List.Forall₂ (fun q u => V.verify (q, u) = true) qs us ∧
      (encChunks us).length ≤ qs.length * (2 * K + 1) := by
  induction qs with
  | nil => exact ⟨[], List.Forall₂.nil, by simp [encChunks]⟩
  | cons q t ih =>
    obtain ⟨us, hus, hlen⟩ := ih (fun q' hq' => hO q' (List.mem_cons_of_mem q hq'))
      (fun q' hq' => hK q' (List.mem_cons_of_mem q hq'))
    obtain ⟨u, hu, hv⟩ := V.complete q (hO q List.mem_cons_self)
    have hu' := le_trans hu (hK q List.mem_cons_self)
    refine ⟨u :: us, List.Forall₂.cons hv hus, ?_⟩
    have hmul : (t.length + 1) * (2 * K + 1) = t.length * (2 * K + 1) + (2 * K + 1) := by ring
    rw [encChunks_length_cons, List.length_cons, hmul]
    omega

/-- If `A ∈ NP^O` (positive queries) and `O ∈ NP`, then `A ∈ NP`. -/
theorem InNPOracleTM.to_inNP {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {A : α → Prop} {O : β → Prop}
    (hsplit : HasPolySplitter eb)
    (hA : InNPOracleTM ea eb A O) (hO : InNPTM eb O) : InNPTM ea A := by
  obtain ⟨M⟩ := hA
  obtain ⟨V⟩ := hO
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly M.polyTime
  let Lp : Polynomial ℕ := Q.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + M.bound)
  refine ⟨{
    verify := closureVerify M.gen V.verify
    polyTime := closureVerify_polyTM hsplit M.polyTime V.polyTime
    bound := Polynomial.C 2 * M.bound + Polynomial.C 1 +
      Lp * (Polynomial.C 2 * V.bound.comp Lp + Polynomial.C 1)
    sound := fun x w h => ?_
    complete := fun x hx => ?_ }⟩
  · unfold closureVerify at h
    cases hgen : M.gen (x, (parseChunks w).headD []) with
    | none => rw [hgen] at h; simp at h
    | some qs =>
      rw [hgen] at h
      simp only [Option.elim_some] at h
      refine M.sound x _ qs hgen (fun q hq => ?_)
      obtain ⟨u, hu⟩ := checkAll_sound V.verify _ qs h q hq
      exact V.sound q u hu
  · obtain ⟨w0, hw0, qs, hgen, hqs⟩ := M.complete x hx
    have hL : (encList eb qs).length ≤ Lp.eval (ea x).length := by
      have h1 := hQ (x, w0)
      rw [hgen] at h1
      have h2 : (encProd ea _root_.id (x, w0)).length ≤
          2 * (ea x).length + 1 + M.bound.eval (ea x).length := by
        rw [encProd_length]
        simpa using hw0
      have h3 := poly_eval_mono Q h2
      have h4 : (encList eb qs).length ≤ (encOption (encList eb) (some qs)).length := by
        simp [encOption]
      simp only [Lp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      exact le_trans h4 (le_trans h1 h3)
    obtain ⟨us, hus, hlen⟩ := exists_chunk_witnesses V
      (V.bound.eval (Lp.eval (ea x).length)) qs hqs
      (fun q hq => poly_eval_mono V.bound (le_trans (length_le_encList eb hq) hL))
    refine ⟨encChunks (w0 :: us), ?_, ?_⟩
    · have hql : qs.length ≤ Lp.eval (ea x).length := by
        have := encList_length_ge eb qs
        omega
      have hmul := Nat.mul_le_mul_right
        (2 * V.bound.eval (Lp.eval (ea x).length) + 1) hql
      rw [encChunks_length_cons]
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C] at hmul ⊢
      omega
    · unfold closureVerify
      simp only [parseChunks_encChunks, List.headD_cons, List.tail_cons, hgen, Option.elim_some]
      exact checkAll_complete V.verify us qs hus

end ConnLean

#print axioms ConnLean.InNPOracleTM.to_inNP
