import ConnLean.NPTM
import ConnLean.Section6
import ConnLean.Section6Encoding
import ConnLean.TM2NormalForm
import ConnLean.TM2RowToPLLETR

/-!
# The weak-row guess-and-query generator as a polynomial-time Turing machine

`weakRowGen (S, w)` reads the witness `w` as an input assignment of the circuit of the weak row
system `S`, checks that the circuit accepts, and outputs one `PlanarSqrtSum` instance per row.
The machine runs in time polynomial in `|encodeWeakRowSystem S| + |w|`: the number of inputs of
the circuit is binary-encoded, so it is only compared with `|w|`, and the circuit is evaluated
by one pass over the list of gates.
-/

namespace ConnLean

open Polynomial

/-- Guess-and-query generator of a weak row system: the witness is the input assignment. -/
noncomputable def weakRowGen (p : WeakRowSystem × List Bool) :
    Option (List PlanarSqrtSumInstance) :=
  if _hlen : p.2.length = p.1.circuit.numInputs then
    let wf : Fin p.1.circuit.numInputs → Bool := fun i => p.2.getD i.1 false
    if p.1.circuit.evalWire wf p.1.accWire.1 p.1.accWire.2 = true then
      some (List.ofFn (weakRowToPlanarSqrtSum p.1 wf))
    else none
  else none

theorem weakRowGen_sound (S : WeakRowSystem) (w : List Bool) (qs : List PlanarSqrtSumInstance)
    (h : weakRowGen (S, w) = some qs) (hq : ∀ q ∈ qs, PlanarSqrtSum.Accepted q) :
    S.Accepted := by
  unfold weakRowGen at h
  by_cases hlen : w.length = S.circuit.numInputs
  · simp only [dif_pos hlen] at h
    by_cases hacc : S.circuit.evalWire (fun i => w.getD i.1 false) S.accWire.1 S.accWire.2 = true
    · simp only [hacc, if_true, Option.some.injEq] at h
      subst h
      exact ⟨_, hacc, fun j =>
        (weakRowToPlanarSqrtSum_accepted_iff S _ j).mp (hq _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
    · simp only [if_neg hacc, reduceCtorEq] at h
  · simp [hlen] at h

theorem weakRowGen_complete (S : WeakRowSystem) (hS : S.Accepted) :
    ∃ w : List Bool, w.length = S.circuit.numInputs ∧
      ∃ qs : List PlanarSqrtSumInstance, weakRowGen (S, w) = some qs ∧
        ∀ q ∈ qs, PlanarSqrtSum.Accepted q := by
  obtain ⟨wf, hacc, hrows⟩ := hS
  have hwf : (fun i : Fin S.circuit.numInputs => (List.ofFn wf).getD i.1 false) = wf := by
    funext i; simp [List.getD_eq_getElem?_getD]
  refine ⟨List.ofFn wf, by simp, List.ofFn (weakRowToPlanarSqrtSum S wf), ?_, ?_⟩
  · unfold weakRowGen
    simp only [List.length_ofFn, ↓reduceDIte, hwf, hacc, ↓reduceIte]
  · intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact (weakRowToPlanarSqrtSum_accepted_iff S wf j).mpr (hrows j)

/-! ## Pure untyped functions -/

namespace WeakRowNP

/-- Value of a gate, read from the list of the values of the earlier wires. -/
def gateVal (vals : List Bool) (g : RawGate) : Bool :=
  if rawGateIsConst g then rawGateConstVal g
  else if rawGateIsNot g then !(vals.getD (rawGateSrc1 g) false)
  else (vals.getD (rawGateSrc1 g) false && vals.getD (rawGateSrc2 g) false)

/-- One pass over the gates: wire `i < |w|` is input `i`, wire `|w| + k` is gate `k`. -/
def evalGates (w : List Bool) (gates : List RawGate) : List Bool :=
  gates.foldl (fun vals g => vals ++ [gateVal vals g]) w

/-- Values of the listed wires. -/
def wireBits (vals : List Bool) (ws : List ℕ) : List Bool :=
  ws.map (fun i => vals.getD i false)

def twosStep (acc : ℤ) (b : Bool) : ℤ := (if b then 1 else 0) + 2 * acc

/-- Two's complement value of a bit list given most significant bit first. -/
def twosRev (r : List Bool) : ℤ :=
  r.tail.foldl twosStep (if r.headD false then -1 else 0)

/-- Product in `ℤ[i]` of the selected vectors. -/
def prodSel (vecs : List IntVec2) (sel : List Bool) : IntVec2 :=
  vecs.zipIdx.foldl (fun acc ve => if sel.getD ve.2 false then mulIntVec2 acc ve.1 else acc)
    oneIntVec2

/-- Output term `(h, a + b i)` of a row term. -/
def uTermOut (env : List Bool × List IntVec2) (t : URowTerm) : ℤ × IntVec2 :=
  (twosRev (wireBits env.1 t.1).reverse, prodSel env.2 (wireBits env.1 t.2))

def uRowsOut (env : List Bool × List IntVec2) (rows : List (List URowTerm)) :
    List (List (ℤ × IntVec2)) :=
  rows.map (fun row => row.map (uTermOut env))

abbrev encUTermOut : ℤ × IntVec2 → List Bool := encCat encInt encIntVec2

/-- The generator on the untyped view of a weak row system. -/
def uWeakRowGen (p : UWeakRowSystem × List Bool) : Option (List (List (ℤ × IntVec2))) :=
  if ((p.2.length == p.1.2.2.1.1) &&
      (evalGates p.2 p.1.2.2.1.2.2).getD p.1.2.2.2.1 false) = true then
    some (uRowsOut (evalGates p.2 p.1.2.2.1.2.2, p.1.2.1) p.1.2.2.2.2.2.2)
  else none

/-! ## Pure lemmas: the untyped functions agree with the typed ones -/

lemma gateVal_const (v : List Bool) (b : Bool) : gateVal v (.const b) = b := rfl

lemma gateVal_not (v : List Bool) (s : ℕ) : gateVal v (.not s) = !(v.getD s false) := rfl

lemma gateVal_and (v : List Bool) (s₁ s₂ : ℕ) :
    gateVal v (.and s₁ s₂) = (v.getD s₁ false && v.getD s₂ false) := rfl

lemma evalGates_cons (v : List Bool) (g : RawGate) (gs : List RawGate) :
    evalGates v (g :: gs) = evalGates (v ++ [gateVal v g]) gs := rfl

lemma evalGates_append (v : List Bool) (gs₁ gs₂ : List RawGate) :
    evalGates v (gs₁ ++ gs₂) = evalGates (evalGates v gs₁) gs₂ := by
  unfold evalGates; rw [List.foldl_append]

lemma evalGates_length (v : List Bool) (gs : List RawGate) :
    (evalGates v gs).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp [evalGates]
  | cons g gs ih => rw [evalGates_cons, ih]; simp; omega

lemma evalGates_getD_lt (v : List Bool) (gs : List RawGate) (i : ℕ) (hi : i < v.length) :
    (evalGates v gs).getD i false = v.getD i false := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons, ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalGates_getD_prefix (w : List Bool) (gs : List RawGate) (n i : ℕ)
    (hi : i < w.length + n) (hn : n ≤ gs.length) :
    (evalGates w gs).getD i false = (evalGates w (gs.take n)).getD i false := by
  conv_lhs => rw [← List.take_append_drop n gs, evalGates_append]
  exact evalGates_getD_lt _ _ _
    (by rw [evalGates_length, List.length_take, min_eq_left hn]; exact hi)

lemma evalGates_getD_gate (w : List Bool) (gs : List RawGate) (n : ℕ) (hn : n < gs.length) :
    (evalGates w gs).getD (w.length + n) false = gateVal (evalGates w (gs.take n)) gs[n] := by
  have hl : (evalGates w (gs.take n)).length = w.length + n := by
    rw [evalGates_length, List.length_take, min_eq_left hn.le]
  conv_lhs =>
    rw [← List.take_append_drop n gs, evalGates_append, List.drop_eq_getElem_cons hn,
      evalGates_cons]
  rw [evalGates_getD_lt _ _ _ (by simp [hl])]
  rw [← hl]
  simp [List.getD_eq_getElem?_getD]

lemma evalGates_eq_evalWire (C : BoolCircuit) (w : List Bool) (hw : w.length = C.numInputs) :
    ∀ (idx : ℕ) (h : idx < C.numInputs + C.numGates),
      (evalGates w ((List.finRange C.numGates).map fun k => gateToRaw (C.gates k))).getD idx
          false =
        C.evalWire (fun i => w.getD i.1 false) idx h := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro h
    by_cases hlt : idx < C.numInputs
    · rw [BoolCircuit.evalWire]
      simp only [hlt, ↓reduceDIte]
      exact evalGates_getD_lt _ _ _ (by omega)
    · obtain ⟨n, rfl⟩ : ∃ n, idx = C.numInputs + n := ⟨idx - C.numInputs, by omega⟩
      have hn : n < C.numGates := by omega
      have hnL : n < ((List.finRange C.numGates).map fun k => gateToRaw (C.gates k)).length := by
        simpa using hn
      have key := evalGates_getD_gate w _ n hnL
      rw [hw] at key
      rw [key]
      have hLn : ((List.finRange C.numGates).map fun k => gateToRaw (C.gates k))[n] =
          gateToRaw (C.gates ⟨n, hn⟩) := by
        rw [List.getElem_map, List.getElem_finRange]; rfl
      have hpre : ∀ i (hi : i < C.numInputs + n),
          (evalGates w (((List.finRange C.numGates).map
            fun k => gateToRaw (C.gates k)).take n)).getD i false =
            C.evalWire (fun i => w.getD i.1 false) i (by omega) := by
        intro i hi
        rw [← evalGates_getD_prefix w _ n i (by omega) hnL.le]
        exact ih i (by omega) _
      rw [hLn]
      refine Eq.trans ?_ (BoolCircuit.evalWire_gate C _ ⟨n, hn⟩).symm
      generalize C.gates ⟨n, hn⟩ = g
      cases g with
      | const b =>
        rw [show gateToRaw (Gate.const b : Gate C.numInputs n) = RawGate.const b from rfl,
          gateVal_const]
      | not src =>
        rw [show gateToRaw (Gate.not src : Gate C.numInputs n) = RawGate.not src.1 from rfl, gateVal_not,
          hpre src.1 src.2]
      | and s₁ s₂ =>
        rw [show gateToRaw (Gate.and s₁ s₂ : Gate C.numInputs n) = RawGate.and s₁.1 s₂.1 from rfl, gateVal_and,
          hpre s₁.1 s₁.2, hpre s₂.1 s₂.2]

lemma foldr_twos_ofFn : ∀ (n : ℕ) (g : Fin n → Bool) (acc : ℤ),
    (List.ofFn g).foldr (fun b a => twosStep a b) acc =
      (∑ i : Fin n, if g i then (2 : ℤ) ^ i.1 else 0) + 2 ^ n * acc
  | 0, g, acc => by simp
  | n + 1, g, acc => by
    rw [List.ofFn_succ, List.foldr_cons, foldr_twos_ofFn n, Fin.sum_univ_succ]
    have hs : ∀ i : Fin n, (if g i.succ then (2 : ℤ) ^ (i.succ : Fin (n + 1)).1 else 0) =
        2 * (if g i.succ then (2 : ℤ) ^ i.1 else 0) := by
      intro i; split_ifs <;> simp [pow_succ]; ring
    simp only [hs, ← Finset.mul_sum, twosStep, Fin.val_zero, pow_zero]
    ring

lemma twosRev_ofFn {W : ℕ} (bits : Fin W → Bool) :
    twosRev (List.ofFn bits).reverse = twosComplement bits := by
  cases W with
  | zero => simp [twosRev, twosComplement]
  | succ n =>
    have hrev : (List.ofFn bits).reverse =
        bits (Fin.last n) :: (List.ofFn fun i : Fin n => bits i.castSucc).reverse := by
      rw [List.ofFn_succ']; simp
    rw [hrev]
    unfold twosRev
    simp only [List.tail_cons, List.headD_cons, List.foldl_reverse]
    rw [foldr_twos_ofFn]
    unfold twosComplement
    rw [dif_neg (Nat.succ_ne_zero n)]
    change _ = (∑ i : Fin n, if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) -
      (if bits ⟨n, by omega⟩ then (2 : ℤ) ^ n else 0)
    have h1 : ∀ i : Fin n, bits i.castSucc = bits ⟨i.1, by omega⟩ := fun i => rfl
    have h2 : bits (Fin.last n) = bits ⟨n, by omega⟩ := rfl
    simp only [h1, h2]
    split_ifs <;> ring

lemma prodSel_ofFn {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    prodSel (List.ofFn vecs) (List.ofFn sel) = prodSelectedIntVec2 vecs sel := by
  have hz : (List.ofFn vecs).zipIdx = (List.finRange m).map (fun e => (vecs e, e.1)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  unfold prodSel prodSelectedIntVec2
  rw [hz, List.foldl_map]
  congr 1
  funext acc e
  simp [List.getD_eq_getElem?_getD]

lemma encList_map_congr_wr {α β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → β) (g : α → γ) (h : ∀ a, eb (f a) = ec (g a)) (l : List α) :
    encList eb (l.map f) = encList ec (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encList, h, ih]

lemma encList_ofFn_congr_wr {n : ℕ} {β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : Fin n → β) (g : Fin n → γ) (h : ∀ i, eb (f i) = ec (g i)) :
    encList eb (List.ofFn f) = encList ec (List.ofFn g) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact encList_map_congr_wr eb ec f g h _

lemma enc_uWeakRowGen_eq (S : WeakRowSystem) (w : List Bool) :
    encOption (encList (encList encUTermOut)) (uWeakRowGen (uWeakRowSystemOf S, w)) =
      encOption (encList encodePlanarSqrtSum) (weakRowGen (S, w)) := by
  unfold uWeakRowGen weakRowGen
  by_cases hlen : w.length = S.circuit.numInputs
  · have hev := evalGates_eq_evalWire S.circuit w hlen
    have hbeq : (w.length == S.circuit.numInputs) = true := by simp [hlen]
    simp only [uWeakRowSystemOf, hbeq, Bool.true_and, dif_pos hlen]
    rw [hev S.accWire.1 S.accWire.2]
    by_cases hacc : S.circuit.evalWire (fun i => w.getD i.1 false) S.accWire.1 S.accWire.2 = true
    · simp only [hacc, if_true, encOption]
      congr 1
      unfold uRowsOut
      rw [List.map_ofFn]
      apply encList_ofFn_congr_wr
      intro j
      simp only [Function.comp, encodePlanarSqrtSum, weakRowToPlanarSqrtSum, List.map_map]
      apply encList_map_congr_wr
      intro t
      have hbits : ∀ (n : ℕ) (g : Fin n → Fin (S.circuit.numInputs + S.circuit.numGates)),
          wireBits (evalGates w ((List.finRange S.circuit.numGates).map
              fun k => gateToRaw (S.circuit.gates k))) (List.ofFn fun b => (g b).1) =
            List.ofFn (fun b => S.circuit.evalWire (fun i => w.getD i.1 false) (g b).1 (g b).2) := by
        intro n g
        unfold wireBits
        rw [List.map_ofFn]
        congr 1
        funext b
        exact hev _ _
      simp only [Function.comp, uTermOut, uRowTermOf, hbits, twosRev_ofFn, prodSel_ofFn,
        encPlanarSqrtSumTerm]
      rfl
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte, encOption]
  · have hbeq : (w.length == S.circuit.numInputs) = false := by simp [hlen]
    simp [hbeq, hlen, uWeakRowSystemOf, encOption]

/-! ## Polynomial-time machines, bottom-up -/

/-- Change the output encoding together with the computed function. -/
lemma polyTM_retarget {α β β' : Type} {ea : α → List Bool} {eb : β → List Bool}
    {eb' : β' → List Bool} {f : α → β} {g : α → β'} (h : ∀ a, eb (f a) = eb' (g a))
    (hf : PolyTM ea eb f) : PolyTM ea eb' g := by
  obtain ⟨m⟩ := hf
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
  rw [← h a]
  exact m.outputsFun a

lemma encBits_eq_encList_bool (bs : List Bool) : encBits bs = encList encBool bs := by
  induction bs with
  | nil => simp [encBits, encPair, encList]
  | cons b t ih =>
    have hc : encBits (b :: t) = true :: b :: encBits t := by simp [encBits, encPair]
    rw [hc, ih]; simp [encList, encBool]

lemma bits_to_boolList :
    PolyTM _root_.id (encList encBool) (_root_.id : List Bool → List Bool) :=
  PolyTM.of_enc_eq (fun _ => rfl) encBits_eq_encList_bool encBits_of_bits

lemma encList_encBool_length (l : List Bool) : (encList encBool l).length = 2 * l.length + 1 := by
  induction l with
  | nil => simp [encList]
  | cons b t ih => simp only [encList, encBool, List.length_cons, List.length_append, ih,
      List.length_nil]; omega

lemma gateVal_polyTM :
    PolyTM (encProd (encList encBool) encRawGate) encBool (fun p => gateVal p.1 p.2) := by
  have hv : PolyTM (encProd (encList encBool) encRawGate) (encList encBool) Prod.fst := PolyTM.fst
  have hg : PolyTM (encProd (encList encBool) encRawGate) encRawGate Prod.snd := PolyTM.snd
  have h1 := PolyTM.comp₂ hv (PolyTM.comp' hg rawGateSrc1_polyTM)
    (PolyTM.listGetD splitEncBool false)
  have h2 := PolyTM.comp₂ hv (PolyTM.comp' hg rawGateSrc2_polyTM)
    (PolyTM.listGetD splitEncBool false)
  have hnot := PolyTM.comp' h1 PolyTM.bnot
  have hand := PolyTM.comp₂ h1 h2 PolyTM.band
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite (PolyTM.comp' hg rawGateIsConst_polyTM) (PolyTM.comp' hg rawGateConstVal_polyTM)
      (PolyTM.ite (PolyTM.comp' hg rawGateIsNot_polyTM) hnot hand))

def evalStep (q : Unit × List Bool × RawGate) : List Bool := q.2.1 ++ [gateVal q.2.1 q.2.2]

lemma evalStep_polyTM :
    PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd (encList encBool) encRawGate))
      (encList encBool) evalStep := by
  have hs : PolyTM
      (encProd (fun _ : Unit => ([] : List Bool)) (encProd (encList encBool) encRawGate))
      (encProd (encList encBool) encRawGate) Prod.snd :=
    PolyTM.snd (eb := fun _ : Unit => ([] : List Bool))
      (ec := encProd (encList encBool) encRawGate)
  have hv := PolyTM.comp' hs (PolyTM.fst (eb := encList encBool) (ec := encRawGate))
  have hb := PolyTM.comp' hs gateVal_polyTM
  have hsing := PolyTM.comp₂ hb (PolyTM.listNil _ encBool) (PolyTM.listCons encBool)
  have h := PolyTM.comp₂ hv hsing (PolyTM.listAppend encBool)
  exact h

lemma evalGates_polyTM :
    PolyTM (encProd (encList encBool) (encList encRawGate)) (encList encBool)
      (fun p => evalGates p.1 p.2) := by
  refine PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listFoldl_on (eg := encProd (encList encBool) (encList encRawGate))
      (ea := fun _ : Unit => ([] : List Bool)) splitEncRawGate (fa := fun _ => ())
      (fs₀ := Prod.fst) (fl := Prod.snd)
      (PolyTM.const _ _ ()) PolyTM.fst PolyTM.snd evalStep_polyTM
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) ?_)
  intro x k hk
  change (encList encBool (evalGates x.1 (x.2.take k))).length ≤ _
  rw [encList_encBool_length, evalGates_length, List.length_take]
  have h1 := encList_length_ge encBool x.1
  have h2 := encList_length_ge encRawGate x.2
  have h3 := left_le_encProd_length (encList encBool) (encList encRawGate) x
  have h4 := right_le_encProd_length (encList encBool) (encList encRawGate) x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

lemma wireBits_polyTM :
    PolyTM (encProd (encList encBool) (encList encNat)) (encList encBool)
      (fun p => wireBits p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listMap (f := fun (vals : List Bool) (i : ℕ) => vals.getD i false) splitEncNat
      (PolyTM.listGetD splitEncBool false))

lemma twosStep_natAbs_lt (a : ℤ) (b : Bool) (n : ℕ) (h : a.natAbs < 2 ^ n) :
    (twosStep a b).natAbs < 2 ^ (n + 1) := by
  unfold twosStep
  have h1 := Int.natAbs_add_le (if b then (1 : ℤ) else 0) (2 * a)
  have h2 : (2 * a).natAbs = 2 * a.natAbs := by rw [Int.natAbs_mul]; rfl
  have h3 : (if b then (1 : ℤ) else 0).natAbs ≤ 1 := by cases b <;> simp
  rw [pow_succ]; omega

lemma foldl_twosStep_natAbs_lt : ∀ (l : List Bool) (a : ℤ) (n : ℕ), a.natAbs < 2 ^ n →
    (l.foldl twosStep a).natAbs < 2 ^ (n + l.length)
  | [], a, n, h => by simpa using h
  | b :: t, a, n, h => by
    have := foldl_twosStep_natAbs_lt t (twosStep a b) (n + 1) (twosStep_natAbs_lt a b n h)
    rw [List.foldl_cons, List.length_cons, show n + (t.length + 1) = n + 1 + t.length by omega]
    exact this

def twosStepU (q : Unit × ℤ × Bool) : ℤ := twosStep q.2.1 q.2.2

lemma twosStepU_polyTM :
    PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd encInt encBool)) encInt
      twosStepU := by
  have hs : PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd encInt encBool))
      (encProd encInt encBool) Prod.snd :=
    PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd encInt encBool)
  have ha := PolyTM.comp' hs (PolyTM.fst (eb := encInt) (ec := encBool))
  have hb := PolyTM.comp' hs (PolyTM.snd (eb := encInt) (ec := encBool))
  have hbit := PolyTM.ite hb (PolyTM.const _ encInt 1) (PolyTM.const _ encInt 0)
  have h2a := PolyTM.comp₂ (PolyTM.const _ encInt 2) ha PolyTM.intMul
  have h := PolyTM.comp₂ hbit h2a PolyTM.intAdd
  exact h

lemma twosRev_polyTM : PolyTM (encList encBool) encInt twosRev := by
  have hinit : PolyTM (encList encBool) encInt
      (fun r : List Bool => if r.headD false then (-1 : ℤ) else 0) :=
    PolyTM.ite (PolyTM.listHeadD splitEncBool false) (PolyTM.const _ encInt (-1))
      (PolyTM.const _ encInt 0)
  refine PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listFoldl_on (ea := fun _ : Unit => ([] : List Bool)) splitEncBool
      (fa := fun _ => ()) (PolyTM.const _ _ ()) hinit (PolyTM.listTail splitEncBool)
      twosStepU_polyTM (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_)
  intro r k hk
  change (encInt ((r.tail.take k).foldl twosStep (if r.headD false then -1 else 0))).length ≤ _
  have h0 : (if r.headD false then (-1 : ℤ) else 0).natAbs < 2 ^ 1 := by split_ifs <;> simp
  have h1 := foldl_twosStep_natAbs_lt (r.tail.take k) _ 1 h0
  have h2 := natBitLen_le_of_lt_two_pow (by omega) h1
  have h3 := encNat_length_le
    ((r.tail.take k).foldl twosStep (if r.headD false then -1 else 0)).natAbs
  have h4 : (r.tail.take k).length ≤ r.length := by
    rw [List.length_take, List.length_tail]; omega
  have h5 := encList_length_ge encBool r
  rw [encInt_length_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

lemma vecPair_polyTM :
    PolyTM encIntVec2 (fun p : ℤ × ℤ => encInt p.1 ++ encInt p.2)
      (fun u : IntVec2 => (u.a, u.b)) :=
  PolyTM.reindex (fun _ => rfl)

lemma vecA_polyTM : PolyTM encIntVec2 encInt IntVec2.a := by
  have h := PolyTM.comp' vecPair_polyTM (splitEncInt.fst_concat (eb := encInt))
  exact h

lemma vecB_polyTM : PolyTM encIntVec2 encInt IntVec2.b := by
  have h := PolyTM.comp' vecPair_polyTM (splitEncInt.snd_concat (eb := encInt))
  exact h

lemma mulIntVec2_polyTM :
    PolyTM (encProd encIntVec2 encIntVec2) encIntVec2 (fun p => mulIntVec2 p.1 p.2) := by
  have hu : PolyTM (encProd encIntVec2 encIntVec2) encIntVec2 Prod.fst := PolyTM.fst
  have hv : PolyTM (encProd encIntVec2 encIntVec2) encIntVec2 Prod.snd := PolyTM.snd
  have ua := PolyTM.comp' hu vecA_polyTM
  have ub := PolyTM.comp' hu vecB_polyTM
  have va := PolyTM.comp' hv vecA_polyTM
  have vb := PolyTM.comp' hv vecB_polyTM
  have ha := PolyTM.comp₂ (PolyTM.comp₂ ua va PolyTM.intMul) (PolyTM.comp₂ ub vb PolyTM.intMul)
    PolyTM.intSub
  have hb := PolyTM.comp₂ (PolyTM.comp₂ ua vb PolyTM.intMul) (PolyTM.comp₂ ub va PolyTM.intMul)
    PolyTM.intAdd
  refine polyTM_retarget ?_ (PolyTM.concat ha hb)
  intro p
  rfl

/-- Size of a vector, submultiplicative under the product in `ℤ[i]`. -/
def nrm (u : IntVec2) : ℕ := u.a.natAbs + u.b.natAbs

lemma nrm_mul_le (u v : IntVec2) : nrm (mulIntVec2 u v) ≤ nrm u * nrm v := by
  have h1 := Int.natAbs_sub_le (u.a * v.a) (u.b * v.b)
  have h2 := Int.natAbs_add_le (u.a * v.b) (u.b * v.a)
  simp only [Int.natAbs_mul] at h1 h2
  have h3 : nrm u * nrm v =
      u.a.natAbs * v.a.natAbs + u.b.natAbs * v.b.natAbs +
        (u.a.natAbs * v.b.natAbs + u.b.natAbs * v.a.natAbs) := by
    unfold nrm; ring
  rw [h3]
  exact Nat.add_le_add h1 h2

def prodStep (q : List Bool × IntVec2 × (IntVec2 × ℕ)) : IntVec2 :=
  if q.1.getD q.2.2.2 false then mulIntVec2 q.2.1 q.2.2.1 else q.2.1

lemma prodStep_bits (sel : List Bool) (acc : IntVec2) (ve : IntVec2 × ℕ) :
    natBitLen (nrm (prodStep (sel, acc, ve))) ≤ natBitLen (nrm acc) + natBitLen (nrm ve.1) := by
  simp only [prodStep]
  split_ifs
  · exact (natBitLen_mono' (nrm_mul_le _ _)).trans (natBitLen_mul_le' _ _)
  · omega

lemma foldl_prodStep_bits (sel : List Bool) : ∀ (l : List (IntVec2 × ℕ)) (acc : IntVec2),
    natBitLen (nrm (l.foldl (fun s ve => prodStep (sel, s, ve)) acc)) ≤
      natBitLen (nrm acc) + (l.map (fun ve => natBitLen (nrm ve.1))).sum
  | [], acc => by simp
  | ve :: t, acc => by
    have h1 := foldl_prodStep_bits sel t (prodStep (sel, acc, ve))
    have h2 := prodStep_bits sel acc ve
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

lemma sum_map_take_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (k : ℕ), ((l.take k).map f).sum ≤ (l.map f).sum
  | [], k => by simp
  | a :: t, 0 => by simp
  | a :: t, k + 1 => by
    have := sum_map_take_le f t k
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

lemma natBitLen_nrm_le (u : IntVec2) : natBitLen (nrm u) ≤ (encIntVec2 u).length := by
  unfold nrm encIntVec2
  rw [List.length_append, encInt_length_eq, encInt_length_eq]
  have h1 := natBitLen_add_le' u.a.natAbs u.b.natAbs
  have h2 := natBitLen_le_encNat_length u.a.natAbs
  have h3 := natBitLen_le_encNat_length u.b.natAbs
  omega

lemma encIntVec2_length_le (u : IntVec2) :
    (encIntVec2 u).length ≤ 4 * natBitLen (nrm u) + 4 := by
  have h3 : natBitLen u.a.natAbs ≤ natBitLen (nrm u) := natBitLen_mono' (by unfold nrm; omega)
  have h4 : natBitLen u.b.natAbs ≤ natBitLen (nrm u) := natBitLen_mono' (by unfold nrm; omega)
  unfold encIntVec2
  rw [List.length_append, encInt_length_eq, encInt_length_eq]
  have h1 := encNat_length_le u.a.natAbs
  have h2 := encNat_length_le u.b.natAbs
  omega

lemma prodStep_polyTM :
    PolyTM (encProd (encList encBool) (encProd encIntVec2 (encCat encIntVec2 encNat)))
      encIntVec2 prodStep := by
  have hsel : PolyTM (encProd (encList encBool) (encProd encIntVec2 (encCat encIntVec2 encNat)))
      (encList encBool) Prod.fst := PolyTM.fst
  have hr : PolyTM (encProd (encList encBool) (encProd encIntVec2 (encCat encIntVec2 encNat)))
      (encProd encIntVec2 (encCat encIntVec2 encNat)) Prod.snd := PolyTM.snd
  have hacc := PolyTM.comp' hr
    (PolyTM.fst (eb := encIntVec2) (ec := encCat encIntVec2 encNat))
  have hve := PolyTM.comp' hr
    (PolyTM.snd (eb := encIntVec2) (ec := encCat encIntVec2 encNat))
  have hv := PolyTM.comp' hve (splitEncIntVec2.fst_concat (eb := encNat))
  have hi := PolyTM.comp' hve (splitEncIntVec2.snd_concat (eb := encNat))
  have hc := PolyTM.comp₂ hsel hi (PolyTM.listGetD splitEncBool false)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.ite hc (PolyTM.comp₂ hacc hv mulIntVec2_polyTM) hacc)

lemma prodSel_polyTM :
    PolyTM (encProd (encList encIntVec2) (encList encBool)) encIntVec2
      (fun p => prodSel p.1 p.2) := by
  have hfl : PolyTM (encProd (encList encIntVec2) (encList encBool))
      (encList (encCat encIntVec2 encNat)) (fun p => p.1.zipIdx) :=
    PolyTM.comp' (PolyTM.fst (eb := encList encIntVec2) (ec := encList encBool))
      (PolyTM.listZipIdx splitEncIntVec2)
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hfl
  refine PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listFoldl_on (splitEncIntVec2.append splitEncNat) (fa := Prod.snd) PolyTM.snd
      (PolyTM.const _ encIntVec2 oneIntVec2) hfl prodStep_polyTM
      (Polynomial.C 4 * Q + Polynomial.C 8) ?_)
  intro x k hk
  have h1 := foldl_prodStep_bits x.2 (x.1.zipIdx.take k) oneIntVec2
  have h2 := sum_map_take_le (fun ve : IntVec2 × ℕ => natBitLen (nrm ve.1)) x.1.zipIdx k
  have h3 := encList_sum_ge (encCat encIntVec2 encNat)
    (fun ve : IntVec2 × ℕ => natBitLen (nrm ve.1)) x.1.zipIdx
    (fun ve _ => (natBitLen_nrm_le ve.1).trans (by simp [encCat]))
  have h4 : (encList (encCat encIntVec2 encNat) x.1.zipIdx).length ≤ Q.eval _ := hQ x
  have h5 := encIntVec2_length_le
    ((x.1.zipIdx.take k).foldl (fun s ve => prodStep (x.2, s, ve)) oneIntVec2)
  have h6 : natBitLen (nrm oneIntVec2) ≤ 1 :=
    natBitLen_le_of_lt_two_pow (le_refl 1) (by simp [nrm, oneIntVec2])
  refine le_trans h5 ?_
  change _ ≤ (Polynomial.C 4 * Q + Polynomial.C 8).eval
    (encProd (encList encIntVec2) (encList encBool) x).length
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
  omega

abbrev encEnv : List Bool × List IntVec2 → List Bool :=
  encProd (encList encBool) (encList encIntVec2)

lemma uTermOut_polyTM :
    PolyTM (encProd encEnv encURowTerm) encUTermOut (fun p => uTermOut p.1 p.2) := by
  have he : PolyTM (encProd encEnv encURowTerm) encEnv Prod.fst := PolyTM.fst
  have ht : PolyTM (encProd encEnv encURowTerm) encURowTerm Prod.snd := PolyTM.snd
  have hvals := PolyTM.comp' he (PolyTM.fst (eb := encList encBool) (ec := encList encIntVec2))
  have hvecs := PolyTM.comp' he (PolyTM.snd (eb := encList encBool) (ec := encList encIntVec2))
  have hcw := PolyTM.comp' ht ((splitEncList splitEncNat).fst_concat (eb := encList encNat))
  have haw := PolyTM.comp' ht ((splitEncList splitEncNat).snd_concat (eb := encList encNat))
  have hcb := PolyTM.comp₂ hvals hcw wireBits_polyTM
  have hab := PolyTM.comp₂ hvals haw wireBits_polyTM
  have hh := PolyTM.comp' (PolyTM.comp' hcb (PolyTM.listReverse splitEncBool)) twosRev_polyTM
  have hp := PolyTM.comp₂ hvecs hab prodSel_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hh hp)

lemma uRowsOut_polyTM :
    PolyTM (encProd encEnv (encList (encList encURowTerm))) (encList (encList encUTermOut))
      (fun p => uRowsOut p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listMap
      (f := fun (env : List Bool × List IntVec2) (row : List URowTerm) => row.map (uTermOut env))
      (splitEncList splitEncURowTerm)
      (PolyTM.listMap (f := uTermOut) splitEncURowTerm uTermOut_polyTM))

/-! ### Projections of the untyped weak row system -/

def encT5 (r : ℕ × List (List URowTerm)) : List Bool :=
  encNat r.1 ++ encList (encList encURowTerm) r.2

def encT4 (r : ℕ × ℕ × List (List URowTerm)) : List Bool := encNat r.1 ++ encT5 r.2

def encT3 (r : ℕ × ℕ × ℕ × List (List URowTerm)) : List Bool := encNat r.1 ++ encT4 r.2

def encCircU (c : ℕ × ℕ × List RawGate) : List Bool :=
  encNat c.1 ++ (encNat c.2.1 ++ encList encRawGate c.2.2)

def encT2 (r : (ℕ × ℕ × List RawGate) × ℕ × ℕ × ℕ × List (List URowTerm)) : List Bool :=
  encCircU r.1 ++ encT3 r.2

def encT1 (r : List IntVec2 × (ℕ × ℕ × List RawGate) × ℕ × ℕ × ℕ × List (List URowTerm)) :
    List Bool :=
  encList encIntVec2 r.1 ++ encT2 r.2

lemma t1_polyTM : PolyTM encUWeakRowSystem encT1 Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncNat.snd_concat (eb := encT1))

lemma vecs_polyTM : PolyTM encT1 (encList encIntVec2) Prod.fst :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    ((splitEncList splitEncIntVec2).fst_concat (eb := encT2))

lemma t2_polyTM : PolyTM encT1 encT2 Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    ((splitEncList splitEncIntVec2).snd_concat (eb := encT2))

lemma splitEncCircU : HasPolySplitter encCircU :=
  HasPolySplitter.of_map (fun c : ℕ × ℕ × List RawGate => (c.1, (c.2.1, c.2.2)))
    (fun _ => rfl) (splitEncNat.append (splitEncNat.append (splitEncList splitEncRawGate)))

lemma circ_polyTM : PolyTM encT2 encCircU Prod.fst :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncCircU.fst_concat (eb := encT3))

lemma t3_polyTM : PolyTM encT2 encT3 Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncCircU.snd_concat (eb := encT3))

lemma acc_polyTM : PolyTM encT3 encNat Prod.fst :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncNat.fst_concat (eb := encT4))

lemma t4_polyTM : PolyTM encT3 encT4 Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncNat.snd_concat (eb := encT4))

lemma t5_polyTM : PolyTM encT4 encT5 Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl) (splitEncNat.snd_concat (eb := encT5))

lemma rows_polyTM : PolyTM encT5 (encList (encList encURowTerm)) Prod.snd :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    (splitEncNat.snd_concat (eb := encList (encList encURowTerm)))

lemma numInputs_polyTM : PolyTM encCircU encNat Prod.fst :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    (splitEncNat.fst_concat
      (eb := fun q : ℕ × List RawGate => encNat q.1 ++ encList encRawGate q.2))

lemma gates_polyTM : PolyTM encCircU (encList encRawGate) (fun c => c.2.2) :=
  PolyTM.comp'
    (PolyTM.of_enc_eq (ea' := encCircU) (fun _ => rfl) (fun _ => rfl)
      (splitEncNat.snd_concat
        (eb := fun q : ℕ × List RawGate => encNat q.1 ++ encList encRawGate q.2)))
    (splitEncNat.snd_concat (eb := encList encRawGate))

lemma uWeakRowGen_polyTM :
    PolyTM (encProd encUWeakRowSystem (encList encBool))
      (encOption (encList (encList encUTermOut))) uWeakRowGen := by
  have hu : PolyTM (encProd encUWeakRowSystem (encList encBool)) encUWeakRowSystem Prod.fst :=
    PolyTM.fst
  have hw : PolyTM (encProd encUWeakRowSystem (encList encBool)) (encList encBool) Prod.snd :=
    PolyTM.snd
  have h1 := PolyTM.comp' hu t1_polyTM
  have hvecs := PolyTM.comp' h1 vecs_polyTM
  have h2 := PolyTM.comp' h1 t2_polyTM
  have hcirc := PolyTM.comp' h2 circ_polyTM
  have hni := PolyTM.comp' hcirc numInputs_polyTM
  have hgates := PolyTM.comp' hcirc gates_polyTM
  have h3 := PolyTM.comp' h2 t3_polyTM
  have hacc := PolyTM.comp' h3 acc_polyTM
  have hrows := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' h3 t4_polyTM) t5_polyTM) rows_polyTM
  have hvals := PolyTM.comp₂ hw hgates evalGates_polyTM
  have hlen := PolyTM.comp' hw (PolyTM.listLen splitEncBool)
  have hc := PolyTM.comp₂ (PolyTM.comp₂ hlen hni PolyTM.natBeq)
    (PolyTM.comp₂ hvals hacc (PolyTM.listGetD splitEncBool false)) PolyTM.band
  have henv := PolyTM.pair hvals hvecs
  have hout := PolyTM.comp' (PolyTM.comp₂ henv hrows uRowsOut_polyTM) (PolyTM.some _)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite hc hout (PolyTM.const _ _ none))

end WeakRowNP

open WeakRowNP

theorem weakRowGen_polyTM :
    PolyTM (encProd encodeWeakRowSystem _root_.id) (encOption (encList encodePlanarSqrtSum))
      weakRowGen := by
  have hin : PolyTM (encProd encodeWeakRowSystem _root_.id)
      (encProd encUWeakRowSystem (encList encBool))
      (Prod.map uWeakRowSystemOf (_root_.id : List Bool → List Bool)) :=
    PolyTM.prodMap (PolyTM.reindex encodeWeakRowSystem_eq_u) bits_to_boolList
  refine polyTM_retarget ?_ (PolyTM.comp' hin uWeakRowGen_polyTM)
  intro p
  exact enc_uWeakRowGen_eq p.1 p.2

theorem inNPOracleTM_of_weakRow {α : Type} {ea : α → List Bool} {A : α → Prop}
    (f : α → WeakRowSystem) (hf : PolyTM ea encodeWeakRowSystem f)
    (P : Polynomial ℕ) (hP : ∀ x, (f x).circuit.numInputs ≤ P.eval (ea x).length)
    (hA : ∀ x, A x ↔ (f x).Accepted) :
    InNPOracleTM ea encodePlanarSqrtSum A PlanarSqrtSum.Accepted :=
  ⟨{ gen := fun p => weakRowGen (f p.1, p.2)
     polyTime := PolyTM.of_eq (fun _ => rfl)
       (PolyTM.comp (PolyTM.prodMap hf (PolyTM.id _root_.id)) weakRowGen_polyTM)
     bound := P
     sound := fun x w qs h hq => (hA x).mpr (weakRowGen_sound (f x) w qs h hq)
     complete := fun x hx => by
       obtain ⟨w, hw, qs, hgen, hq⟩ := weakRowGen_complete (f x) ((hA x).mp hx)
       exact ⟨w, hw ▸ hP x, qs, hgen, hq⟩ }⟩

end ConnLean

#print axioms ConnLean.weakRowGen_polyTM
#print axioms ConnLean.weakRowGen_sound
#print axioms ConnLean.weakRowGen_complete
#print axioms ConnLean.inNPOracleTM_of_weakRow
