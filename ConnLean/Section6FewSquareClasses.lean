import ConnLean.Section6Spec
import ConnLean.TM2Main
import ConnLean.TM2Std
import ConnLean.TM2LowerAlg
import ConnLean.TM2Upper
import ConnLean.Consequences
import ConnLean.ExactZero
import ConnLean.UpperBound

/-!
# Appendix E Corollary 52 (`cor:few-square-classes`) in `Turing.TM2ComputableInPolyTime`

Formalizes Appendix E Corollary 52 of *The Complexity of Connecting Polygons*:
- `corollary_52_few_square_classes_in_np_tm`: for every fixed `c : ℕ`, `CONN` restricted to
  instances whose squared boundary-edge lengths generate a subgroup of `ℚˣ / (ℚˣ)²` of size
  `≤ N^c` (equivalently rank `≤ c log₂ N`, where `N = (encodeConn inst).length`) belongs to
  `InNPTM encodeConn`.
- `corollary_52_few_square_classes_rank_in_np_tm`: exact `edgeSquareClassRank ≤ c * log₂ N` form.
- `corollary_52_rational_edges_in_np_tm`: `CONN` restricted to rational edge lengths (`c = 0`)
  belongs to `InNPTM encodeConn`.
-/

namespace ConnLean

namespace FewSqInternal

private structure LocalNPVerifierTM {α : Type} (ea : α → List Bool) (L : α → Prop) where
  verify : α × List Bool → Bool
  polyTime : Turing.TM2ComputableInPolyTime (fun p => encPair (ea p.1) p.2) encBool verify
  C : ℕ
  d : ℕ
  correct : ∀ x : α,
    L x ↔ ∃ w : List Bool, w.length ≤ C * ((ea x).length + 1) ^ d ∧ verify (x, w) = true

private def InNP_TM {α : Type} (ea : α → List Bool) (L : α → Prop) : Prop :=
  Nonempty (LocalNPVerifierTM ea L)

private lemma polyTM_natPowConst : ∀ (d : ℕ), PolyTM encNat encNat (fun n => n ^ d)
  | 0 => PolyTM.const encNat encNat 1
  | d + 1 =>
    PolyTM.of_eq (fun n => (pow_succ' n d).symm)
      (PolyTM.comp₂ (PolyTM.id encNat) (polyTM_natPowConst d) PolyTM.natMul)

private lemma polyTM_boundFn (C d : ℕ) :
    PolyTM encNat encNat (fun n => C * (n + 1) ^ d) := by
  have h1 : PolyTM encNat encNat (fun n => (n + 1) ^ d) :=
    PolyTM.comp PolyTM.natSucc (polyTM_natPowConst d)
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.const encNat encNat C) h1 PolyTM.natMul)

private lemma to_inNPTM {α : Type} {ea : α → List Bool} {L : α → Prop}
    (h : InNP_TM ea L) : ConnLean.InNPTM ea L := by
  obtain ⟨V⟩ := h
  let boundCheck : α × List Bool → Bool := fun p =>
    decide (p.2.length ≤ V.C * ((ea p.1).length + 1) ^ V.d)
  have hFst : PolyTM (encProd ea _root_.id) ea Prod.fst := PolyTM.fst
  have hSnd : PolyTM (encProd ea _root_.id) _root_.id Prod.snd := PolyTM.snd
  have hLenW0 := PolyTM.comp hSnd (PolyTM.encLen _root_.id)
  have hLenW : PolyTM (encProd ea _root_.id) encNat (fun p : α × List Bool => p.2.length) :=
    PolyTM.of_eq (fun _ => rfl) hLenW0
  have hLenX0 := PolyTM.comp hFst (PolyTM.encLen ea)
  have hLenX : PolyTM (encProd ea _root_.id) encNat (fun p : α × List Bool => (ea p.1).length) :=
    PolyTM.of_eq (fun _ => rfl) hLenX0
  have hRhs0 := PolyTM.comp hLenX (polyTM_boundFn V.C V.d)
  have hRhs : PolyTM (encProd ea _root_.id) encNat
      (fun p : α × List Bool => V.C * ((ea p.1).length + 1) ^ V.d) :=
    PolyTM.of_eq (fun _ => rfl) hRhs0
  have hBound : PolyTM (encProd ea _root_.id) encBool boundCheck :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hLenW hRhs PolyTM.natBle)
  have hVer : PolyTM (encProd ea _root_.id) encBool V.verify := ⟨V.polyTime⟩
  have hComb : PolyTM (encProd ea _root_.id) encBool (fun p => boundCheck p && V.verify p) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hBound hVer PolyTM.band)
  refine ⟨{
    verify := fun p => boundCheck p && V.verify p
    polyTime := hComb
    bound := Polynomial.C V.C * (Polynomial.X + 1) ^ V.d
    sound := fun x w hw => by
      simp only [boundCheck, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact (V.correct x).mpr ⟨w, hw.1, hw.2⟩
    complete := fun x hx => by
      obtain ⟨w, hw, hv⟩ := (V.correct x).mp hx
      refine ⟨w, ?_, ?_⟩
      · simpa using hw
      · simp [boundCheck, hw, hv] }⟩


section PolyDecoders

/-- Upper bound `P.eval n ≤ C * (n + 1) ^ d` for any `P : Polynomial ℕ`. -/
lemma poly_eval_le_C_mul_pow (P : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, P.eval n ≤ C * (n + 1) ^ d := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨C₁, d₁, h₁⟩
    rcases hq with ⟨C₂, d₂, h₂⟩
    refine ⟨C₁ + C₂, max d₁ d₂, fun n => ?_⟩
    simp only [Polynomial.eval_add]
    have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc p.eval n + q.eval n
        ≤ C₁ * (n + 1) ^ d₁ + C₂ * (n + 1) ^ d₂ := Nat.add_le_add (h₁ n) (h₂ n)
      _ ≤ C₁ * (n + 1) ^ max d₁ d₂ + C₂ * (n + 1) ^ max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left C₁ h1) (Nat.mul_le_mul_left C₂ h2)
      _ = (C₁ + C₂) * (n + 1) ^ max d₁ d₂ := by ring
  | monomial k c =>
    refine ⟨c, k, fun n => ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ n) k)

/-- `encList encBool w = encPair w []`. -/
lemma encList_encBool_eq_encPair (w : List Bool) :
    encList encBool w = encPair w [] := by
  induction w with
  | nil => rfl
  | cons b t ih => simp [encList, encBool, encPair, ih]

lemma encList_encBool_length (w : List Bool) :
    (encList encBool w).length = 2 * w.length + 1 := by
  rw [encList_encBool_eq_encPair, encPair_length]; simp

/-- Convert a raw bitstring `_root_.id` to `encList encBool` in `PolyTM`. -/
lemma PolyTM.bitsToEncListBool : PolyTM _root_.id (encList encBool) _root_.id := by
  have h := PolyTM.pair (PolyTM.id _root_.id) (PolyTM.const _root_.id _root_.id [])
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun w => ?_⟩⟩
  simpa [encList_encBool_eq_encPair] using m.outputsFun w

/-- Convert `encList encBool` to raw bitstring `_root_.id` in `PolyTM`. -/
lemma PolyTM.encListBoolToBits : PolyTM (encList encBool) _root_.id _root_.id := by
  have h := PolyTM.fst (eb := _root_.id) (ec := fun _ : Unit => ([] : List Bool))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun w => ?_⟩⟩
  simpa [encList_encBool_eq_encPair] using m.outputsFun (w, ())

/-- Step function for decoding `encPair a rest`:
state is `(done : Bool, ok : Bool, revAcc : List Bool, rem : List Bool)`. -/
def decPairStep (s : (Bool × Bool) × (List Bool × List Bool)) :
    (Bool × Bool) × (List Bool × List Bool) :=
  if s.1.1 then s
  else match s.2.2 with
  | [] => ((true, false), (s.2.1, []))
  | false :: rest => ((true, true), (s.2.1, rest))
  | true :: b :: rest => ((false, true), (b :: s.2.1, rest))
  | true :: [] => ((true, false), (s.2.1, []))

/-- Decode `encPair a rest` from an arbitrary bitstring, returning `some (a, rest)` or `none`. -/
def decPair (w : List Bool) : Option (List Bool × List Bool) :=
  let st := decPairStep^[w.length] ((false, true), ([], w))
  if st.1.1 && st.1.2 then some (st.2.1.reverse, st.2.2) else none

lemma decPairStep_spec :
    ∀ (a rest acc : List Bool) (k : ℕ), a.length + 1 ≤ k →
      decPairStep^[k] ((false, true), (acc, encPair a rest)) =
        ((true, true), (a.reverse ++ acc, rest)) := by
  intro a
  induction a with
  | nil =>
    intro rest acc k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : decPairStep ((false, true), (acc, encPair [] rest)) = ((true, true), (acc, rest)) := by
      simp [decPairStep, encPair]
    rw [hstep]
    clear hk
    induction k' with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply]; exact ih
  | cons b t ih =>
    intro rest acc k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : decPairStep ((false, true), (acc, encPair (b :: t) rest)) =
        ((false, true), (b :: acc, encPair t rest)) := by
      simp [decPairStep, encPair]
    rw [hstep, ih rest (b :: acc) k' (by simp at hk; omega)]
    simp [List.reverse_cons, List.append_assoc]

lemma decPair_encPair (a b : List Bool) : decPair (encPair a b) = some (a, b) := by
  unfold decPair
  have hlen : a.length + 1 ≤ (encPair a b).length := by
    rw [encPair_length]; omega
  rw [decPairStep_spec a b [] (encPair a b).length hlen]
  simp

lemma decPairStep_len_le :
    ∀ (k : ℕ) (s : (Bool × Bool) × (List Bool × List Bool)),
      let s' := decPairStep^[k] s
      s'.2.1.length + s'.2.2.length ≤ s.2.1.length + s.2.2.length := by
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have h1 := ih (decPairStep s)
    have h2 : (decPairStep s).2.1.length + (decPairStep s).2.2.length ≤
        s.2.1.length + s.2.2.length := by
      rcases s with ⟨⟨done, ok⟩, ⟨acc, rem⟩⟩
      cases done with
      | true => simp [decPairStep]
      | false =>
        cases rem with
        | nil => simp [decPairStep]
        | cons x xs =>
          cases x with
          | false => simp [decPairStep]
          | true =>
            cases xs with
            | nil => simp [decPairStep]
            | cons y ys => simp [decPairStep]; omega
    omega

private lemma decPair_len_sum {w a rest : List Bool} (h : decPair w = some (a, rest)) :
    2 * a.length + 1 + rest.length ≤ w.length := by
  have hinv : ∀ (k : ℕ) (s : (Bool × Bool) × (List Bool × List Bool)),
      let s' := decPairStep^[k] s
      2 * s'.2.1.length + (if s'.1.1 && s'.1.2 then 1 else 0) + s'.2.2.length ≤
        2 * s.2.1.length + (if s.1.1 && s.1.2 then 1 else 0) + s.2.2.length := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply]
      have h1 := ih (decPairStep s)
      have h2 : 2 * (decPairStep s).2.1.length + (if (decPairStep s).1.1 && (decPairStep s).1.2 then 1 else 0) + (decPairStep s).2.2.length ≤
          2 * s.2.1.length + (if s.1.1 && s.1.2 then 1 else 0) + s.2.2.length := by
        rcases s with ⟨⟨done, ok⟩, ⟨acc, rem⟩⟩
        cases done with
        | true => simp [decPairStep]
        | false =>
          cases rem with
          | nil => simp [decPairStep]
          | cons x xs =>
            cases x with
            | false => simp [decPairStep]; omega
            | true =>
              cases xs with
              | nil => simp [decPairStep]
              | cons y ys => simp [decPairStep]; omega
      omega
  unfold decPair at h
  dsimp only at h
  split_ifs at h with hok
  injection h with hpair
  have h1 : (decPairStep^[w.length] ((false, true), ([], w))).2.1.reverse = a := congrArg Prod.fst hpair
  have h2 : (decPairStep^[w.length] ((false, true), ([], w))).2.2 = rest := congrArg Prod.snd hpair
  have hle := hinv w.length ((false, true), ([], w))
  simp only [hok, ↓reduceIte, Bool.false_and, Bool.false_eq_true, List.length_nil,
    Nat.mul_zero, Nat.zero_add] at hle
  rw [← h1, ← h2, List.length_reverse]
  exact hle

lemma decPair_polyTM : PolyTM _root_.id (encOption (encProd _root_.id _root_.id)) decPair := by
  let S := (Bool × Bool) × (List Bool × List Bool)
  let es : S → List Bool := encProd (encProd encBool encBool) (encProd _root_.id _root_.id)
  have hstep : PolyTM es es decPairStep := by
    have hdone : PolyTM es encBool (fun s => s.1.1) := PolyTM.fst_of PolyTM.fst
    have hrem : PolyTM es _root_.id (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hacc : PolyTM es _root_.id (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hremEmpty : PolyTM es encBool (fun s => s.2.2.isEmpty) := PolyTM.isNil_bits hrem
    have hremHead : PolyTM es encBool (fun s => s.2.2.headD false) := PolyTM.headD_bits false hrem
    have hremTail : PolyTM es _root_.id (fun s => s.2.2.tail) := PolyTM.tail_bits hrem
    have hremTailEmpty : PolyTM es encBool (fun s => s.2.2.tail.isEmpty) := PolyTM.isNil_bits hremTail
    have hremTailHead : PolyTM es encBool (fun s => s.2.2.tail.headD false) := PolyTM.headD_bits false hremTail
    have hremTail2 : PolyTM es _root_.id (fun s => s.2.2.tail.tail) := PolyTM.tail_bits hremTail
    have hFail : PolyTM es es (fun s => ((true, false), (s.2.1, []))) :=
      PolyTM.pair (PolyTM.const es (encProd encBool encBool) (true, false))
        (PolyTM.pair hacc (PolyTM.const es _root_.id []))
    have hFalseCase : PolyTM es es (fun s => ((true, true), (s.2.1, s.2.2.tail))) :=
      PolyTM.pair (PolyTM.const es (encProd encBool encBool) (true, true))
        (PolyTM.pair hacc hremTail)
    have hConsAcc : PolyTM es _root_.id (fun s => s.2.2.tail.headD false :: s.2.1) :=
      PolyTM.append_bits
        (PolyTM.comp hremTailHead
          (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := fun b => [b]) (fun _ => rfl)))
        hacc
    have hTrueCons : PolyTM es es (fun s => ((false, true), (s.2.2.tail.headD false :: s.2.1, s.2.2.tail.tail))) :=
      PolyTM.pair (PolyTM.const es (encProd encBool encBool) (false, true))
        (PolyTM.pair hConsAcc hremTail2)
    have hTrueCase := PolyTM.ite hremTailEmpty hFail hTrueCons
    have hNonEmpty := PolyTM.ite hremHead hTrueCase hFalseCase
    have hNotDone := PolyTM.ite hremEmpty hFail hNonEmpty
    refine PolyTM.of_eq (fun s => ?_) (PolyTM.ite hdone (PolyTM.id es) hNotDone)
    rcases s with ⟨⟨done, ok⟩, ⟨acc, rem⟩⟩
    cases done with
    | true => rfl
    | false =>
      cases rem with
      | nil => rfl
      | cons x xs =>
        cases x with
        | false => rfl
        | true =>
          cases xs with
          | nil => rfl
          | cons y ys => rfl
  have hinit : PolyTM _root_.id es (fun w => ((false, true), ([], w))) :=
    PolyTM.pair (PolyTM.const _root_.id (encProd encBool encBool) (false, true))
      (PolyTM.pair (PolyTM.const _root_.id _root_.id []) (PolyTM.id _root_.id))
  have hIter : PolyTM _root_.id es (fun w => decPairStep^[w.length] ((false, true), ([], w))) := by
    refine PolyTM.iter hinit hstep PolyTM.listLength Polynomial.X
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 12) (fun _ => by simp) (fun w k _ => ?_)
    have hlen := decPairStep_len_le k ((false, true), ([], w))
    dsimp only [es, _root_.id]
    rw [encProd_length, encProd_length, encProd_length]
    simp only [encBool, List.length_cons, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq] at hlen ⊢
    omega
  have hcond : PolyTM es encBool (fun s => s.1.1 && s.1.2) :=
    PolyTM.comp PolyTM.fst PolyTM.band
  have hSome : PolyTM es (encOption (encProd _root_.id _root_.id))
      (fun s => some (s.2.1.reverse, s.2.2)) :=
    PolyTM.comp
      (PolyTM.pair (PolyTM.reverse_bits (PolyTM.fst_of PolyTM.snd)) (PolyTM.snd_of PolyTM.snd))
      (PolyTM.some (encProd _root_.id _root_.id))
  have hNone : PolyTM es (encOption (encProd _root_.id _root_.id)) (fun _ => none) :=
    PolyTM.const es (encOption (encProd _root_.id _root_.id)) none
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hIter (PolyTM.ite hcond hSome hNone))

/-- Step function for decoding `encList (encList encBool) ws`. -/
def decBitsListStep (s : (Bool × Bool) × (List (List Bool) × List Bool)) :
    (Bool × Bool) × (List (List Bool) × List Bool) :=
  if s.1.1 then s
  else match s.2.2 with
  | [] => ((true, false), (s.2.1, []))
  | false :: rest => ((true, rest.isEmpty), (s.2.1, []))
  | true :: rest =>
    match decPair rest with
    | none => ((true, false), (s.2.1, []))
    | some (w, rest') => ((false, true), (w :: s.2.1, rest'))

/-- Decode `encList (encList encBool) ws` from an arbitrary bitstring. -/
def decBitsList (w : List Bool) : Option (List (List Bool)) :=
  let st := decBitsListStep^[w.length] ((false, true), ([], w))
  if st.1.1 && st.1.2 then some st.2.1.reverse else none

lemma encList_encList_encBool_cons (w : List Bool) (ws : List (List Bool)) :
    encList (encList encBool) (w :: ws) = true :: encPair w (encList (encList encBool) ws) := by
  simp [encList, encList_encBool_eq_encPair, encPair, List.append_assoc]

lemma encList_encList_encBool_length (ws : List (List Bool)) :
    (encList (encList encBool) ws).length = 1 + (ws.map fun w => 2 * w.length + 2).sum := by
  induction ws with
  | nil => simp [encList]
  | cons w t ih =>
    rw [encList_encList_encBool_cons, List.length_cons, encPair_length, ih, List.map_cons, List.sum_cons]
    omega

lemma decBitsListStep_spec :
    ∀ (ws acc : List (List Bool)) (k : ℕ), ws.length + 1 ≤ k →
      decBitsListStep^[k] ((false, true), (acc, encList (encList encBool) ws)) =
        ((true, true), (ws.reverse ++ acc, [])) := by
  intro ws
  induction ws with
  | nil =>
    intro acc k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : decBitsListStep ((false, true), (acc, encList (encList encBool) [])) =
        ((true, true), (acc, [])) := by
      simp [decBitsListStep, encList]
    rw [hstep]
    clear hk
    induction k' with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply]; exact ih
  | cons w t ih =>
    intro acc k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : decBitsListStep ((false, true), (acc, encList (encList encBool) (w :: t))) =
        ((false, true), (w :: acc, encList (encList encBool) t)) := by
      rw [encList_encList_encBool_cons]
      simp [decBitsListStep, decPair_encPair]
    rw [hstep, ih (w :: acc) k' (by simp at hk; omega)]
    simp [List.reverse_cons, List.append_assoc]

lemma decBitsList_encList (ws : List (List Bool)) :
    decBitsList (encList (encList encBool) ws) = some ws := by
  unfold decBitsList
  have hlen : ws.length + 1 ≤ (encList (encList encBool) ws).length := by
    rw [encList_encList_encBool_length]
    have hsum : ∀ (l : List (List Bool)), l.length ≤ (l.map fun w => 2 * w.length + 2).sum := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp; omega
    have := hsum ws; omega
  rw [decBitsListStep_spec ws [] (encList (encList encBool) ws).length hlen]
  simp

lemma decBitsList_polyTM :
    PolyTM _root_.id (encOption (encList (encList encBool))) decBitsList := by
  let eb := encList encBool
  let S := (Bool × Bool) × (List (List Bool) × List Bool)
  let es : S → List Bool := encProd (encProd encBool encBool) (encProd (encList eb) _root_.id)
  have hstep : PolyTM es es decBitsListStep := by
    have hdone : PolyTM es encBool (fun s => s.1.1) := PolyTM.fst_of PolyTM.fst
    have hacc : PolyTM es (encList eb) (fun s => s.2.1) := PolyTM.fst_of PolyTM.snd
    have hrem : PolyTM es _root_.id (fun s => s.2.2) := PolyTM.snd_of PolyTM.snd
    have hremEmpty : PolyTM es encBool (fun s => s.2.2.isEmpty) := PolyTM.isNil_bits hrem
    have hremHead : PolyTM es encBool (fun s => s.2.2.headD false) := PolyTM.headD_bits false hrem
    have hremTail : PolyTM es _root_.id (fun s => s.2.2.tail) := PolyTM.tail_bits hrem
    have hFail : PolyTM es es (fun s => ((true, false), (s.2.1, []))) :=
      PolyTM.pair (PolyTM.const es (encProd encBool encBool) (true, false))
        (PolyTM.pair hacc (PolyTM.const es _root_.id []))
    have hFalseCase : PolyTM es es (fun s => ((true, s.2.2.tail.isEmpty), (s.2.1, []))) :=
      PolyTM.pair
        (PolyTM.pair (PolyTM.const es encBool true) (PolyTM.isNil_bits hremTail))
        (PolyTM.pair hacc (PolyTM.const es _root_.id []))
    have hDec : PolyTM es (encOption (encProd _root_.id _root_.id)) (fun s => decPair s.2.2.tail) :=
      PolyTM.comp hremTail decPair_polyTM
    have hTrueCase : PolyTM es es (fun s =>
        (decPair s.2.2.tail).elim
          ((true, false), (s.2.1, []))
          (fun p => ((false, true), (p.1 :: s.2.1, p.2)))) :=
      PolyTM.comp (PolyTM.pair (PolyTM.id es) hDec)
        (PolyTM.optionElim
          (fNone := fun s : S => ((true, false), (s.2.1, [])))
          (fSome := fun q : S × (List Bool × List Bool) => ((false, true), (q.2.1 :: q.1.2.1, q.2.2)))
          hFail
          (PolyTM.pair (PolyTM.const _ (encProd encBool encBool) (false, true))
            (PolyTM.pair
              (PolyTM.comp₂
                (PolyTM.comp (PolyTM.fst_of PolyTM.snd) PolyTM.bitsToEncListBool)
                (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
                (PolyTM.listCons eb))
              (PolyTM.snd_of PolyTM.snd))))
    have hNonEmpty := PolyTM.ite hremHead hTrueCase hFalseCase
    have hNotDone := PolyTM.ite hremEmpty hFail hNonEmpty
    refine PolyTM.of_eq (fun s => ?_) (PolyTM.ite hdone (PolyTM.id es) hNotDone)
    rcases s with ⟨⟨done, ok⟩, ⟨acc, rem⟩⟩
    cases done with
    | true => rfl
    | false =>
      cases rem with
      | nil => rfl
      | cons x xs =>
        cases x with
        | false => rfl
        | true =>
          simp only [decBitsListStep, List.isEmpty_cons, List.headD_cons, List.tail_cons,
            Bool.false_eq_true, ↓reduceIte]
          cases decPair xs <;> rfl
  have hstep_len : ∀ s : S,
      (encList eb (decBitsListStep s).2.1).length + (decBitsListStep s).2.2.length ≤
        (encList eb s.2.1).length + s.2.2.length := by
    intro s
    rcases s with ⟨⟨done, ok⟩, ⟨acc, rem⟩⟩
    cases done with
    | true => simp [decBitsListStep]
    | false =>
      cases rem with
      | nil => simp [decBitsListStep]
      | cons x xs =>
        cases x with
        | false => simp [decBitsListStep]
        | true =>
          simp only [decBitsListStep]
          cases hdec : decPair xs with
          | none => simp
          | some p =>
            rcases p with ⟨a, rest'⟩
            have hsum := decPair_len_sum hdec
            simp only [Bool.false_eq_true, ↓reduceIte, eb, encList, List.length_cons,
              List.length_append, encList_encBool_length]
            omega
  have hiter_len : ∀ (k : ℕ) (s : S),
      (encList eb (decBitsListStep^[k] s).2.1).length + (decBitsListStep^[k] s).2.2.length ≤
        (encList eb s.2.1).length + s.2.2.length := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply]
      exact le_trans (ih (decBitsListStep s)) (hstep_len s)
  have hinit : PolyTM _root_.id es (fun w => ((false, true), ([], w))) :=
    PolyTM.pair (PolyTM.const _root_.id (encProd encBool encBool) (false, true))
      (PolyTM.pair (PolyTM.listNil _root_.id eb) (PolyTM.id _root_.id))
  have hIter : PolyTM _root_.id es (fun w => decBitsListStep^[w.length] ((false, true), ([], w))) := by
    refine PolyTM.iter hinit hstep PolyTM.listLength Polynomial.X
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 14) (fun _ => by simp) (fun w k _ => ?_)
    have hlen := hiter_len k ((false, true), ([], w))
    dsimp only [es, _root_.id]
    rw [encProd_length, encProd_length, encProd_length]
    simp only [encBool, encList, List.length_cons, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq] at hlen ⊢
    omega
  have hcond : PolyTM es encBool (fun s => s.1.1 && s.1.2) :=
    PolyTM.comp PolyTM.fst PolyTM.band
  have hSome : PolyTM es (encOption (encList eb)) (fun s => some s.2.1.reverse) :=
    PolyTM.comp
      (PolyTM.comp (PolyTM.fst_of PolyTM.snd) (PolyTM.listReverse (splitEncList splitEncBool)))
      (PolyTM.some (encList eb))
  have hNone : PolyTM es (encOption (encList eb)) (fun _ => none) :=
    PolyTM.const es (encOption (encList eb)) none
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hIter (PolyTM.ite hcond hSome hNone))

end PolyDecoders


section RowSystemEval

/-- Untyped row term `(coeffWires, alphaWires)`. -/
private abbrev WRowTerm := List ℕ × List ℕ

private def encWRowTerm : WRowTerm → List Bool :=
  encCat (encList encNat) (encList encNat)

private lemma splitEncWRowTerm : HasPolySplitter encWRowTerm :=
  (splitEncList splitEncNat).append (splitEncList splitEncNat)

private def wrsGateToRaw {n k : ℕ} : Gate n k → RawGate
  | .const b => .const b
  | .not s => .not s.1
  | .and s₁ s₂ => .and s₁.1 s₂.1

private lemma encGate_eq_encRawGate {n k : ℕ} (g : Gate n k) :
    encGate g = encRawGate (wrsGateToRaw g) := by
  cases g <;> rfl

private def wRowTermOf {numWires m W : ℕ} (t : RowTermSpec numWires m W) : WRowTerm :=
  (List.ofFn (fun i => (t.coeffWires i).1), List.ofFn (fun i => (t.alphaWires i).1))

private lemma encList_comp_eq {α β : Type} (eb : β → List Bool) (f : α → β) (l : List α) :
    encList (fun x => eb (f x)) l = encList eb (l.map f) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [encList, ih]

private lemma encRowTermSpec_eq_encWRowTerm {numWires m W : ℕ} (t : RowTermSpec numWires m W) :
    encRowTermSpec t = encWRowTerm (wRowTermOf t) := by
  unfold encRowTermSpec encWRowTerm encCat wRowTermOf encFinFun
  dsimp only
  congr 1
  · rw [encList_comp_eq encNat Fin.val, List.map_ofFn]; rfl
  · rw [encList_comp_eq encNat Fin.val, List.map_ofFn]; rfl

private lemma encList_encGate_eq (C : BoolCircuit) :
    encList (fun k : Fin C.numGates => encGate (C.gates k)) (List.finRange C.numGates) =
    encList encRawGate ((List.finRange C.numGates).map fun k => wrsGateToRaw (C.gates k)) := by
  simp only [encGate_eq_encRawGate]
  exact encList_comp_eq encRawGate (fun k => wrsGateToRaw (C.gates k)) (List.finRange C.numGates)

private lemma encList_encRowTermSpec_eq {numWires m W : ℕ}
    (ts : List (RowTermSpec numWires m W)) :
    encList encRowTermSpec ts = encList encWRowTerm (ts.map wRowTermOf) := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [encList, encRowTermSpec_eq_encWRowTerm, ih]

private def rawGateInputs : RawGate → List ℕ
  | .const _ => []
  | .not s => [s]
  | .and s₁ s₂ => [s₁, s₂]

private lemma rawGateInputs_len_le (g : RawGate) :
    (rawGateInputs g).length ≤ (encRawGate g).length := by
  cases g with
  | const b => simp [rawGateInputs, encRawGate]
  | not s => simp [rawGateInputs, encRawGate]
  | and s₁ s₂ => simp [rawGateInputs, encRawGate]

private lemma rawGateInputs_polyTM : PolyTM encRawGate (encList encNat) rawGateInputs := by
  have hb0 : PolyTM encRawGate encBool (fun g => (encRawGate g).headD false) :=
    PolyTM.headD_bits false (PolyTM.reindex (fun _ => rfl))
  have hb1 : PolyTM encRawGate encBool (fun g => (encRawGate g).tail.headD false) :=
    PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
  have hNot : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true ∧
        (encRawGate g).tail.headD false = false} => encRawGate x.1)
      (encList encNat) (fun x => rawGateInputs x.1) := by
    have h1 : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true ∧
          (encRawGate g).tail.headD false = false} => encRawGate x.1)
        encNat (fun x => match x.1 with | .not s => s | _ => 0) := by
      have ht := PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.reindex (ea := fun x : {g : RawGate // (encRawGate g).headD false = true ∧ (encRawGate g).tail.headD false = false} => encRawGate x.1) (fun _ => rfl)))
      obtain ⟨m⟩ := ht
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨g, h1, h2⟩
      cases g with
      | const _ => simp [encRawGate] at h1
      | not s => simpa [encRawGate] using m.outputsFun ⟨.not s, h1, h2⟩
      | and _ _ => simp [encRawGate] at h2
    have h2 := PolyTM.comp₂ h1 (PolyTM.listNil _ encNat) (PolyTM.listCons encNat)
    refine PolyTM.of_eq (fun x => ?_) h2
    rcases x with ⟨g, h1, h2⟩
    cases g with
    | const _ => simp [encRawGate] at h1
    | not s => rfl
    | and _ _ => simp [encRawGate] at h2
  have hAnd : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true ∧
        (encRawGate g).tail.headD false = true} => encRawGate x.1)
      (encList encNat) (fun x => rawGateInputs x.1) := by
    have h1 : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true ∧
          (encRawGate g).tail.headD false = true} => encRawGate x.1)
        (encCat encNat encNat) (fun x => match x.1 with | .and s₁ s₂ => (s₁, s₂) | _ => (0, 0)) := by
      have ht := PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.reindex (ea := fun x : {g : RawGate // (encRawGate g).headD false = true ∧ (encRawGate g).tail.headD false = true} => encRawGate x.1) (fun _ => rfl)))
      obtain ⟨m⟩ := ht
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨g, h1, h2⟩
      cases g with
      | const _ => simp [encRawGate] at h1
      | not _ => simp [encRawGate] at h2
      | and s₁ s₂ => simpa [encRawGate, encCat] using m.outputsFun ⟨.and s₁ s₂, h1, h2⟩
    have hs1 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := encNat))
    have hs2 := PolyTM.comp' h1 (splitEncNat.snd_concat (eb := encNat))
    have h2 := PolyTM.comp₂ hs1 (PolyTM.comp₂ hs2 (PolyTM.listNil _ encNat) (PolyTM.listCons encNat)) (PolyTM.listCons encNat)
    refine PolyTM.of_eq (fun x => ?_) h2
    rcases x with ⟨g, h1, h2⟩
    cases g with
    | const _ => simp [encRawGate] at h1
    | not _ => simp [encRawGate] at h2
    | and s₁ s₂ => rfl
  have hT : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true} => encRawGate x.1)
      (encList encNat) (fun x => rawGateInputs x.1) := by
    have hc : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = true} => encRawGate x.1)
        encBool (fun x => (encRawGate x.1).tail.headD false) :=
      PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
    have hA' : PolyTM (fun y : {x : {g : RawGate // (encRawGate g).headD false = true} // (encRawGate x.1).tail.headD false = true} => encRawGate y.1.1)
        (encList encNat) (fun y => rawGateInputs y.1.1) :=
      PolyTM.comp (PolyTM.reindex (f := fun y : {x : {g : RawGate // (encRawGate g).headD false = true} // (encRawGate x.1).tail.headD false = true} => (⟨y.1.1, y.1.2, y.2⟩ : {g : RawGate // (encRawGate g).headD false = true ∧ (encRawGate g).tail.headD false = true})) (fun _ => rfl)) hAnd
    have hN' : PolyTM (fun y : {x : {g : RawGate // (encRawGate g).headD false = true} // (encRawGate x.1).tail.headD false = false} => encRawGate y.1.1)
        (encList encNat) (fun y => rawGateInputs y.1.1) :=
      PolyTM.comp (PolyTM.reindex (f := fun y : {x : {g : RawGate // (encRawGate g).headD false = true} // (encRawGate x.1).tail.headD false = false} => (⟨y.1.1, y.1.2, y.2⟩ : {g : RawGate // (encRawGate g).headD false = true ∧ (encRawGate g).tail.headD false = false})) (fun _ => rfl)) hNot
    exact PolyTM.of_eq (fun _ => by split <;> rfl) (PolyTM.ite_subtype hc hA' hN')
  have hF : PolyTM (fun x : {g : RawGate // (encRawGate g).headD false = false} => encRawGate x.1)
      (encList encNat) (fun x => rawGateInputs x.1) := by
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.listNil _ encNat)
    rcases x with ⟨g, h1⟩
    cases g with
    | const _ => rfl
    | not _ => simp [encRawGate] at h1
    | and _ _ => simp [encRawGate] at h1
  exact PolyTM.of_eq (fun _ => by split <;> rfl) (PolyTM.ite_subtype hb0 hT hF)

/-- Sparse wire lookup: scans `inWires` alongside witness bits `w`, returning the value
assigned to `idx` (default `false`). -/
private def lookupWire (inWires : List ℕ) (w : List Bool) (idx : ℕ) : Bool :=
  (inWires.foldl (fun (st : List Bool × Bool) (i : ℕ) =>
    (st.1.tail, if i == idx then st.1.headD false else st.2)) (w, false)).2

private lemma lookupWire_map_aux (f : ℕ → Bool) (idx : ℕ) :
    ∀ (inWires : List ℕ) (init : Bool),
      (inWires.foldl (fun (st : List Bool × Bool) (i : ℕ) =>
        (st.1.tail, if i == idx then st.1.headD false else st.2)) (inWires.map f, init)).2 =
      if idx ∈ inWires then f idx else init := by
  intro inWires
  induction inWires with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, List.tail_cons, List.headD_cons, List.mem_cons]
    rw [ih]
    by_cases hmem : idx ∈ rest
    · simp [hmem]
    · simp only [hmem, or_false, ↓reduceIte]
      by_cases heq : idx = a
      · subst heq; simp
      · have hne : (a == idx) = false := beq_false_of_ne (Ne.symm heq)
        simp [heq, hne]

private lemma lookupWire_map (inWires : List ℕ) (f : ℕ → Bool) {idx : ℕ} (hmem : idx ∈ inWires) :
    lookupWire inWires (inWires.map f) idx = f idx := by
  unfold lookupWire
  rw [lookupWire_map_aux, if_pos hmem]

private lemma lookupWire_polyTM :
    PolyTM (encProd (encProd (encList encNat) (encList encBool)) encNat) encBool
      (fun p => lookupWire p.1.1 p.1.2 p.2) := by
  let eSt := encProd (encList encBool) encBool
  let step : ℕ × (List Bool × Bool) × ℕ → List Bool × Bool :=
    fun t => (t.2.1.1.tail, if t.2.2 == t.1 then t.2.1.1.headD false else t.2.1.2)
  have hStep : PolyTM (encProd encNat (encProd eSt encNat)) eSt step := by
    let eT := encProd encNat (encProd eSt encNat)
    have hidx : PolyTM eT encNat (fun t => t.1) := PolyTM.fst
    have hrem : PolyTM eT (encList encBool) (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM eT encBool (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM eT encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have htail := PolyTM.comp' hrem (PolyTM.listTail splitEncBool)
    have hhead := PolyTM.comp' hrem (PolyTM.listHeadD splitEncBool false)
    have heq := PolyTM.comp₂ hi hidx PolyTM.natBeq
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair htail (PolyTM.ite heq hhead hacc))
  have hFold := PolyTM.listFoldl splitEncNat hStep (Polynomial.X + Polynomial.C 10) (fun idx s₀ l k _ => by
    have hmono : ∀ (xs : List ℕ) (st : List Bool × Bool),
        (xs.foldl (fun s b => step (idx, s, b)) st).1.length ≤ st.1.length := by
      intro xs; induction xs with
      | nil => intro st; exact le_rfl
      | cons a rest ih =>
        intro st; simp only [List.foldl_cons]
        exact le_trans (ih _) (by simp [step])
    have hlen_enc : ∀ bs : List Bool, (encList encBool bs).length = 2 * bs.length + 1 := by
      intro bs; induction bs with
      | nil => simp [encList]
      | cons b rest ih => simp [encList, encBool, ih]; omega
    have h1 := hmono (l.take k) s₀
    have hs0 : (eSt s₀).length ≤ (encProd encNat (encProd eSt (encList encNat)) (idx, s₀, l)).length :=
      le_trans (left_le_encProd_length eSt (encList encNat) (s₀, l))
        (right_le_encProd_length encNat (encProd eSt (encList encNat)) (idx, s₀, l))
    dsimp only [eSt] at hs0 ⊢
    rw [encProd_length] at hs0 ⊢
    rw [hlen_enc] at hs0 ⊢
    simp only [encBool, List.length_singleton, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hs0 ⊢
    omega)
  let eIn := encProd (encProd (encList encNat) (encList encBool)) encNat
  have hPrep : PolyTM eIn (encProd encNat (encProd eSt (encList encNat)))
      (fun p => (p.2, ((p.1.2, false), p.1.1))) :=
    PolyTM.pair PolyTM.snd
      (PolyTM.pair (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.const eIn encBool false))
        (PolyTM.fst_of PolyTM.fst))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of (PolyTM.comp' hPrep hFold))

/-- Evaluate a single `RawGate` given `numInputs`, sparse input witness `(inWires, w)`,
and previously computed gate values `gateVals`. -/
private def evalRawGateStep (numInputs : ℕ) (inWires : List ℕ) (w : List Bool)
    (gateVals : List Bool) (g : RawGate) : List Bool :=
  let ev (idx : ℕ) : Bool :=
    if idx < numInputs then lookupWire inWires w idx
    else gateVals.getD (idx - numInputs) false
  let b : Bool := match g with
    | .const c => c
    | .not s => !(ev s)
    | .and s₁ s₂ => ev s₁ && ev s₂
  gateVals ++ [b]

/-- Evaluate a list of `RawGate`s in topological order, returning the list of gate outputs. -/
private def evalGates (numInputs : ℕ) (inWires : List ℕ) (w : List Bool)
    (gates : List RawGate) : List Bool :=
  gates.foldl (evalRawGateStep numInputs inWires w) []

private lemma evalGates_length (numInputs : ℕ) (inWires : List ℕ) (w : List Bool)
    (gates : List RawGate) :
    (evalGates numInputs inWires w gates).length = gates.length := by
  have h : ∀ (gs : List RawGate) (acc : List Bool),
      (gs.foldl (evalRawGateStep numInputs inWires w) acc).length = acc.length + gs.length := by
    intro gs; induction gs with
    | nil => intro acc; simp
    | cons g rest ih =>
      intro acc; simp [evalRawGateStep, ih]; omega
  simpa [evalGates] using h gates []

private lemma evalGates_prefix (numInputs : ℕ) (inWires : List ℕ) (w : List Bool)
    (gs : List RawGate) (acc : List Bool) (j : ℕ) (hj : j < acc.length) :
    (gs.foldl (evalRawGateStep numInputs inWires w) acc).getD j false = acc.getD j false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hlt : j < (evalRawGateStep numInputs inWires w acc g).length := by
      simp [evalRawGateStep]; omega
    rw [ih _ hlt]
    simp only [evalRawGateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private lemma evalGates_correct (C : BoolCircuit) (inWires : List ℕ) (w : List Bool) :
    let wf : Fin C.numInputs → Bool := fun i => lookupWire inWires w i.1
    let gv := evalGates C.numInputs inWires w ((List.finRange C.numGates).map fun k => wrsGateToRaw (C.gates k))
    ∀ (idx : ℕ) (h : idx < C.numInputs + C.numGates),
      (if idx < C.numInputs then lookupWire inWires w idx else gv.getD (idx - C.numInputs) false) =
      C.evalWire wf idx h := by
  intro wf gv
  -- First prove gate `k` evaluates to `evalWire wf (numInputs + k) _` by strong induction on `idx`
  have hstep_at : ∀ (k : ℕ) (hk : k < C.numGates),
      let gs := (List.finRange C.numGates).map fun j => wrsGateToRaw (C.gates j)
      let prev := (gs.take k).foldl (evalRawGateStep C.numInputs inWires w) []
      gv.getD k false =
        (evalRawGateStep C.numInputs inWires w prev (wrsGateToRaw (C.gates ⟨k, hk⟩))).getD k false := by
    intro k hk gs prev
    have hlen : gs.length = C.numGates := by simp [gs]
    have hsplit : gs = gs.take k ++ gs[k]'(by omega) :: gs.drop (k + 1) := by
      have h1 := (List.take_append_drop k gs).symm
      rw [List.drop_eq_getElem_cons (by omega)] at h1
      exact h1
    have hgk : gs[k]'(by omega) = wrsGateToRaw (C.gates ⟨k, hk⟩) := by
      have hf : (List.finRange C.numGates)[k]'(by simpa using hk) = ⟨k, hk⟩ := List.getElem_finRange _
      simp only [gs, List.getElem_map]
      exact congrArg (fun j : Fin C.numGates => wrsGateToRaw (C.gates j)) hf
    change (gs.foldl (evalRawGateStep C.numInputs inWires w) []).getD k false = _
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, hgk]
    have hprev_len : prev.length = k := by
      have h : ∀ (l : List RawGate) (acc : List Bool),
          (l.foldl (evalRawGateStep C.numInputs inWires w) acc).length = acc.length + l.length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons _ _ ih => intro acc; simp [evalRawGateStep, ih]; omega
      simpa [prev, hlen, Nat.min_eq_left (Nat.le_of_lt hk)] using h (gs.take k) []
    exact evalGates_prefix C.numInputs inWires w (gs.drop (k + 1)) _ k (by
      change k < (evalRawGateStep C.numInputs inWires w prev (wrsGateToRaw (C.gates ⟨k, hk⟩))).length
      dsimp only [evalRawGateStep]; rw [List.length_append, hprev_len]; simp)
  have hprev_eq : ∀ (k : ℕ) (hk : k < C.numGates) (j : ℕ) (hj : j < k),
      let gs := (List.finRange C.numGates).map fun i => wrsGateToRaw (C.gates i)
      ((gs.take k).foldl (evalRawGateStep C.numInputs inWires w) []).getD j false = gv.getD j false := by
    intro k hk j hj gs
    have hlen : gs.length = C.numGates := by simp [gs]
    have hprev_len : ((gs.take k).foldl (evalRawGateStep C.numInputs inWires w) []).length = k := by
      have h : ∀ (l : List RawGate) (acc : List Bool),
          (l.foldl (evalRawGateStep C.numInputs inWires w) acc).length = acc.length + l.length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons _ _ ih => intro acc; simp [evalRawGateStep, ih]; omega
      simpa [hlen, Nat.min_eq_left (Nat.le_of_lt hk)] using h (gs.take k) []
    change _ = (gs.foldl (evalRawGateStep C.numInputs inWires w) []).getD j false
    conv_rhs => rw [← List.take_append_drop k gs, List.foldl_append]
    exact (evalGates_prefix C.numInputs inWires w (gs.drop k) _ j (by omega)).symm
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro h
    rw [BoolCircuit.evalWire]
    by_cases hlt : idx < C.numInputs
    · simp [hlt, wf]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      set k := idx - C.numInputs
      have hk : k < C.numGates := by omega
      rw [hstep_at k hk]
      set gs := (List.finRange C.numGates).map fun i => wrsGateToRaw (C.gates i)
      set prev := (gs.take k).foldl (evalRawGateStep C.numInputs inWires w) []
      have hprev_len : prev.length = k := by
        have hlen : gs.length = C.numGates := by simp [gs]
        have h' : ∀ (l : List RawGate) (acc : List Bool),
            (l.foldl (evalRawGateStep C.numInputs inWires w) acc).length = acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons _ _ ih' => intro acc; simp [evalRawGateStep, ih']; omega
        simpa [prev, hlen, Nat.min_eq_left (Nat.le_of_lt hk)] using h' (gs.take k) []
      simp only [evalRawGateStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hprev_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hev : ∀ (s : Fin (C.numInputs + k)),
          (if s.1 < C.numInputs then lookupWire inWires w s.1
           else (prev[s.1 - C.numInputs]?).getD false) = C.evalWire wf s.1 (by omega) := by
        intro s
        have hs_lt : s.1 < idx := by omega
        have hih := ih s.1 hs_lt (by omega)
        by_cases hslt : s.1 < C.numInputs
        · simp only [hslt, ↓reduceIte] at hih ⊢; exact hih
        · simp only [hslt, ↓reduceIte] at hih ⊢
          have hsub : s.1 - C.numInputs < k := by omega
          have hpe := hprev_eq k hk (s.1 - C.numInputs) hsub
          simp only [List.getD_eq_getElem?_getD] at hpe hih
          rw [hpe, hih]
      cases hg : C.gates ⟨k, hk⟩ with
      | const b => rfl
      | not s =>
        simp only [wrsGateToRaw]
        rw [hev s]
      | and s₁ s₂ =>
        simp only [wrsGateToRaw]
        rw [hev s₁, hev s₂]

private lemma evalRawGateStep_polyTM :
    PolyTM (encProd (encProd encNat (encProd (encList encNat) (encList encBool)))
        (encProd (encList encBool) encRawGate))
      (encList encBool)
      (fun t => evalRawGateStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  let eCtx := encProd encNat (encProd (encList encNat) (encList encBool))
  let eT := encProd eCtx (encProd (encList encBool) encRawGate)
  -- Helper: evaluate a single wire `idx` given `(ctx, (gv, idx))`
  let eEv := encProd eCtx (encProd (encList encBool) encNat)
  have hEv : PolyTM eEv encBool (fun t =>
      if t.2.2 < t.1.1 then lookupWire t.1.2.1 t.1.2.2 t.2.2
      else t.2.1.getD (t.2.2 - t.1.1) false) := by
    have hnumIn : PolyTM eEv encNat (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hinW : PolyTM eEv (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hw : PolyTM eEv (encList encBool) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hgv : PolyTM eEv (encList encBool) (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hidx : PolyTM eEv encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hlt := PolyTM.comp₂ hidx hnumIn PolyTM.natBlt
    have hlu := PolyTM.comp' (PolyTM.pair (PolyTM.pair hinW hw) hidx) lookupWire_polyTM
    have hgd := PolyTM.comp₂ hgv (PolyTM.comp₂ hidx hnumIn PolyTM.natSub) (PolyTM.listGetD splitEncBool false)
    exact PolyTM.of_eq (fun _ => by simp) (PolyTM.ite hlt hlu hgd)
  -- Compute the single output bit `b` by branching on `encRawGate t.2.2`
  have hb0 : PolyTM eT encBool (fun t => (encRawGate t.2.2).headD false) :=
    PolyTM.headD_bits false (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.reindex (fun _ => rfl)))
  have hConst : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
        (encRawGate t.2.2).headD false = false} => eT x.1) encBool
      (fun x => match x.1.2.2 with | .const c => c | _ => false) := by
    have h1 := PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of (PolyTM.reindex (ea := fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = false} => eT x.1) (f := Subtype.val) (fun _ => rfl)))) (PolyTM.reindex (fun _ => rfl))))
    refine PolyTM.of_eq (fun x => ?_) h1
    rcases x with ⟨⟨ctx, gv, g⟩, h0⟩
    cases g with
    | const c => simp
    | not _ => simp [encRawGate] at h0
    | and _ _ => simp [encRawGate] at h0
  have hNot : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
        (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = false} => eT x.1) encBool
      (fun x => match x.1.2.2 with
        | .not s => !(if s < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s else x.1.2.1.getD (s - x.1.1.1) false)
        | _ => false) := by
    let eSub := fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
      (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = false} => eT x.1
    have hVal : PolyTM eSub eT Subtype.val := PolyTM.reindex (fun _ => rfl)
    have hSrc : PolyTM eSub encNat (fun x => match x.1.2.2 with | .not s => s | _ => 0) := by
      have ht := PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of hVal)) (PolyTM.reindex (fun _ => rfl))))
      obtain ⟨m⟩ := ht
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨⟨ctx, gv, g⟩, h1, h2⟩
      cases g with
      | const _ => simp [encRawGate] at h1
      | not s => simpa [encRawGate] using m.outputsFun ⟨⟨ctx, gv, .not s⟩, h1, h2⟩
      | and _ _ => simp [encRawGate] at h2
    have hres := PolyTM.comp' (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hVal) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hVal)) hSrc)) hEv) PolyTM.bnot
    refine PolyTM.of_eq (fun x => ?_) hres
    rcases x with ⟨⟨ctx, gv, g⟩, h1, h2⟩
    cases g with
    | const _ => simp [encRawGate] at h1
    | not s => rfl
    | and _ _ => simp [encRawGate] at h2
  have hAnd : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
        (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = true} => eT x.1) encBool
      (fun x => match x.1.2.2 with
        | .and s₁ s₂ =>
          (if s₁ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₁ else x.1.2.1.getD (s₁ - x.1.1.1) false) &&
          (if s₂ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₂ else x.1.2.1.getD (s₂ - x.1.1.1) false)
        | _ => false) := by
    let eSub := fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
      (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = true} => eT x.1
    have hVal : PolyTM eSub eT Subtype.val := PolyTM.reindex (fun _ => rfl)
    have hPair : PolyTM eSub (encCat encNat encNat)
        (fun x => match x.1.2.2 with | .and s₁ s₂ => (s₁, s₂) | _ => (0, 0)) := by
      have ht := PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of hVal)) (PolyTM.reindex (fun _ => rfl))))
      obtain ⟨m⟩ := ht
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨⟨ctx, gv, g⟩, h1, h2⟩
      cases g with
      | const _ => simp [encRawGate] at h1
      | not _ => simp [encRawGate] at h2
      | and s₁ s₂ => simpa [encRawGate, encCat] using m.outputsFun ⟨⟨ctx, gv, .and s₁ s₂⟩, h1, h2⟩
    have hs1 := PolyTM.comp' hPair (splitEncNat.fst_concat (eb := encNat))
    have hs2 := PolyTM.comp' hPair (splitEncNat.snd_concat (eb := encNat))
    have he1 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hVal) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hVal)) hs1)) hEv
    have he2 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hVal) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hVal)) hs2)) hEv
    have hres := PolyTM.comp₂ he1 he2 PolyTM.band
    refine PolyTM.of_eq (fun x => ?_) hres
    rcases x with ⟨⟨ctx, gv, g⟩, h1, h2⟩
    cases g with
    | const _ => simp [encRawGate] at h1
    | not _ => simp [encRawGate] at h2
    | and s₁ s₂ => rfl
  have hT : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
        (encRawGate t.2.2).headD false = true} => eT x.1) encBool
      (fun x => match x.1.2.2 with
        | .const c => c
        | .not s => !(if s < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s else x.1.2.1.getD (s - x.1.1.1) false)
        | .and s₁ s₂ =>
          (if s₁ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₁ else x.1.2.1.getD (s₁ - x.1.1.1) false) &&
          (if s₂ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₂ else x.1.2.1.getD (s₂ - x.1.1.1) false)) := by
    have hc : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
          (encRawGate t.2.2).headD false = true} => eT x.1) encBool
        (fun x => (encRawGate x.1.2.2).tail.headD false) :=
      PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of (PolyTM.reindex (f := Subtype.val) (fun _ => rfl)))) (PolyTM.reindex (fun _ => rfl))))
    have hA' : PolyTM (fun y : {x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} // (encRawGate x.1.2.2).tail.headD false = true} => eT y.1.1) encBool
        (fun y => match y.1.1.2.2 with
          | .and s₁ s₂ =>
            (if s₁ < y.1.1.1.1 then lookupWire y.1.1.1.2.1 y.1.1.1.2.2 s₁ else y.1.1.2.1.getD (s₁ - y.1.1.1.1) false) &&
            (if s₂ < y.1.1.1.1 then lookupWire y.1.1.1.2.1 y.1.1.1.2.2 s₂ else y.1.1.2.1.getD (s₂ - y.1.1.1.1) false)
          | _ => false) :=
      PolyTM.comp (PolyTM.reindex (f := fun y : {x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} // (encRawGate x.1.2.2).tail.headD false = true} => (⟨y.1.1, y.1.2, y.2⟩ : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = true})) (fun _ => rfl)) hAnd
    have hN' : PolyTM (fun y : {x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} // (encRawGate x.1.2.2).tail.headD false = false} => eT y.1.1) encBool
        (fun y => match y.1.1.2.2 with
          | .not s => !(if s < y.1.1.1.1 then lookupWire y.1.1.1.2.1 y.1.1.1.2.2 s else y.1.1.2.1.getD (s - y.1.1.1.1) false)
          | _ => false) :=
      PolyTM.comp (PolyTM.reindex (f := fun y : {x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} // (encRawGate x.1.2.2).tail.headD false = false} => (⟨y.1.1, y.1.2, y.2⟩ : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true ∧ (encRawGate t.2.2).tail.headD false = false})) (fun _ => rfl)) hNot
    let fA := fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} =>
      match x.1.2.2 with
      | .and s₁ s₂ =>
        (if s₁ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₁ else x.1.2.1.getD (s₁ - x.1.1.1) false) &&
        (if s₂ < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s₂ else x.1.2.1.getD (s₂ - x.1.1.1) false)
      | _ => false
    let fN := fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) // (encRawGate t.2.2).headD false = true} =>
      match x.1.2.2 with
      | .not s => !(if s < x.1.1.1 then lookupWire x.1.1.2.1 x.1.1.2.2 s else x.1.2.1.getD (s - x.1.1.1) false)
      | _ => false
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.ite_subtype (f := fA) (g := fN) hc hA' hN')
    rcases x with ⟨⟨ctx, gv, g⟩, h1⟩
    cases g with
    | const _ => simp [encRawGate] at h1
    | not s => simp [encRawGate, fN]
    | and s₁ s₂ => simp [encRawGate, fA]
  have hBit : PolyTM eT encBool (fun t =>
      match t.2.2 with
      | .const c => c
      | .not s => !(if s < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s else t.2.1.getD (s - t.1.1) false)
      | .and s₁ s₂ =>
        (if s₁ < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s₁ else t.2.1.getD (s₁ - t.1.1) false) &&
        (if s₂ < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s₂ else t.2.1.getD (s₂ - t.1.1) false)) := by
    let fAll : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) → Bool := fun t =>
      match t.2.2 with
      | .const c => c
      | .not s => !(if s < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s else t.2.1.getD (s - t.1.1) false)
      | .and s₁ s₂ =>
        (if s₁ < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s₁ else t.2.1.getD (s₁ - t.1.1) false) &&
        (if s₂ < t.1.1 then lookupWire t.1.2.1 t.1.2.2 s₂ else t.2.1.getD (s₂ - t.1.1) false)
    have hF' : PolyTM (fun x : {t : (ℕ × (List ℕ × List Bool)) × (List Bool × RawGate) //
          (encRawGate t.2.2).headD false = false} => eT x.1) encBool (fun x => fAll x.1) := by
      refine PolyTM.of_eq (fun x => ?_) hConst
      rcases x with ⟨⟨ctx, gv, g⟩, h0⟩
      cases g with
      | const _ => rfl
      | not _ => simp [encRawGate] at h0
      | and _ _ => simp [encRawGate] at h0
    refine PolyTM.of_eq (fun t => ?_) (PolyTM.ite_subtype (f := fAll) (g := fAll) hb0 hT hF')
    simp [fAll]
  have hSingleton := PolyTM.comp₂ hBit (PolyTM.listNil eT encBool) (PolyTM.listCons encBool)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) hSingleton (PolyTM.listAppend encBool))

private lemma evalGates_polyTM :
    PolyTM (encProd (encProd encNat (encProd (encList encNat) (encList encBool))) (encList encRawGate))
      (encList encBool)
      (fun p => evalGates p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let eCtx := encProd encNat (encProd (encList encNat) (encList encBool))
  have hFold := PolyTM.listFoldl splitEncRawGate evalRawGateStep_polyTM
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) (fun ctx s₀ l k _ => by
      have hlen : ∀ (gs : List RawGate) (acc : List Bool),
          (gs.foldl (evalRawGateStep ctx.1 ctx.2.1 ctx.2.2) acc).length = acc.length + gs.length := by
        intro gs; induction gs with
        | nil => intro acc; simp
        | cons _ _ ih => intro acc; simp [evalRawGateStep, ih]; omega
      have hlen_enc : ∀ bs : List Bool, (encList encBool bs).length = 2 * bs.length + 1 := by
        intro bs; induction bs with
        | nil => simp [encList]
        | cons _ _ ih => simp [encList, encBool, ih]; omega
      have h1 : ((l.take k).foldl (fun s b => evalRawGateStep ctx.1 ctx.2.1 ctx.2.2 s b) s₀).length =
          s₀.length + (l.take k).length := hlen (l.take k) s₀
      have htk : (l.take k).length ≤ l.length := by simp
      have hs0 := le_trans (left_le_encProd_length (encList encBool) (encList encRawGate) (s₀, l))
        (right_le_encProd_length eCtx (encProd (encList encBool) (encList encRawGate)) (ctx, s₀, l))
      have hl := le_trans (encList_length_ge encRawGate l)
        (le_trans (right_le_encProd_length (encList encBool) (encList encRawGate) (s₀, l))
          (right_le_encProd_length eCtx (encProd (encList encBool) (encList encRawGate)) (ctx, s₀, l)))
      dsimp only [eCtx] at hs0 hl
      rw [hlen_enc] at hs0 ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  let eIn := encProd eCtx (encList encRawGate)
  have hPrep : PolyTM eIn (encProd eCtx (encProd (encList encBool) (encList encRawGate)))
      (fun p => (p.1, ([], p.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.listNil eIn encBool) PolyTM.snd)
  have h0 := PolyTM.comp hPrep hFold
  exact PolyTM.of_eq (fun _ => rfl) h0

/-- List-based two's complement (LSB-first input list, matching `twosComplement`). -/
private def uTwosComplement (bits : List Bool) : ℤ :=
  match bits.reverse with
  | [] => 0
  | msb :: rest => rest.foldl (fun (acc : ℤ) (b : Bool) => 2 * acc + if b then 1 else 0) (if msb then -1 else 0)

private lemma uTwosComplement_foldl (rest : List Bool) (init : ℤ) :
    rest.foldl (fun (acc : ℤ) (b : Bool) => 2 * acc + if b then 1 else 0) init =
    init * (2 : ℤ) ^ rest.length +
      ∑ i : Fin rest.length, if rest.reverse[i.1]'(by simp) then (2 : ℤ) ^ i.1 else 0 := by
  induction rest generalizing init with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    rw [Fin.sum_univ_castSucc]
    have hlast : (b :: tl).reverse[tl.length]'(by simp) = b := by
      simp [List.reverse_cons]
    have hinit : ∀ i : Fin tl.length,
        (b :: tl).reverse[i.1]'(by simp) = tl.reverse[i.1]'(by simp) := by
      intro i
      simp only [List.reverse_cons]
      rw [List.getElem_append_left (by simp)]
    simp only [Fin.val_last, Fin.val_castSucc, hlast]
    have hsum : (∑ i : Fin tl.length, if (b :: tl).reverse[i.1]'(by simp) then (2 : ℤ) ^ i.1 else 0) =
        ∑ i : Fin tl.length, if tl.reverse[i.1]'(by simp) then (2 : ℤ) ^ i.1 else 0 :=
      Finset.sum_congr rfl (fun i _ => by rw [hinit i])
    rw [hsum, pow_succ]
    cases b <;> simp <;> ring

private lemma uTwosComplement_ofFn {W : ℕ} (bits : Fin W → Bool) :
    uTwosComplement (List.ofFn bits) = twosComplement bits := by
  cases W with
  | zero => simp [uTwosComplement, twosComplement]
  | succ m =>
    unfold uTwosComplement twosComplement
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    have hrev : (List.ofFn bits).reverse = bits ⟨m, by omega⟩ :: (List.ofFn (fun i : Fin m => bits ⟨i.1, by omega⟩)).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl
    rw [hrev]
    dsimp only
    rw [uTwosComplement_foldl]
    set L := (List.ofFn fun i : Fin m => bits ⟨i.1, by omega⟩).reverse
    have hL : L.length = m := by simp [L]
    have hsum_eq : (∑ x : Fin L.length, if L.reverse[x.1]'(by simp) then (2 : ℤ) ^ x.1 else 0) =
        ∑ i : Fin m, if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0 := by
      refine Finset.sum_bij (fun x _ => (⟨x.1, hL ▸ x.2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun y _ => ⟨⟨y.1, hL.symm ▸ y.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun x _ => by simp [L])
    rw [hsum_eq, hL]
    cases bits ⟨m, by omega⟩ <;> simp [sub_eq_add_neg, add_comm] <;> convert rfl

private lemma uTwosComplement_polyTM : PolyTM (encList encBool) encInt uTwosComplement := by
  let step : Unit × ℤ × Bool → ℤ := fun t => 2 * t.2.1 + if t.2.2 then 1 else 0
  have hStep : PolyTM (encProd encUnit (encProd encInt encBool)) encInt step := by
    let eT := encProd encUnit (encProd encInt encBool)
    have hacc : PolyTM eT encInt (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hb : PolyTM eT encBool (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have h2acc := PolyTM.comp₂ hacc hacc PolyTM.intAdd
    have hbit := PolyTM.ite hb (PolyTM.const eT encInt 1) (PolyTM.const eT encInt 0)
    exact PolyTM.of_eq (fun t => by dsimp only [step]; ring) (PolyTM.comp₂ h2acc hbit PolyTM.intAdd)
  have hFold := PolyTM.listFoldl splitEncBool hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    (fun u s₀ l k _ => by
      cases u
      have hbound : ∀ (xs : List Bool) (acc : ℤ),
          (xs.foldl (fun s b => step ((), s, b)) acc).natAbs ≤ (acc.natAbs + 1) * 2 ^ xs.length := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons b rest ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons]
          have h1 : (step ((), acc, b)).natAbs ≤ 2 * acc.natAbs + 1 := by
            dsimp only [step]; cases b <;> simp <;> omega
          calc (rest.foldl (fun s b => step ((), s, b)) (step ((), acc, b))).natAbs
              ≤ ((step ((), acc, b)).natAbs + 1) * 2 ^ rest.length := ih _
            _ ≤ (2 * acc.natAbs + 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
            _ = (acc.natAbs + 1) * 2 ^ (rest.length + 1) := by rw [pow_succ]; ring
      have hb := hbound (l.take k) s₀
      set N := (encProd encUnit (encProd encInt (encList encBool)) ((), s₀, l)).length
      have hs0_len : (encInt s₀).length ≤ N :=
        le_trans (left_le_encProd_length encInt (encList encBool) (s₀, l))
          (right_le_encProd_length encUnit (encProd encInt (encList encBool)) ((), s₀, l))
      have hl_len : l.length ≤ N := by
        have h1 := encList_length_ge encBool l
        have h2 := right_le_encProd_length encInt (encList encBool) (s₀, l)
        have h3 := right_le_encProd_length encUnit (encProd encInt (encList encBool)) ((), s₀, l)
        dsimp only at h2 h3; omega
      have hs0_bl : natBitLen s₀.natAbs ≤ N := by
        have h1 := natBitLen_le_encNat_length s₀.natAbs
        unfold encInt at hs0_len; simp only [List.length_cons] at hs0_len; omega
      have hlt_pow : (s₀.natAbs + 1) * 2 ^ (l.take k).length < 2 ^ (N + N + 2) := by
        have ha : s₀.natAbs < 2 ^ N := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀.natAbs
          have hle : Nat.log 2 s₀.natAbs + 1 ≤ N := by unfold natBitLen at hs0_bl; omega
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hle)
        have ha1 : s₀.natAbs + 1 ≤ 2 ^ (N + 1) := by
          have : 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
          have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
          omega
        have hk_le : (l.take k).length ≤ N := by simp; omega
        have hp : 2 ^ (l.take k).length ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hk_le
        calc (s₀.natAbs + 1) * 2 ^ (l.take k).length
            ≤ 2 ^ (N + 1) * 2 ^ N := Nat.mul_le_mul ha1 hp
          _ = 2 ^ (N + N + 1) := by rw [← pow_add]; congr 1; omega
          _ < 2 ^ (N + N + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hbl_res : natBitLen ((l.take k).foldl (fun s b => step ((), s, b)) s₀).natAbs ≤ 2 * N + 2 := by
        change Nat.log 2 _ + 1 ≤ 2 * N + 2
        by_cases h0 : ((l.take k).foldl (fun s b => step ((), s, b)) s₀).natAbs = 0
        · rw [h0]; simp
        · have hlog := Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt hb (by convert hlt_pow using 2))
          omega
      have he := encNat_length_le ((l.take k).foldl (fun s b => step ((), s, b)) s₀).natAbs
      change (encInt ((l.take k).foldl (fun s b => step ((), s, b)) s₀)).length ≤ _
      unfold encInt; simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hRev := PolyTM.listReverse splitEncBool
  have hEmpty := PolyTM.comp' hRev (PolyTM.listIsEmpty encBool)
  have hMsb := PolyTM.comp' hRev (PolyTM.listHeadD splitEncBool false)
  have hRest := PolyTM.comp' hRev (PolyTM.listTail splitEncBool)
  have hInit := PolyTM.ite hMsb (PolyTM.const (encList encBool) encInt (-1)) (PolyTM.const (encList encBool) encInt 0)
  have hRun := PolyTM.comp' (PolyTM.pair (PolyTM.const (encList encBool) encUnit ()) (PolyTM.pair hInit hRest)) hFold
  refine PolyTM.of_eq (fun bs => ?_) (PolyTM.ite hEmpty (PolyTM.const (encList encBool) encInt 0) hRun)
  unfold uTwosComplement
  cases h : bs.reverse <;> simp [step]

/-- Multiply selected vectors in `ℤ[i]` starting from `1` (`⟨1, 0⟩`). -/
private def uProdSelectedVecs (vecs : List IntVec2) (alphas : List Bool) : GaussianInt :=
  (vecs.foldl (fun (st : List Bool × GaussianInt) (v : IntVec2) =>
    (st.1.tail, if st.1.headD false then st.2 * ⟨v.a, v.b⟩ else st.2)) (alphas, ⟨1, 0⟩)).2

private lemma uProdSelectedVecs_normSq_aux (vecs : List IntVec2) (alphas : List Bool) (acc : GaussianInt) :
    (vecs.foldl (fun (st : List Bool × GaussianInt) (v : IntVec2) =>
      (st.1.tail, if st.1.headD false then st.2 * ⟨v.a, v.b⟩ else st.2)) (alphas, acc)).2.normSq =
    acc.normSq * (List.zipWith (fun v b => if b then v.normSq else 1) vecs alphas).prod := by
  induction vecs generalizing alphas acc with
  | nil => simp
  | cons v rest ih =>
    cases alphas with
    | nil =>
      simp only [List.foldl_cons, List.tail_nil, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
        List.zipWith_nil_right, List.prod_nil, mul_one]
      simpa using ih [] acc
    | cons b brest =>
      simp only [List.foldl_cons, List.tail_cons, List.headD_cons, List.zipWith_cons_cons, List.prod_cons]
      rw [ih]
      cases b with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hmul : (acc * (⟨v.a, v.b⟩ : GaussianInt)).normSq = acc.normSq * v.normSq := by
          rw [GaussianInt.normSq_mul]
          rfl
        rw [hmul, mul_assoc]

private lemma uProdSelectedVecs_normSq {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    (uProdSelectedVecs (List.ofFn vecs) (List.ofFn sel)).normSq =
    ∏ e : Fin m, if sel e then (vecs e).normSq else 1 := by
  unfold uProdSelectedVecs
  rw [uProdSelectedVecs_normSq_aux]
  have h1 : (⟨1, 0⟩ : GaussianInt).normSq = 1 := by simp [GaussianInt.normSq]
  rw [h1, one_mul]
  have hzip : List.zipWith (fun v b => if b then v.normSq else 1) (List.ofFn vecs) (List.ofFn sel) =
      List.ofFn (fun e : Fin m => if sel e then (vecs e).normSq else 1) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hzip, List.prod_ofFn]

private lemma uProdSelectedVecs_nonzero {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    (uProdSelectedVecs (List.ofFn vecs) (List.ofFn sel)).re ≠ 0 ∨
    (uProdSelectedVecs (List.ofFn vecs) (List.ofFn sel)).im ≠ 0 := by
  have hpos : 0 < (uProdSelectedVecs (List.ofFn vecs) (List.ofFn sel)).normSq := by
    rw [uProdSelectedVecs_normSq]
    apply Finset.prod_pos
    intro e _
    cases sel e
    · simp
    · exact (vecs e).normSq_pos
  by_contra h
  push Not at h
  unfold GaussianInt.normSq at hpos
  simp [h.1, h.2] at hpos

private lemma uProdSelectedVecs_sqrt {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    let p := uProdSelectedVecs (List.ofFn vecs) (List.ofFn sel)
    Real.sqrt ((p.re : ℝ) ^ 2 + (p.im : ℝ) ^ 2) =
    ∏ e : Fin m, if sel e then (vecs e).len else 1 := by
  intro p
  have hns : ((p.re : ℝ) ^ 2 + (p.im : ℝ) ^ 2) = (p.normSq : ℝ) := by
    unfold GaussianInt.normSq
    have h1r : ((p.re.natAbs : ℝ) ^ 2) = (p.re : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    have h2r : ((p.im.natAbs : ℝ) ^ 2) = (p.im : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    push_cast; linarith
  rw [hns, uProdSelectedVecs_normSq, Nat.cast_prod, Real.sqrt_prod Finset.univ (fun e _ => Nat.cast_nonneg _)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  cases sel e
  · simp
  · simp only [↓reduceIte, IntVec2.len, IntVec2.normSq]
    have h1r : (((vecs e).a.natAbs : ℝ) ^ 2) = ((vecs e).a : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    have h2r : (((vecs e).b.natAbs : ℝ) ^ 2) = ((vecs e).b : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    congr 1; push_cast; linarith

private lemma uProdSelectedVecs_polyTM :
    PolyTM (encProd (encList encIntVec2) (encList encBool)) encGaussianInt
      (fun p => uProdSelectedVecs p.1 p.2) := by
  let eSt := encProd (encList encBool) encGaussianInt
  let step : Unit × (List Bool × GaussianInt) × IntVec2 → List Bool × GaussianInt :=
    fun t => (t.2.1.1.tail, if t.2.1.1.headD false then t.2.1.2 * ⟨t.2.2.a, t.2.2.b⟩ else t.2.1.2)
  have hStep : PolyTM (encProd encUnit (encProd eSt encIntVec2)) eSt step := by
    let eT := encProd encUnit (encProd eSt encIntVec2)
    have hrem : PolyTM eT (encList encBool) (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM eT encGaussianInt (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hv : PolyTM eT encGaussianInt (fun t => (⟨t.2.2.a, t.2.2.b⟩ : GaussianInt)) := by
      have hv0 : PolyTM eT encIntVec2 (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
      exact PolyTM.comp' hv0 (PolyTM.reindex (ea := encIntVec2) (eb := encGaussianInt)
        (f := fun v : IntVec2 => (⟨v.a, v.b⟩ : GaussianInt)) (fun _ => rfl))
    have htail := PolyTM.comp' hrem (PolyTM.listTail splitEncBool)
    have hhead := PolyTM.comp' hrem (PolyTM.listHeadD splitEncBool false)
    have hmul := PolyTM.comp₂ hacc hv PolyTM.gIntMul
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair htail (PolyTM.ite hhead hmul hacc))
  have hFold := PolyTM.listFoldl splitEncIntVec2 hStep (Polynomial.C 25 * Polynomial.X + Polynomial.C 50)
    (fun u s₀ l k _ => by
      cases u
      have hlen_rem : ∀ (vs : List IntVec2) (st : List Bool × GaussianInt),
          (vs.foldl (fun s v => step ((), s, v)) st).1.length ≤ st.1.length := by
        intro vs; induction vs with
        | nil => intro st; exact le_rfl
        | cons v rest ih => intro st; simp only [List.foldl_cons]; exact le_trans (ih _) (by simp [step])
      have hns_le : ∀ (vs : List IntVec2) (st : List Bool × GaussianInt),
          (vs.foldl (fun s v => step ((), s, v)) st).2.normSq ≤
          st.2.normSq * (vs.map IntVec2.normSq).prod := by
        intro vs; induction vs with
        | nil => intro st; simp
        | cons v rest ih =>
          intro st; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          have h1 : (step ((), st, v)).2.normSq ≤ st.2.normSq * v.normSq := by
            dsimp only [step]
            cases st.1.headD false
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_mul_of_pos_right _ v.normSq_pos
            · simp only [↓reduceIte, GaussianInt.normSq_mul]
              exact le_rfl
          calc (rest.foldl (fun s v => step ((), s, v)) (step ((), st, v))).2.normSq
              ≤ (step ((), st, v)).2.normSq * (rest.map IntVec2.normSq).prod := ih _
            _ ≤ (st.2.normSq * v.normSq) * (rest.map IntVec2.normSq).prod := Nat.mul_le_mul_right _ h1
            _ = st.2.normSq * (v.normSq * (rest.map IntVec2.normSq).prod) := by ring
      have hprod_bl : ∀ (vs : List IntVec2),
          natBitLen (vs.map IntVec2.normSq).prod ≤ 3 * (encList encIntVec2 vs).length + 1 := by
        intro vs; induction vs with
        | nil => simp [natBitLen, encList]
        | cons v rest ih =>
          simp only [List.map_cons, List.prod_cons, encList, List.length_cons, List.length_append]
          have hv_bl : natBitLen v.normSq ≤ 2 * (encIntVec2 v).length + 1 := by
            have ha := natBitLen_le_encNat_length v.a.natAbs
            have hb := natBitLen_le_encNat_length v.b.natAbs
            have ha_lt : v.a.natAbs < 2 ^ (encInt v.a).length := by
              have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v.a.natAbs
              unfold natBitLen at ha
              unfold encInt; simp only [List.length_cons]
              exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
            have hb_lt : v.b.natAbs < 2 ^ (encInt v.b).length := by
              have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v.b.natAbs
              unfold natBitLen at hb
              unfold encInt; simp only [List.length_cons]
              exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
            have hns_lt : v.normSq < 2 ^ (2 * (encIntVec2 v).length + 1) := by
              unfold IntVec2.normSq encIntVec2
              rw [List.length_append]
              have h1 : v.a.natAbs ^ 2 < 2 ^ (2 * (encInt v.a).length) := by
                rw [pow_two, two_mul, pow_add]; exact Nat.mul_lt_mul'' ha_lt ha_lt
              have h2 : v.b.natAbs ^ 2 < 2 ^ (2 * (encInt v.b).length) := by
                rw [pow_two, two_mul, pow_add]; exact Nat.mul_lt_mul'' hb_lt hb_lt
              have h3 : 2 ^ (2 * (encInt v.a).length) ≤ 2 ^ (2 * ((encInt v.a).length + (encInt v.b).length)) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              have h4 : 2 ^ (2 * (encInt v.b).length) ≤ 2 ^ (2 * ((encInt v.a).length + (encInt v.b).length)) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              have h5 : 2 ^ (2 * ((encInt v.a).length + (encInt v.b).length) + 1) =
                  2 ^ (2 * ((encInt v.a).length + (encInt v.b).length)) +
                  2 ^ (2 * ((encInt v.a).length + (encInt v.b).length)) := by rw [pow_succ]; ring
              omega
            change Nat.log 2 v.normSq + 1 ≤ 2 * (encIntVec2 v).length + 1
            have hlog := Nat.log_lt_of_lt_pow (Nat.ne_of_gt v.normSq_pos) hns_lt
            omega
          have hmul_bl := natBitLen_mul_le v.normSq (rest.map IntVec2.normSq).prod
          omega
      have htake_prod : ((l.take k).map IntVec2.normSq).prod ≤ (l.map IntVec2.normSq).prod := by
        have hpos : ∀ xs : List IntVec2, 1 ≤ (xs.map IntVec2.normSq).prod := by
          intro xs; induction xs with
          | nil => simp
          | cons v _ ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos v.normSq_pos ih
        conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.prod_append]
        exact Nat.le_mul_of_pos_right _ (hpos (l.drop k))
      set N := (encProd encUnit (encProd eSt (encList encIntVec2)) ((), s₀, l)).length
      have hs0_len : (eSt s₀).length ≤ N :=
        le_trans (left_le_encProd_length eSt (encList encIntVec2) (s₀, l))
          (right_le_encProd_length encUnit (encProd eSt (encList encIntVec2)) ((), s₀, l))
      have hl_len : (encList encIntVec2 l).length ≤ N :=
        le_trans (right_le_encProd_length eSt (encList encIntVec2) (s₀, l))
          (right_le_encProd_length encUnit (encProd eSt (encList encIntVec2)) ((), s₀, l))
      have hs0_g_len : (encGaussianInt s₀.2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encBool) encGaussianInt s₀) hs0_len
      have hs0_ns_bl : natBitLen s₀.2.normSq ≤ 2 * N + 2 := by
        have ha := natBitLen_le_encNat_length s₀.2.re.natAbs
        have hb := natBitLen_le_encNat_length s₀.2.im.natAbs
        have ha_len : (encInt s₀.2.re).length ≤ N := by
          unfold encGaussianInt at hs0_g_len; rw [List.length_append] at hs0_g_len; omega
        have hb_len : (encInt s₀.2.im).length ≤ N := by
          unfold encGaussianInt at hs0_g_len; rw [List.length_append] at hs0_g_len; omega
        have ha_lt : s₀.2.re.natAbs < 2 ^ N := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀.2.re.natAbs
          unfold natBitLen at ha
          unfold encInt at ha_len; simp only [List.length_cons] at ha_len
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hb_lt : s₀.2.im.natAbs < 2 ^ N := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀.2.im.natAbs
          unfold natBitLen at hb
          unfold encInt at hb_len; simp only [List.length_cons] at hb_len
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hns_lt : s₀.2.normSq < 2 ^ (2 * N + 1) := by
          unfold GaussianInt.normSq
          have h1 : s₀.2.re.natAbs ^ 2 < 2 ^ (2 * N) := by
            rw [pow_two, two_mul, pow_add]; exact Nat.mul_lt_mul'' ha_lt ha_lt
          have h2 : s₀.2.im.natAbs ^ 2 < 2 ^ (2 * N) := by
            rw [pow_two, two_mul, pow_add]; exact Nat.mul_lt_mul'' hb_lt hb_lt
          have h5 : 2 ^ (2 * N + 1) = 2 ^ (2 * N) + 2 ^ (2 * N) := by rw [pow_succ]; ring
          omega
        change Nat.log 2 s₀.2.normSq + 1 ≤ 2 * N + 2
        by_cases h0 : s₀.2.normSq = 0
        · rw [h0]; simp
        · have hlog := Nat.log_lt_of_lt_pow h0 hns_lt; omega
      set r := (l.take k).foldl (fun s v => step ((), s, v)) s₀
      have hr_ns_bl : natBitLen r.2.normSq ≤ 5 * N + 5 := by
        have h1 := hns_le (l.take k) s₀
        have h2 : r.2.normSq ≤ s₀.2.normSq * (l.map IntVec2.normSq).prod :=
          le_trans h1 (Nat.mul_le_mul_left _ htake_prod)
        have h3 : natBitLen r.2.normSq ≤ natBitLen (s₀.2.normSq * (l.map IntVec2.normSq).prod) :=
          Nat.add_le_add_right (Nat.log_mono_right h2) 1
        have h4 := natBitLen_mul_le s₀.2.normSq (l.map IntVec2.normSq).prod
        have h5 := hprod_bl l
        omega
      have hre_bl : natBitLen r.2.re.natAbs ≤ 5 * N + 5 := by
        have hle : r.2.re.natAbs ≤ r.2.normSq := by
          unfold GaussianInt.normSq
          exact le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_add_right _ _)
        exact le_trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1) hr_ns_bl
      have him_bl : natBitLen r.2.im.natAbs ≤ 5 * N + 5 := by
        have hle : r.2.im.natAbs ≤ r.2.normSq := by
          unfold GaussianInt.normSq
          exact le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_add_left _ _)
        exact le_trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1) hr_ns_bl
      have hlen_enc : ∀ bs : List Bool, (encList encBool bs).length = 2 * bs.length + 1 := by
        intro bs; induction bs with
        | nil => simp [encList]
        | cons _ _ ih => simp [encList, encBool, ih]; omega
      have hr_rem : (encList encBool r.1).length ≤ N := by
        have h1 : r.1.length ≤ s₀.1.length := hlen_rem (l.take k) s₀
        have h2 := left_le_encProd_length (encList encBool) encGaussianInt s₀
        dsimp only [eSt] at hs0_len
        rw [hlen_enc] at h2 ⊢; omega
      have hre_e := encNat_length_le r.2.re.natAbs
      have him_e := encNat_length_le r.2.im.natAbs
      dsimp only [eSt]
      rw [encProd_length]
      unfold encGaussianInt encInt
      simp only [List.length_append, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  let eIn := encProd (encList encIntVec2) (encList encBool)
  have hPrep : PolyTM eIn (encProd encUnit (encProd eSt (encList encIntVec2)))
      (fun p => ((), ((p.2, ⟨1, 0⟩), p.1))) :=
    PolyTM.pair (PolyTM.const eIn encUnit ())
      (PolyTM.pair (PolyTM.pair PolyTM.snd (PolyTM.const eIn encGaussianInt ⟨1, 0⟩)) PolyTM.fst)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of (PolyTM.comp' hPrep hFold))

end RowSystemEval


/-! ## Part 3: Appendix E Corollary 52 (`cor:few-square-classes`) in `TM2ComputableInPolyTime` -/

section FewSquareClassesMath

/-! ### 3A. Edge-Basis Extraction (`hasFewSquareClasses_iff_edgeBasis`) -/

/-- A natural number is a square in `ℚ` iff it is a square in `ℕ`. -/
private lemma rat_sq_of_nat (n : ℕ) : (∃ q : ℚ, (n : ℚ) = q ^ 2) ↔ (∃ k : ℕ, n = k ^ 2) := by
  constructor
  · rintro ⟨q, hq⟩
    have h1 : (n : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
      have hq' : (n : ℚ) = (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 := by
        rw [hq, ← div_pow, Rat.num_div_den]
      have hden_ne : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_pos.ne')
      have h2 : (n : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := (eq_div_iff hden_ne).mp hq'
      exact_mod_cast h2
    have hnat : n * q.den ^ 2 = q.num.natAbs ^ 2 := by
      have h1' : ((n * q.den ^ 2 : ℕ) : ℤ) = ((q.num.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]; exact h1
      exact Int.ofNat.inj h1'
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨n, by linarith⟩
    have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
    have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
    rw [hden1, mul_one] at hnat
    exact ⟨q.num.natAbs, hnat⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℚ), by push_cast; rfl⟩

private lemma nat_isSquare_iff_sqrt (n : ℕ) : (∃ k : ℕ, n = k ^ 2) ↔ Nat.sqrt n ^ 2 = n := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [pow_two, pow_two, Nat.sqrt_eq]
  · intro h
    exact ⟨Nat.sqrt n, h.symm⟩

/-- Pure `𝔽₂`-basis extraction: if positive integers `d : Fin m → ℕ` are spanned mod `(ℚˣ)²`
by `r` positive rationals `g : Fin r → ℚ`, then they are spanned mod `(ℚˣ)²` by at most `r`
elements of `{d e}` themselves (with integer square certificates). -/
private lemma fin_sqClass_edge_basis {m r : ℕ} (d : Fin m → ℕ) (hd : ∀ e, 0 < d e)
    (g : Fin r → ℚ) (hg : ∀ j, 0 < g j)
    (hspan : ∀ e : Fin m, ∃ (A : Finset (Fin r)) (q : ℚ), (d e : ℚ) * (∏ j ∈ A, g j) = q ^ 2) :
    ∃ (r' : ℕ), r' ≤ r ∧
      ∃ (idxs : Fin r' → Fin m) (B : Fin m → Finset (Fin r')),
        ∀ e : Fin m, ∃ s : ℕ, d e * (∏ j ∈ B e, d (idxs j)) = s ^ 2 := by
  induction r generalizing d with
  | zero =>
    refine ⟨0, le_rfl, Fin.elim0, fun _ => ∅, fun e => ?_⟩
    rcases hspan e with ⟨A, q, hq⟩
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    simp only [Finset.prod_empty, mul_one] at hq ⊢
    exact (rat_sq_of_nat (d e)).mp ⟨q, hq⟩
  | succ r ih =>
    choose A q hAq using hspan
    let g' : Fin r → ℚ := fun j => g j.castSucc
    have hg' : ∀ j, 0 < g' j := fun j => hg j.castSucc
    by_cases hex : ∃ e₀ : Fin m, Fin.last r ∈ A e₀
    · rcases hex with ⟨e₀, he₀⟩
      let d' : Fin m → ℕ := fun e => if Fin.last r ∈ A e then d e * d e₀ else d e
      have hd' : ∀ e, 0 < d' e := fun e => by
        dsimp only [d']; split
        · exact Nat.mul_pos (hd e) (hd e₀)
        · exact hd e
      have hspan' : ∀ e : Fin m, ∃ (A' : Finset (Fin r)) (q' : ℚ), (d' e : ℚ) * (∏ j ∈ A', g' j) = q' ^ 2 := by
        intro e
        let proj (S : Finset (Fin (r + 1))) : Finset (Fin r) :=
          Finset.univ.filter fun j : Fin r => j.castSucc ∈ S
        have hsplit : ∀ S : Finset (Fin (r + 1)),
            (∏ j ∈ S, g j) = (if Fin.last r ∈ S then g (Fin.last r) else 1) * (∏ j ∈ proj S, g' j) := by
          intro S
          have h1 : (∏ j ∈ S, g j) = ∏ j : Fin (r + 1), if j ∈ S then g j else 1 := by
            rw [Finset.prod_ite_mem, Finset.univ_inter]
          rw [h1, Fin.prod_univ_castSucc, mul_comm]
          congr 1
          rw [Finset.prod_filter]
        by_cases he : Fin.last r ∈ A e
        · -- Symmetric difference of `proj (A e)` and `proj (A e₀)`
          let S₁ := proj (A e)
          let S₂ := proj (A e₀)
          let A' := symmDiff S₁ S₂
          have hprod_mul : (∏ j ∈ S₁, g' j) * (∏ j ∈ S₂, g' j) =
              (∏ j ∈ A', g' j) * (∏ j ∈ S₁ ∩ S₂, g' j) ^ 2 := by
            have h1 : S₁ = (S₁ \ S₂) ∪ (S₁ ∩ S₂) := (Finset.sdiff_union_inter S₁ S₂).symm
            have h2 : S₂ = (S₂ \ S₁) ∪ (S₁ ∩ S₂) := by
              rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S₂ S₁).symm
            have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := Finset.disjoint_sdiff_inter S₁ S₂
            have hd2 : Disjoint (S₂ \ S₁) (S₁ ∩ S₂) := by
              rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S₂ S₁
            have hd3 : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
              Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1)
            have hsd : A' = (S₁ \ S₂) ∪ (S₂ \ S₁) := by ext x; simp [A', Finset.mem_symmDiff]
            calc (∏ j ∈ S₁, g' j) * (∏ j ∈ S₂, g' j)
                = (∏ j ∈ (S₁ \ S₂) ∪ (S₁ ∩ S₂), g' j) * (∏ j ∈ (S₂ \ S₁) ∪ (S₁ ∩ S₂), g' j) := by rw [← h1, ← h2]
              _ = ((∏ j ∈ S₁ \ S₂, g' j) * (∏ j ∈ S₁ ∩ S₂, g' j)) *
                  ((∏ j ∈ S₂ \ S₁, g' j) * (∏ j ∈ S₁ ∩ S₂, g' j)) := by rw [Finset.prod_union hd1, Finset.prod_union hd2]
              _ = ((∏ j ∈ S₁ \ S₂, g' j) * (∏ j ∈ S₂ \ S₁, g' j)) * (∏ j ∈ S₁ ∩ S₂, g' j) ^ 2 := by ring
              _ = (∏ j ∈ A', g' j) * (∏ j ∈ S₁ ∩ S₂, g' j) ^ 2 := by rw [hsd, Finset.prod_union hd3]
          have hmul : ((d e : ℚ) * (∏ j ∈ A e, g j)) * ((d e₀ : ℚ) * (∏ j ∈ A e₀, g j)) = (q e * q e₀) ^ 2 := by
            rw [hAq e, hAq e₀]; ring
          rw [hsplit (A e), hsplit (A e₀), if_pos he, if_pos he₀] at hmul
          have hg_ne : g (Fin.last r) ≠ 0 := ne_of_gt (hg (Fin.last r))
          have hi_ne : (∏ j ∈ S₁ ∩ S₂, g' j) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (hg' j))
          refine ⟨A', (q e * q e₀) / (g (Fin.last r) * ∏ j ∈ S₁ ∩ S₂, g' j), ?_⟩
          have hd'_eq : (d' e : ℚ) = (d e : ℚ) * (d e₀ : ℚ) := by simp [d', he]
          rw [hd'_eq]
          have hmul2 : ((d e : ℚ) * (d e₀ : ℚ) * (∏ j ∈ A', g' j)) *
              (g (Fin.last r) * ∏ j ∈ S₁ ∩ S₂, g' j) ^ 2 = (q e * q e₀) ^ 2 := by
            calc ((d e : ℚ) * (d e₀ : ℚ) * (∏ j ∈ A', g' j)) * (g (Fin.last r) * ∏ j ∈ S₁ ∩ S₂, g' j) ^ 2
                = (d e : ℚ) * (d e₀ : ℚ) * g (Fin.last r) ^ 2 * ((∏ j ∈ A', g' j) * (∏ j ∈ S₁ ∩ S₂, g' j) ^ 2) := by ring
              _ = (d e : ℚ) * (d e₀ : ℚ) * g (Fin.last r) ^ 2 * ((∏ j ∈ S₁, g' j) * (∏ j ∈ S₂, g' j)) := by rw [hprod_mul]
              _ = ((d e : ℚ) * (g (Fin.last r) * ∏ j ∈ S₁, g' j)) * ((d e₀ : ℚ) * (g (Fin.last r) * ∏ j ∈ S₂, g' j)) := by ring
              _ = (q e * q e₀) ^ 2 := hmul
          rw [div_pow]
          exact eq_div_of_mul_eq (pow_ne_zero 2 (mul_ne_zero hg_ne hi_ne)) hmul2
        · refine ⟨proj (A e), q e, ?_⟩
          have hd'_eq : (d' e : ℚ) = (d e : ℚ) := by simp [d', he]
          rw [hd'_eq]
          have h1 := hAq e
          rw [hsplit (A e), if_neg he, one_mul] at h1
          exact h1
      rcases ih d' hd' g' hg' hspan' with ⟨r', hr', idxs', B', hB'⟩
      -- Add `e₀` as the `(r' + 1)`-th generator
      let c_flag (e : Fin m) : ℕ := if Fin.last r ∈ A e then 1 else 0
      let B_new (e : Fin m) : Finset (Fin (r' + 1)) :=
        (B' e).map ⟨Fin.castSucc, Fin.castSucc_injective r'⟩ ∪
          if (c_flag e + ∑ j ∈ B' e, c_flag (idxs' j)) % 2 = 1 then {Fin.last r'} else ∅
      let idxs : Fin (r' + 1) → Fin m := Fin.snoc idxs' e₀
      refine ⟨r' + 1, Nat.succ_le_succ hr', idxs, B_new, fun e => ?_⟩
      rcases hB' e with ⟨s, hs⟩
      -- Rewrite `d' x = d x * d e₀ ^ c_flag x`
      have hd'_pow : ∀ x : Fin m, d' x = d x * d e₀ ^ c_flag x := fun x => by
        dsimp only [d', c_flag]; split <;> simp
      have hprod_d' : (∏ j ∈ B' e, d' (idxs' j)) =
          (∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ (∑ j ∈ B' e, c_flag (idxs' j)) := by
        have h1 : (∏ j ∈ B' e, d' (idxs' j)) = ∏ j ∈ B' e, (d (idxs' j) * d e₀ ^ c_flag (idxs' j)) :=
          Finset.prod_congr rfl (fun j _ => hd'_pow (idxs' j))
        rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum (B' e) (fun j => c_flag (idxs' j)) (d e₀)]
      have hprod_cast : (∏ j ∈ (B' e).map ⟨Fin.castSucc, Fin.castSucc_injective r'⟩,
          d (idxs j)) = ∏ j ∈ B' e, d (idxs' j) := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl (fun j _ => by simp [idxs, Fin.snoc_castSucc])
      have hdisj : Disjoint ((B' e).map ⟨Fin.castSucc, Fin.castSucc_injective r'⟩) {Fin.last r'} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_map]
        rintro ⟨j, _, hj⟩
        exact Fin.castSucc_ne_last j hj
      set k := c_flag e + ∑ j ∈ B' e, c_flag (idxs' j)
      have hs_eq : d e * (∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ k = s ^ 2 := by
        calc d e * (∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ k
            = (d e * d e₀ ^ c_flag e) * ((∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ (∑ j ∈ B' e, c_flag (idxs' j))) := by
                rw [pow_add]; ring
          _ = d' e * (∏ j ∈ B' e, d' (idxs' j)) := by rw [← hd'_pow e, ← hprod_d']
          _ = s ^ 2 := hs
      have hde0_ne : (d e₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd e₀))
      by_cases hpar : k % 2 = 1
      · have hB_eq : (∏ j ∈ B_new e, d (idxs j)) =
            (∏ j ∈ B' e, d (idxs' j)) * d e₀ := by
          dsimp only [B_new]
          rw [if_pos hpar, Finset.prod_union hdisj, hprod_cast, Finset.prod_singleton]
          dsimp only [idxs]; rw [Fin.snoc_last]
        rw [hB_eq]
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        refine (rat_sq_of_nat _).mp ⟨(s : ℚ) / (d e₀ : ℚ) ^ (k / 2), ?_⟩
        rw [div_pow, ← pow_mul]
        have hq : ((d e * ((∏ j ∈ B' e, d (idxs' j)) * d e₀) : ℕ) : ℚ) * (d e₀ : ℚ) ^ (2 * (k / 2)) = (s : ℚ) ^ 2 := by
          have h1 : (d e * ((∏ j ∈ B' e, d (idxs' j)) * d e₀)) * d e₀ ^ (2 * (k / 2)) =
              d e * (∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ k := by
            conv_rhs => rw [hk_eq, pow_succ]
            ring
          exact_mod_cast (h1.trans hs_eq)
        exact eq_div_of_mul_eq (pow_ne_zero _ hde0_ne) (by rw [mul_comm (k / 2) 2]; exact hq)
      · have hB_eq : (∏ j ∈ B_new e, d (idxs j)) = ∏ j ∈ B' e, d (idxs' j) := by
          dsimp only [B_new]
          rw [if_neg hpar, Finset.union_empty, hprod_cast]
        rw [hB_eq]
        have hk_eq : k = 2 * (k / 2) := by omega
        refine (rat_sq_of_nat _).mp ⟨(s : ℚ) / (d e₀ : ℚ) ^ (k / 2), ?_⟩
        rw [div_pow, ← pow_mul]
        have hq : ((d e * (∏ j ∈ B' e, d (idxs' j)) : ℕ) : ℚ) * (d e₀ : ℚ) ^ (2 * (k / 2)) = (s : ℚ) ^ 2 := by
          have h1 : (d e * (∏ j ∈ B' e, d (idxs' j))) * d e₀ ^ (2 * (k / 2)) =
              d e * (∏ j ∈ B' e, d (idxs' j)) * d e₀ ^ k := by rw [← hk_eq]
          exact_mod_cast (h1.trans hs_eq)
        exact eq_div_of_mul_eq (pow_ne_zero _ hde0_ne) (by rw [mul_comm (k / 2) 2]; exact hq)
    · push Not at hex
      have hspan' : ∀ e : Fin m, ∃ (A' : Finset (Fin r)) (q' : ℚ), (d e : ℚ) * (∏ j ∈ A', g' j) = q' ^ 2 := by
        intro e
        let A' : Finset (Fin r) := Finset.univ.filter fun j : Fin r => j.castSucc ∈ A e
        refine ⟨A', q e, ?_⟩
        have hprod : (∏ j ∈ A e, g j) = ∏ j ∈ A', g' j := by
          have h1 : (∏ j ∈ A e, g j) = ∏ j : Fin (r + 1), if j ∈ A e then g j else 1 := by
            rw [Finset.prod_ite_mem, Finset.univ_inter]
          rw [h1, Fin.prod_univ_castSucc, if_neg (hex e), mul_one, Finset.prod_filter]
        rw [← hprod]; exact hAq e
      rcases ih d hd g' hg' hspan' with ⟨r', hr', idxs', B', hB'⟩
      exact ⟨r', Nat.le_succ_of_le hr', idxs', B', hB'⟩

/-- Every normalized edge of `normalizeConn inst` has squared norm `D^2 * ratEdgeLenSq`. -/
private lemma normalizePiece_edge_normSq (inst : ConnInstance) (i : Fin inst.n)
    (e : IntEdge) (he : e ∈ (normalizePiece inst i).edges) :
    ∃ k : ZMod ((inst.pieces i).m + 3),
      (e.toIntVec2.normSq : ℚ) = ((commonDenom inst : ℚ) ^ 2) * ratEdgeLenSq (inst.pieces i) k := by
  set D := commonDenom inst
  set P := inst.pieces i
  have hdvd := vert_den_dvd_commonDenom inst i
  unfold normalizePiece mkPolyEdges at he
  simp only [List.mem_map, List.mem_finRange, true_and] at he
  rcases he with ⟨idx, rfl⟩
  set k0 : ZMod (P.m + 3) := (idx.1 : ZMod (P.m + 3))
  have hnorm : ∀ (a b : GaussianInt) (hne : a ≠ b),
      ((IntEdge.mk a b hne).toIntVec2.normSq : ℚ) =
      (((b.re : ℚ) - (a.re : ℚ)) ^ 2 + ((b.im : ℚ) - (a.im : ℚ)) ^ 2) := by
    intro a b hne
    unfold IntEdge.toIntVec2 IntEdge.vec GaussianInt.toIntVec2 IntVec2.normSq
    have h1q : (((b.re - a.re).natAbs : ℚ) ^ 2) = ((b.re : ℚ) - (a.re : ℚ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    have h2q : (((b.im - a.im).natAbs : ℚ) ^ 2) = ((b.im : ℚ) - (a.im : ℚ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    change (((b.re - a.re).natAbs ^ 2 + (b.im - a.im).natAbs ^ 2 : ℕ) : ℚ) = _
    push_cast; linarith
  rw [hnorm]
  by_cases hccw : isCCWInt P.m (scaledVerts D P) = true
  · have hv : orientedScaledVerts D P = scaledVerts D P := by
      unfold orientedScaledVerts; exact if_pos hccw
    rw [hv]
    simp only [scaledVerts, scalePtToGaussian]
    refine ⟨k0, ?_⟩
    rw [scaleRatToInt_cast_rat (hdvd (k0 + 1)).1, scaleRatToInt_cast_rat (hdvd k0).1,
        scaleRatToInt_cast_rat (hdvd (k0 + 1)).2, scaleRatToInt_cast_rat (hdvd k0).2]
    unfold ratEdgeLenSq; ring
  · have hv : orientedScaledVerts D P = fun k => scaledVerts D P (-k) := by
      unfold orientedScaledVerts; exact if_neg hccw
    rw [hv]
    simp only [scaledVerts, scalePtToGaussian]
    refine ⟨-(k0 + 1), ?_⟩
    have hneg : -(k0 + 1) + 1 = -k0 := by ring
    rw [scaleRatToInt_cast_rat (hdvd (-(k0 + 1))).1, scaleRatToInt_cast_rat (hdvd (-k0)).1,
        scaleRatToInt_cast_rat (hdvd (-(k0 + 1))).2, scaleRatToInt_cast_rat (hdvd (-k0)).2]
    unfold ratEdgeLenSq; rw [hneg]; ring

private lemma ratEdgeLenSq_mem_normalizePiece (inst : ConnInstance) (i : Fin inst.n)
    (k : ZMod ((inst.pieces i).m + 3)) :
    ∃ e ∈ (normalizePiece inst i).edges,
      (e.toIntVec2.normSq : ℚ) = ((commonDenom inst : ℚ) ^ 2) * ratEdgeLenSq (inst.pieces i) k := by
  let D := commonDenom inst
  let P := inst.pieces i
  haveI : NeZero (P.m + 3) := ⟨Nat.succ_ne_zero _⟩
  have hdvd := vert_den_dvd_commonDenom inst i
  have hnorm : ∀ (a b : GaussianInt) (hne : a ≠ b),
      ((IntEdge.mk a b hne).toIntVec2.normSq : ℚ) =
      (((b.re : ℚ) - (a.re : ℚ)) ^ 2 + ((b.im : ℚ) - (a.im : ℚ)) ^ 2) := by
    intro a b hne
    unfold IntEdge.toIntVec2 IntEdge.vec GaussianInt.toIntVec2 IntVec2.normSq
    have h1q : (((b.re - a.re).natAbs : ℚ) ^ 2) = ((b.re : ℚ) - (a.re : ℚ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    have h2q : (((b.im - a.im).natAbs : ℚ) ^ 2) = ((b.im : ℚ) - (a.im : ℚ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
    change (((b.re - a.re).natAbs ^ 2 + (b.im - a.im).natAbs ^ 2 : ℕ) : ℚ) = _
    push_cast; linarith
  by_cases hccw : isCCWInt P.m (scaledVerts D P) = true
  · let idx : Fin (P.m + 3) := ⟨k.val, ZMod.val_lt k⟩
    refine ⟨⟨orientedScaledVerts D P (idx.1 : ZMod (P.m + 3)),
             orientedScaledVerts D P ((idx.1 : ZMod (P.m + 3)) + 1),
             orientedScaledVerts_ne_succ (commonDenom_pos inst) P hdvd _⟩, ?_, ?_⟩
    · unfold normalizePiece mkPolyEdges
      exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
    · rw [hnorm]
      have hk : ((idx.1 : ZMod (P.m + 3))) = k := ZMod.natCast_zmod_val k
      have hv : orientedScaledVerts D P = scaledVerts D P := by
        unfold orientedScaledVerts; exact if_pos hccw
      rw [hv, hk]
      simp only [scaledVerts, scalePtToGaussian]
      rw [scaleRatToInt_cast_rat (hdvd (k + 1)).1, scaleRatToInt_cast_rat (hdvd k).1,
          scaleRatToInt_cast_rat (hdvd (k + 1)).2, scaleRatToInt_cast_rat (hdvd k).2]
      unfold ratEdgeLenSq; dsimp only [P, D]; ring
  · let k' : ZMod (P.m + 3) := -(k + 1)
    let idx : Fin (P.m + 3) := ⟨k'.val, ZMod.val_lt k'⟩
    refine ⟨⟨orientedScaledVerts D P (idx.1 : ZMod (P.m + 3)),
             orientedScaledVerts D P ((idx.1 : ZMod (P.m + 3)) + 1),
             orientedScaledVerts_ne_succ (commonDenom_pos inst) P hdvd _⟩, ?_, ?_⟩
    · unfold normalizePiece mkPolyEdges
      exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
    · rw [hnorm]
      have hk : ((idx.1 : ZMod (P.m + 3))) = k' := ZMod.natCast_zmod_val k'
      have hk1 : -k' = k + 1 := by simp [k']
      have hk2 : -(k' + 1) = k := by dsimp only [k']; ring
      have hv : orientedScaledVerts D P = fun x => scaledVerts D P (-x) := by
        unfold orientedScaledVerts; exact if_neg hccw
      rw [hv, hk]
      dsimp only
      rw [hk1, hk2]
      simp only [scaledVerts, scalePtToGaussian]
      rw [scaleRatToInt_cast_rat (hdvd k).1, scaleRatToInt_cast_rat (hdvd (k + 1)).1,
          scaleRatToInt_cast_rat (hdvd k).2, scaleRatToInt_cast_rat (hdvd (k + 1)).2]
      unfold ratEdgeLenSq; dsimp only [P, D]; ring

/-- Equivalence between `HasFewSquareClasses c inst` and an integer square-class basis chosen
directly from the normalized edge vectors of `connToRowSystemPoly (normalizeConn inst)`. -/
private lemma hasFewSquareClasses_iff_edgeBasis (c : ℕ) (inst : ConnInstance) :
    let S := connToRowSystemPoly (normalizeConn inst)
    HasFewSquareClasses c inst ↔
      ∃ (r : ℕ) (idxs : Fin r → Fin S.m) (B : Fin S.m → Finset (Fin r)),
        2 ^ r ≤ (encodeConn inst).length ^ c ∧
        ∀ e : Fin S.m,
          Nat.sqrt ((S.vecs e).normSq * ∏ j ∈ B e, (S.vecs (idxs j)).normSq) ^ 2 =
            (S.vecs e).normSq * ∏ j ∈ B e, (S.vecs (idxs j)).normSq := by
  intro S
  set D := commonDenom inst
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (commonDenom_pos inst))
  have hS_vecs : ∀ e : Fin S.m,
      ∃ (i : Fin inst.n) (k : ZMod ((inst.pieces i).m + 3)),
        ((S.vecs e).normSq : ℚ) = (D : ℚ) ^ 2 * ratEdgeLenSq (inst.pieces i) k := by
    intro e
    have hmem : (normalizeConn inst).allEdges.get e ∈ (normalizeConn inst).allEdges := List.get_mem _ _
    unfold NormalizedConnInstance.allEdges at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨i, _, he⟩
    rcases normalizePiece_edge_normSq inst i _ he with ⟨k, hk⟩
    exact ⟨i, k, hk⟩
  have hRat_vecs : ∀ (i : Fin inst.n) (k : ZMod ((inst.pieces i).m + 3)),
      ∃ e : Fin S.m, ((S.vecs e).normSq : ℚ) = (D : ℚ) ^ 2 * ratEdgeLenSq (inst.pieces i) k := by
    intro i k
    rcases ratEdgeLenSq_mem_normalizePiece inst i k with ⟨ed, hed, hnorm⟩
    have hmem : ed ∈ (normalizeConn inst).allEdges := by
      unfold NormalizedConnInstance.allEdges
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hed⟩
    rcases List.mem_iff_get.mp hmem with ⟨e, he⟩
    refine ⟨e, ?_⟩
    change (((normalizeConn inst).allEdges.get e).toIntVec2.normSq : ℚ) = _
    rw [he]; exact hnorm
  constructor
  · rintro ⟨r, g, hr, hg, hgen⟩
    have hspan : ∀ e : Fin S.m, ∃ (A : Finset (Fin r)) (q : ℚ),
        ((S.vecs e).normSq : ℚ) * (∏ j ∈ A, g j) = q ^ 2 := by
      intro e
      rcases hS_vecs e with ⟨i, k, hik⟩
      rcases hgen i k with ⟨A, q, hq⟩
      refine ⟨A, (D : ℚ) * q, ?_⟩
      rw [hik, mul_assoc, hq]; ring
    rcases fin_sqClass_edge_basis (fun e => (S.vecs e).normSq) (fun e => (S.vecs e).normSq_pos) g hg hspan with
      ⟨r', hr', idxs, B, hB⟩
    refine ⟨r', idxs, B, le_trans (Nat.pow_le_pow_right (by norm_num) hr') hr, fun e => ?_⟩
    exact (nat_isSquare_iff_sqrt _).mp (hB e)
  · rintro ⟨r, idxs, B, hr, hsqrt⟩
    refine ⟨r, fun j => ((S.vecs (idxs j)).normSq : ℚ), hr,
      fun j => Nat.cast_pos.mpr (S.vecs (idxs j)).normSq_pos, fun i k => ?_⟩
    rcases hRat_vecs i k with ⟨e, he⟩
    rcases (nat_isSquare_iff_sqrt _).mpr (hsqrt e) with ⟨s, hs⟩
    refine ⟨B e, (s : ℚ) / (D : ℚ), ?_⟩
    rw [div_pow]
    have hq : ((S.vecs e).normSq : ℚ) * (∏ j ∈ B e, ((S.vecs (idxs j)).normSq : ℚ)) = (s : ℚ) ^ 2 := by
      exact_mod_cast hs
    rw [he] at hq
    have hq' : (ratEdgeLenSq (inst.pieces i) k * ∏ j ∈ B e, ((S.vecs (idxs j)).normSq : ℚ)) * (D : ℚ) ^ 2 = (s : ℚ) ^ 2 := by
      linarith
    exact eq_div_of_mul_eq (pow_ne_zero 2 hD_ne) hq'

/-! ### 3B. Degree-`2^r` Radical Separation Bound (`sqClass_radical_gap`) -/

/-- Multiply two `ℤ[X]`-linear combinations of square-root basis monomials `∏_{j : B j} √(g j)`. -/
private noncomputable def radPolyMul {r : ℕ} (g : Fin r → ℕ)
    (f₁ f₂ : (Fin r → Bool) → Polynomial ℤ) : (Fin r → Bool) → Polynomial ℤ :=
  fun C => ∑ A : Fin r → Bool,
    f₁ A * f₂ (fun j => xor (A j) (C j)) *
      Polynomial.C ((∏ j : Fin r, if A j && xor (A j) (C j) then g j else 1 : ℕ) : ℤ)

/-- Evaluate a `ℤ[X]`-linear combination of square-root basis monomials under sign assignment `σ`. -/
private noncomputable def evalRadPoly {r : ℕ} (g : Fin r → ℕ) (σ : Fin r → Bool)
    (F : (Fin r → Bool) → Polynomial ℤ) : Polynomial ℝ :=
  ∑ B : Fin r → Bool,
    (F B).map (Int.castRingHom ℝ) *
      Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)

private lemma rad_bool_mul_eq (a b s : Bool) (n : ℕ) :
    ((if a && b then n else 1 : ℕ) : ℝ) *
      (if xor a b then (if s then (1 : ℝ) else -1) * Real.sqrt (n : ℝ) else 1) =
    (if a then (if s then (1 : ℝ) else -1) * Real.sqrt (n : ℝ) else 1) *
      (if b then (if s then (1 : ℝ) else -1) * Real.sqrt (n : ℝ) else 1) := by
  have hsq := Real.mul_self_sqrt (Nat.cast_nonneg n)
  cases a <;> cases b <;> cases s <;> simp [hsq]

set_option maxHeartbeats 400000 in
private lemma evalRadPoly_mul {r : ℕ} (g : Fin r → ℕ) (σ : Fin r → Bool)
    (f₁ f₂ : (Fin r → Bool) → Polynomial ℤ) :
    evalRadPoly g σ (radPolyMul g f₁ f₂) = evalRadPoly g σ f₁ * evalRadPoly g σ f₂ := by
  unfold evalRadPoly radPolyMul
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Swap outer sums on LHS and reindex `C ↦ B = A xor C`
  have hmap_sum : ∀ C : Fin r → Bool,
      (∑ A : Fin r → Bool, f₁ A * f₂ (fun j => xor (A j) (C j)) *
        Polynomial.C ((∏ j : Fin r, if A j && xor (A j) (C j) then g j else 1 : ℕ) : ℤ)).map (Int.castRingHom ℝ) =
      ∑ A : Fin r → Bool, (f₁ A).map (Int.castRingHom ℝ) * (f₂ (fun j => xor (A j) (C j))).map (Int.castRingHom ℝ) *
        Polynomial.C ((∏ j : Fin r, if A j && xor (A j) (C j) then g j else 1 : ℕ) : ℝ) := by
    intro C
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
  simp_rw [hmap_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  let e : (Fin r → Bool) ≃ (Fin r → Bool) :=
    { toFun := fun C j => xor (A j) (C j)
      invFun := fun B j => xor (A j) (B j)
      left_inv := fun C => by funext j; dsimp only; cases A j <;> cases C j <;> rfl
      right_inv := fun B => by funext j; dsimp only; cases A j <;> cases B j <;> rfl }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have hC : (fun j => xor (A j) (e.symm B j)) = B := e.right_inv B
  have hC_j : ∀ j, (A j ^^ e.symm B j) = B j := fun j => congrFun hC j
  simp_rw [hC, hC_j]
  have hprod : ((∏ j : Fin r, if A j && B j then g j else 1 : ℕ) : ℝ) *
      (∏ j : Fin r, if e.symm B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) =
      (∏ j : Fin r, if A j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) *
      (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) := by
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact rad_bool_mul_eq (A j) (B j) (σ j) (g j)
  have hC_mul : Polynomial.C ((∏ j : Fin r, if A j && B j then g j else 1 : ℕ) : ℝ) *
      Polynomial.C (∏ j : Fin r, if e.symm B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) =
      Polynomial.C (∏ j : Fin r, if A j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) *
      Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, hprod]
  calc (f₁ A).map (Int.castRingHom ℝ) * (f₂ B).map (Int.castRingHom ℝ) *
        Polynomial.C ((∏ j : Fin r, if A j && B j then g j else 1 : ℕ) : ℝ) *
        Polynomial.C (∏ j : Fin r, if e.symm B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)
      = (f₁ A).map (Int.castRingHom ℝ) * (f₂ B).map (Int.castRingHom ℝ) *
        (Polynomial.C ((∏ j : Fin r, if A j && B j then g j else 1 : ℕ) : ℝ) *
         Polynomial.C (∏ j : Fin r, if e.symm B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) := by ring
    _ = (f₁ A).map (Int.castRingHom ℝ) * (f₂ B).map (Int.castRingHom ℝ) *
        (Polynomial.C (∏ j : Fin r, if A j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) *
         Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) := by rw [hC_mul]
    _ = _ := by ring

/-- Eliminate all `r` square roots by taking the norm over `σ : Fin r → Bool` in `ℤ[X]`. -/
private noncomputable def elimSqrt : (r : ℕ) → (Fin r → ℕ) → ((Fin r → Bool) → Polynomial ℤ) → Polynomial ℤ
  | 0, _, F => F Fin.elim0
  | r + 1, g, F =>
    let g' : Fin r → ℕ := fun j => g j.castSucc
    let A : (Fin r → Bool) → Polynomial ℤ := fun B => F (Fin.snoc B false)
    let B' : (Fin r → Bool) → Polynomial ℤ := fun B => F (Fin.snoc B true)
    let diff : (Fin r → Bool) → Polynomial ℤ :=
      fun C => radPolyMul g' A A C - Polynomial.C (g (Fin.last r) : ℤ) * radPolyMul g' B' B' C
    elimSqrt r g' diff

private lemma elimSqrt_map (r : ℕ) (g : Fin r → ℕ) (F : (Fin r → Bool) → Polynomial ℤ) :
    (elimSqrt r g F).map (Int.castRingHom ℝ) =
    ∏ σ : Fin r → Bool, evalRadPoly g σ F := by
  induction r with
  | zero =>
    rw [Fintype.prod_unique]
    unfold elimSqrt evalRadPoly
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, map_one, mul_one]
    exact congrArg (fun x => Polynomial.map (Int.castRingHom ℝ) (F x)) (Subsingleton.elim _ _)
  | succ r ih =>
    let g' : Fin r → ℕ := fun j => g j.castSucc
    let A : (Fin r → Bool) → Polynomial ℤ := fun B => F (Fin.snoc B false)
    let B' : (Fin r → Bool) → Polynomial ℤ := fun B => F (Fin.snoc B true)
    let diff : (Fin r → Bool) → Polynomial ℤ :=
      fun C => radPolyMul g' A A C - Polynomial.C (g (Fin.last r) : ℤ) * radPolyMul g' B' B' C
    change (elimSqrt r g' diff).map (Int.castRingHom ℝ) = _
    rw [ih g' diff]
    let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun := fun σ => (fun j => σ j.castSucc, σ (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun σ => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨τ, b⟩ => by ext <;> simp }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    rw [Fintype.prod_bool]
    have hsplit : ∀ b : Bool,
        evalRadPoly g (e.symm (τ, b)) F =
        evalRadPoly g' τ A +
          Polynomial.C ((if b then (1 : ℝ) else -1) * Real.sqrt (g (Fin.last r) : ℝ)) * evalRadPoly g' τ B' := by
      intro b
      unfold evalRadPoly
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [Finset.sum_add_distrib, add_comm]
      have hfalse : (∑ x : Fin r → Bool,
          (F (e.symm (x, false))).map (Int.castRingHom ℝ) *
            Polynomial.C (∏ j : Fin (r + 1), if e.symm (x, false) j then (if e.symm (τ, b) j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) =
          ∑ x : Fin r → Bool,
            (A x).map (Int.castRingHom ℝ) *
              Polynomial.C (∏ j : Fin r, if x j then (if τ j then (1 : ℝ) else -1) * Real.sqrt (g' j : ℝ) else 1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        congr 2; rw [Fin.prod_univ_castSucc]; simp [e, g']
      have htrue : (∑ x : Fin r → Bool,
          (F (e.symm (x, true))).map (Int.castRingHom ℝ) *
            Polynomial.C (∏ j : Fin (r + 1), if e.symm (x, true) j then (if e.symm (τ, b) j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) =
          Polynomial.C ((if b then (1 : ℝ) else -1) * Real.sqrt (g (Fin.last r) : ℝ)) *
          ∑ x : Fin r → Bool,
            (B' x).map (Int.castRingHom ℝ) *
              Polynomial.C (∏ j : Fin r, if x j then (if τ j then (1 : ℝ) else -1) * Real.sqrt (g' j : ℝ) else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Fin.prod_univ_castSucc]; simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, Polynomial.C_mul]
        dsimp only [B', g']; ring
      rw [hfalse, htrue]
    rw [hsplit true, hsplit false]
    have hdiff : evalRadPoly g' τ diff =
        evalRadPoly g' τ (radPolyMul g' A A) -
        Polynomial.C (g (Fin.last r) : ℝ) * evalRadPoly g' τ (radPolyMul g' B' B') := by
      unfold evalRadPoly
      have hterm : ∀ x : Fin r → Bool,
          (diff x).map (Int.castRingHom ℝ) *
            Polynomial.C (∏ j : Fin r, if x j then (if τ j then (1 : ℝ) else -1) * Real.sqrt (g' j : ℝ) else 1) =
          (radPolyMul g' A A x).map (Int.castRingHom ℝ) *
            Polynomial.C (∏ j : Fin r, if x j then (if τ j then (1 : ℝ) else -1) * Real.sqrt (g' j : ℝ) else 1) -
          Polynomial.C (g (Fin.last r) : ℝ) * ((radPolyMul g' B' B' x).map (Int.castRingHom ℝ) *
            Polynomial.C (∏ j : Fin r, if x j then (if τ j then (1 : ℝ) else -1) * Real.sqrt (g' j : ℝ) else 1)) := by
        intro x
        dsimp only [diff]
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
        simp only [eq_intCast, Int.cast_natCast]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdiff, evalRadPoly_mul, evalRadPoly_mul]
    have hsq : Polynomial.C (Real.sqrt (g (Fin.last r) : ℝ)) * Polynomial.C (Real.sqrt (g (Fin.last r) : ℝ)) =
        Polynomial.C (g (Fin.last r) : ℝ) := by
      rw [← Polynomial.C_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hpos1 : (if true = true then (1 : ℝ) else -1) * Real.sqrt (g (Fin.last r) : ℝ) = Real.sqrt (g (Fin.last r) : ℝ) := by simp
    have hneg1 : (if false = true then (1 : ℝ) else -1) * Real.sqrt (g (Fin.last r) : ℝ) = -Real.sqrt (g (Fin.last r) : ℝ) := by simp
    rw [hpos1, hneg1, Polynomial.C_neg, ← hsq]
    ring

/-- Strip the factor `X^m` from a nonzero integer polynomial `Q` to obtain `R` with `R.coeff 0 ≠ 0`. -/
private lemma exists_X_pow_mul_nz' (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (R : Polynomial ℤ), Q = Polynomial.X ^ m * R ∧ R.coeff 0 ≠ 0 := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases h0 : Q.coeff 0 = 0
    · rcases Polynomial.X_dvd_iff.mpr h0 with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := fun h => hQ (by rw [hQ', h, mul_zero])
      have hdeg : Q'.natDegree < d := by
        rw [← hn, hQ', Polynomial.natDegree_X_mul hQ'_ne]; omega
      rcases ih Q'.natDegree hdeg Q' hQ'_ne rfl with ⟨m, R, hR, hR0⟩
      refine ⟨m + 1, R, ?_, hR0⟩
      rw [hQ', hR, pow_succ]; ring
    · exact ⟨0, Q, by simp, h0⟩

/-- **Degree-`2^r` radical separation bound**:
if `S = ∑_{B : Fin r → Bool} c_B * ∏_{j : B j} √(g j)` is nonzero and all conjugates
`|S^(σ)| ≤ 2^K`, then `|S| ≥ 2^{-K * (2^r - 1)}`. -/
private lemma sqClass_radical_gap (r : ℕ) (g : Fin r → ℕ) (c : (Fin r → Bool) → ℤ) (K : ℕ)
    (hK : ∀ σ : Fin r → Bool,
      |∑ B : Fin r → Bool, (c B : ℝ) * ∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1| ≤
        (2 : ℝ) ^ K)
    (hne : (∑ B : Fin r → Bool, (c B : ℝ) * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1) ≠ 0) :
    ((2 : ℝ) ^ (K * (2 ^ r - 1)))⁻¹ ≤
      |∑ B : Fin r → Bool, (c B : ℝ) * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1| := by
  set ι := Int.castRingHom ℝ
  let val (σ : Fin r → Bool) : ℝ :=
    ∑ B : Fin r → Bool, (c B : ℝ) * ∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1
  have hval_true : val (fun _ => true) =
      ∑ B : Fin r → Bool, (c B : ℝ) * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1 := by
    dsimp only [val]; simp
  let F : (Fin r → Bool) → Polynomial ℤ := fun B =>
    if B = (fun _ => false) then Polynomial.X - Polynomial.C (c B) else Polynomial.C (-c B)
  have hevalF : ∀ σ : Fin r → Bool, evalRadPoly g σ F = Polynomial.X - Polynomial.C (val σ) := by
    intro σ
    unfold evalRadPoly
    have hsplit : (∑ B : Fin r → Bool, (F B).map ι *
        Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) =
      Polynomial.X + ∑ B : Fin r → Bool,
        Polynomial.C (-(c B : ℝ)) *
          Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) := by
      have h0 : (fun _ : Fin r => false) ∈ (Finset.univ : Finset (Fin r → Bool)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
      have hhead : (F (fun _ => false)).map ι *
          Polynomial.C (∏ j : Fin r, if false = true then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) =
          Polynomial.X + Polynomial.C (-(c (fun _ => false) : ℝ)) *
            Polynomial.C (∏ j : Fin r, if false = true then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1) := by
        simp [F, sub_eq_add_neg]
      rw [hhead, add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl (fun B hB => ?_)
      have hneB : B ≠ (fun _ => false) := (Finset.mem_erase.mp hB).1
      simp [F, hneB]
    rw [hsplit]
    have hsumC : (∑ B : Fin r → Bool, Polynomial.C (-(c B : ℝ)) *
        Polynomial.C (∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1)) =
        -Polynomial.C (val σ) := by
      dsimp only [val]
      rw [map_sum Polynomial.C, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [← Polynomial.C_mul, ← Polynomial.C_neg]; ring_nf
    rw [hsumC, sub_eq_add_neg]
  set Q := elimSqrt r g F
  have hQmap : Q.map ι = ∏ σ : Fin r → Bool, (Polynomial.X - Polynomial.C (val σ)) := by
    rw [elimSqrt_map]; exact Finset.prod_congr rfl (fun σ _ => hevalF σ)
  have hQne : Q ≠ 0 := by
    intro h0
    have hmap0 : Q.map ι = 0 := by simp [h0]
    rw [hQmap] at hmap0
    exact Finset.prod_ne_zero_iff.mpr (fun σ _ => Polynomial.X_sub_C_ne_zero (val σ)) hmap0
  rcases exists_X_pow_mul_nz' Q hQne with ⟨m, R, hQR, hR0⟩
  let Z : Finset (Fin r → Bool) := Finset.univ.filter (fun σ => val σ = 0)
  let NZ : Finset (Fin r → Bool) := Finset.univ.filter (fun σ => val σ ≠ 0)
  have hprod_split :
      (∏ σ : Fin r → Bool, (Polynomial.X - Polynomial.C (val σ))) =
      Polynomial.X ^ Z.card * ∏ σ ∈ NZ, (Polynomial.X - Polynomial.C (val σ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ => val σ = 0)]
    congr 1
    calc ∏ σ ∈ Z, (Polynomial.X - Polynomial.C (val σ))
        = ∏ _σ ∈ Z, Polynomial.X := Finset.prod_congr rfl (fun σ hσ => by simp [(Finset.mem_filter.mp hσ).2])
      _ = Polynomial.X ^ Z.card := by simp
  set Pnz : Polynomial ℝ := ∏ σ ∈ NZ, (Polynomial.X - Polynomial.C (val σ))
  have hRmap_eq : Polynomial.X ^ m * R.map ι = Polynomial.X ^ Z.card * Pnz := by
    have h1 : Q.map ι = Polynomial.X ^ m * R.map ι := by
      rw [hQR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [← h1, hQmap, hprod_split]
  have hRmap0 : (R.map ι).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hne0 : (R.coeff 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hR0
    simpa [ι] using hne0
  have hPnz0 : Pnz.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun σ hσ => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
      exact (Finset.mem_filter.mp hσ).2)
  have hm_eq : m = Z.card := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hpow : (Polynomial.X : Polynomial ℝ) ^ Z.card = Polynomial.X ^ m * Polynomial.X ^ (Z.card - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hpow, mul_assoc] at hRmap_eq
      have hcancel := mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) hRmap_eq
      have hev := congrArg (Polynomial.eval (0 : ℝ)) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.sub_pos_of_lt hlt).ne', zero_mul] at hev
      exact hRmap0 hev
    · have hpow : (Polynomial.X : Polynomial ℝ) ^ m = Polynomial.X ^ Z.card * Polynomial.X ^ (m - Z.card) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
      rw [hpow, mul_assoc] at hRmap_eq
      have hcancel := mul_left_cancel₀ (pow_ne_zero Z.card Polynomial.X_ne_zero) hRmap_eq
      have hev := congrArg (Polynomial.eval 0) hcancel
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.sub_pos_of_lt hgt).ne'] at hev
      exact hPnz0 hev.symm
  subst hm_eq
  have hRP : R.map ι = Pnz := mul_left_cancel₀ (pow_ne_zero Z.card Polynomial.X_ne_zero) hRmap_eq
  have h1_le : (1 : ℝ) ≤ |Pnz.eval 0| := by
    rw [← hRP, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have h1z : (1 : ℤ) ≤ |R.coeff 0| := Int.one_le_abs hR0
    have h1r : (1 : ℝ) ≤ |(R.coeff 0 : ℝ)| := by
      have h := (Int.cast_le (R := ℝ)).mpr h1z
      simpa using h
    simpa [ι] using h1r
  have hPnz_abs : |Pnz.eval 0| = ∏ σ ∈ NZ, |val σ| := by
    rw [Polynomial.eval_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl (fun σ _ => by simp)
  rw [hPnz_abs] at h1_le
  have hσ₀ : (fun _ : Fin r => true) ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval_true]; exact hne⟩
  rw [← Finset.mul_prod_erase _ _ hσ₀] at h1_le
  have hrest_le : (∏ σ ∈ NZ.erase (fun _ => true), |val σ|) ≤ (2 : ℝ) ^ (K * (2 ^ r - 1)) := by
    have hcard : (NZ.erase (fun _ => true)).card ≤ 2 ^ r - 1 := by
      rw [Finset.card_erase_of_mem hσ₀]
      have hle : NZ.card ≤ (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_le_univ NZ
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
      omega
    calc ∏ σ ∈ NZ.erase (fun _ => true), |val σ|
        ≤ ∏ _σ ∈ NZ.erase (fun _ => true), (2 : ℝ) ^ K :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun σ _ => hK σ)
      _ = ((2 : ℝ) ^ K) ^ (NZ.erase (fun _ => true)).card := by simp
      _ = (2 : ℝ) ^ (K * (NZ.erase (fun _ => true)).card) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (K * (2 ^ r - 1)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left K hcard)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (K * (2 ^ r - 1)) := by positivity
  rw [← hval_true, inv_le_iff_one_le_mul₀ hpos]
  calc (1 : ℝ) ≤ |val (fun _ => true)| * ∏ σ ∈ NZ.erase (fun _ => true), |val σ| := h1_le
    _ ≤ |val (fun _ => true)| * (2 : ℝ) ^ (K * (2 ^ r - 1)) :=
        mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)

/-! ### 3C. Exact Sign Decision for `LengthProductRowSystem` Rows via `Nat.sqrt` -/

private lemma natSqrt_four_pow_approx (D M : ℕ) :
    |((Nat.sqrt (D * 4 ^ M) : ℕ) : ℝ) - (2 : ℝ) ^ M * Real.sqrt (D : ℝ)| ≤ 1 := by
  set a := Nat.sqrt (D * 4 ^ M)
  have h4 : (4 : ℕ) ^ M = (2 ^ M) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ha1 : (a : ℝ) ^ 2 ≤ (D : ℝ) * ((2 : ℝ) ^ M) ^ 2 := by
    have h1 : a * a ≤ D * (2 ^ M) ^ 2 := by rw [← h4]; exact Nat.sqrt_le (D * 4 ^ M)
    have h1r : ((a : ℝ) * (a : ℝ)) ≤ (D : ℝ) * ((2 : ℝ) ^ M) ^ 2 := by exact_mod_cast h1
    linarith [sq (a : ℝ)]
  have ha2 : (D : ℝ) * ((2 : ℝ) ^ M) ^ 2 < ((a : ℝ) + 1) ^ 2 := by
    have h2 : D * (2 ^ M) ^ 2 < (a + 1) * (a + 1) := by rw [← h4]; exact Nat.lt_succ_sqrt (D * 4 ^ M)
    have h2r : (D : ℝ) * ((2 : ℝ) ^ M) ^ 2 < ((a : ℝ) + 1) * ((a : ℝ) + 1) := by exact_mod_cast h2
    linarith [sq ((a : ℝ) + 1)]
  have hsq : ((2 : ℝ) ^ M * Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) * ((2 : ℝ) ^ M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hnn_a : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hnn_r : (0 : ℝ) ≤ (2 : ℝ) ^ M * Real.sqrt (D : ℝ) := by positivity
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ M * Real.sqrt (D : ℝ) := by nlinarith only [ha1, hsq, hnn_a, hnn_r]
  have ha_lt : (2 : ℝ) ^ M * Real.sqrt (D : ℝ) < (a : ℝ) + 1 := by nlinarith only [ha2, hsq, hnn_a, hnn_r]
  rw [abs_le]; constructor <;> linarith

/-- Exact sign decision for a row `ts` of a `LengthProductRowSystem` when all edge squared lengths
are spanned by `r` generators `g j = (S.vecs (idxs j)).normSq`. -/
private lemma row_sign_decision_of_sqClass
    (S : LengthProductRowSystem) (r : ℕ)
    (idxs : Fin r → Fin S.m) (B : Fin S.m → Finset (Fin r))
    (hB : ∀ e : Fin S.m, ∃ s : ℕ, (S.vecs e).normSq * (∏ j ∈ B e, (S.vecs (idxs j)).normSq) = s ^ 2)
    (wf : Fin S.circuit.numInputs → Bool)
    (ts : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)) :
    let g : Fin r → ℕ := fun j => (S.vecs (idxs j)).normSq
    let G : ℕ := ∏ j : Fin r, g j
    let ev (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool := S.circuit.evalWire wf idx.1 idx.2
    let termH (t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) : ℤ :=
      twosComplement (fun b => ev (t.coeffWires b))
    let termD (t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) : ℕ :=
      ∏ e : Fin S.m, if ev (t.alphaWires e) then (S.vecs e).normSq else 1
    let K : ℕ := natBitLen (G * (ts.map fun t => (termH t).natAbs * termD t).sum + 1)
    let P : ℕ := K * 2 ^ r
    let H : ℕ := (ts.map fun t => (termH t).natAbs).sum + 1
    let M : ℕ := P + natBitLen G + natBitLen H + 4
    let A : ℤ := (ts.map fun t => termH t * (Nat.sqrt (termD t * 4 ^ M) : ℤ)).sum
    let T : ℤ := (2 : ℤ) ^ (M - P - 1)
    (0 ≤ S.evalTerms wf ts ↔ -T < (G : ℤ) * A) ∧
    (0 < S.evalTerms wf ts ↔ T < (G : ℤ) * A) := by
  intro g G ev termH termD K P H M A T
  have hg_pos : ∀ j : Fin r, 0 < g j := fun j => (S.vecs (idxs j)).normSq_pos
  have hG_pos : 0 < G := Finset.prod_pos (fun j _ => hg_pos j)
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  -- Express each `G * √(termD t)` as `(intCoeff t : ℝ) * ∏_{j : bt t j} √(g j)`
  have hterm_rep : ∀ t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth,
      ∃ (bt : Fin r → Bool) (ct : ℕ),
        (G : ℝ) * Real.sqrt (termD t : ℝ) =
        (ct : ℝ) * ∏ j : Fin r, if bt j then Real.sqrt (g j : ℝ) else 1 := by
    intro t
    choose se hse using hB
    let sel : Finset (Fin S.m) := Finset.univ.filter fun e => ev (t.alphaWires e) = true
    let mult (j : Fin r) : ℕ := (sel.filter fun e => j ∈ B e).card
    let bt (j : Fin r) : Bool := decide (mult j % 2 = 1)
    -- `termD t * ∏_{j : bt j} g j` is a perfect square in `ℕ`!
    have hD_eq : termD t = ∏ e ∈ sel, (S.vecs e).normSq := by
      dsimp only [termD, sel]; rw [Finset.prod_filter]
    have hprod_sq : termD t * (∏ j : Fin r, g j ^ mult j) = (∏ e ∈ sel, se e) ^ 2 := by
      have h1 : (∏ e ∈ sel, ((S.vecs e).normSq * ∏ j ∈ B e, g j)) = (∏ e ∈ sel, se e) ^ 2 := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl (fun e _ => hse e)
      rw [Finset.prod_mul_distrib, ← hD_eq] at h1
      have h2 : (∏ e ∈ sel, ∏ j ∈ B e, g j) = ∏ j : Fin r, g j ^ mult j := by
        have hstep : ∀ e ∈ sel, (∏ j ∈ B e, g j) = ∏ j : Fin r, if j ∈ B e then g j else 1 := fun e _ => by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
        rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [h2] at h1; exact h1
    have hD_bt_sq : ∃ St : ℕ, termD t * (∏ j : Fin r, if bt j then g j else 1) = St ^ 2 := by
      refine (rat_sq_of_nat _).mp ⟨((∏ e ∈ sel, se e : ℕ) : ℚ) / (∏ j : Fin r, (g j : ℚ) ^ (mult j / 2)), ?_⟩
      have hden_ne : (∏ j : Fin r, (g j : ℚ) ^ (mult j / 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hg_pos j))))
      rw [div_pow]
      have hmul : ((termD t * ∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℚ) *
          (∏ j : Fin r, (g j : ℚ) ^ (mult j / 2)) ^ 2 = ((∏ e ∈ sel, se e : ℕ) : ℚ) ^ 2 := by
        rw [← Finset.prod_pow]
        have hpow_eq : (∏ j : Fin r, (if bt j then g j else 1) * (g j ^ (mult j / 2)) ^ 2) =
            ∏ j : Fin r, g j ^ mult j := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [← pow_mul]
          dsimp only [bt]
          by_cases hpar : mult j % 2 = 1
          · simp only [hpar, decide_true, ↓reduceIte]
            have h1 : mult j = mult j / 2 * 2 + 1 := by omega
            conv_rhs => rw [h1, pow_succ]
            ring
          · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
            have : mult j / 2 * 2 = mult j := by omega
            rw [this]
        have hnat : (termD t * ∏ j : Fin r, if bt j then g j else 1) *
            (∏ j : Fin r, (g j ^ (mult j / 2)) ^ 2) = (∏ e ∈ sel, se e) ^ 2 := by
          rw [mul_assoc, ← Finset.prod_mul_distrib, hpow_eq]; exact hprod_sq
        exact_mod_cast hnat
      exact eq_div_of_mul_eq (pow_ne_zero 2 hden_ne) hmul
    rcases hD_bt_sq with ⟨St, hSt⟩
    refine ⟨bt, St * ∏ j : Fin r, if bt j then 1 else g j, ?_⟩
    have hlhs_nn : 0 ≤ (G : ℝ) * Real.sqrt (termD t : ℝ) := by positivity
    have hrhs_nn : 0 ≤ ((St * ∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ) *
        ∏ j : Fin r, if bt j then Real.sqrt (g j : ℝ) else 1 := by
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => ?_)
      cases bt j <;> positivity
    have hsq_eq : ((G : ℝ) * Real.sqrt (termD t : ℝ)) ^ 2 =
        (((St * ∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ) *
          ∏ j : Fin r, if bt j then Real.sqrt (g j : ℝ) else 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← Finset.prod_pow]
      have hprod_sqrt_sq : (∏ j : Fin r, (if bt j then Real.sqrt (g j : ℝ) else 1) ^ 2) =
          ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        cases bt j <;> simp [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hprod_sqrt_sq]
      have hG_split : G = (∏ j : Fin r, if bt j then g j else 1) * (∏ j : Fin r, if bt j then 1 else g j) := by
        dsimp only [G]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => by cases bt j <;> simp)
      have hSt_r : ((termD t : ℝ) * ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ)) = (St : ℝ) ^ 2 := by
        exact_mod_cast hSt
      have hG_r : (G : ℝ) = ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ) *
          ((∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ) := by exact_mod_cast hG_split
      rw [hG_r, Nat.cast_mul]
      calc ((((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ) *
              ((∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ)) ^ 2) * (termD t : ℝ)
          = ((termD t : ℝ) * ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ)) *
            ((∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ) ^ 2 *
            ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ) := by ring
        _ = (St : ℝ) ^ 2 * ((∏ j : Fin r, if bt j then 1 else g j : ℕ) : ℝ) ^ 2 *
            ((∏ j : Fin r, if bt j then g j else 1 : ℕ) : ℝ) := by rw [hSt_r]
        _ = _ := by ring
    nlinarith only [hsq_eq, hlhs_nn, hrhs_nn]
  -- Evaluate `S.evalTerms wf ts` in terms of `termH` and `√(termD)`
  have heval_eq : S.evalTerms wf ts = (ts.map fun t => (termH t : ℝ) * Real.sqrt (termD t : ℝ)).sum := by
    unfold LengthProductRowSystem.evalTerms
    dsimp only
    congr 1
    apply List.map_congr_left
    intro t _
    dsimp only [termH, termD, ev]
    congr 1
    rw [Nat.cast_prod, Real.sqrt_prod Finset.univ (fun e _ => Nat.cast_nonneg _)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    by_cases he : S.circuit.evalWire wf (t.alphaWires e).1 (t.alphaWires e).2 = true
    · simp only [he, ↓reduceIte, IntVec2.len, IntVec2.normSq]
      have h1r : (((S.vecs e).a.natAbs : ℝ) ^ 2) = ((S.vecs e).a : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
      have h2r : (((S.vecs e).b.natAbs : ℝ) ^ 2) = ((S.vecs e).b : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
      congr 1; push_cast; linarith
    · simp [he]
  have list_mul_sum : ∀ (a : ℝ) (l : List ℝ), a * l.sum = (l.map (a * ·)).sum := by
    intro a l; induction l with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  have list_sum_mul : ∀ (l : List ℝ) (a : ℝ), l.sum * a = (l.map (· * a)).sum := by
    intro l a; induction l with
    | nil => simp
    | cons x xs ih => simp [ih, add_mul]
  -- Gap bound: if `S.evalTerms wf ts ≠ 0`, then `2^{-P} ≤ |(G : ℝ) * S.evalTerms wf ts|`
  have hgap : S.evalTerms wf ts ≠ 0 → ((2 : ℝ) ^ P)⁻¹ ≤ |(G : ℝ) * S.evalTerms wf ts| := by
    intro hne
    choose bt ct hrep using hterm_rep
    let coeff (B : Fin r → Bool) : ℤ :=
      (ts.map fun t => if bt t = B then termH t * (ct t : ℤ) else 0).sum
    have hsum_rep : (G : ℝ) * S.evalTerms wf ts =
        ∑ B : Fin r → Bool, (coeff B : ℝ) * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1 := by
      rw [heval_eq, list_mul_sum]
      have h1 : (ts.map fun t => (G : ℝ) * ((termH t : ℝ) * Real.sqrt (termD t : ℝ))).sum =
          (ts.map fun t => ∑ B : Fin r → Bool,
            ((if bt t = B then termH t * (ct t : ℤ) else 0 : ℤ) : ℝ) *
              ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        rw [Finset.sum_eq_single (bt t)]
        · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
          calc (G : ℝ) * ((termH t : ℝ) * Real.sqrt (termD t : ℝ))
              = (termH t : ℝ) * ((G : ℝ) * Real.sqrt (termD t : ℝ)) := by ring
            _ = (termH t : ℝ) * ((ct t : ℝ) * ∏ j : Fin r, if bt t j then Real.sqrt (g j : ℝ) else 1) := by rw [hrep t]
            _ = _ := by ring
        · intro B _ hB; simp [hB.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hswap : ∀ (xs : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth))
          (f : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth → (Fin r → Bool) → ℝ),
          (xs.map fun t => ∑ B : Fin r → Bool, f t B).sum = ∑ B : Fin r → Bool, (xs.map fun t => f t B).sum := by
        intro xs f; induction xs with
        | nil => simp
        | cons x rest ih => simp [ih, Finset.sum_add_distrib]
      have hmapG : (List.map (fun x => (G : ℝ) * x) (ts.map fun t => (termH t : ℝ) * Real.sqrt (termD t : ℝ))).sum =
          (ts.map fun t => (G : ℝ) * ((termH t : ℝ) * Real.sqrt (termD t : ℝ))).sum := by
        rw [List.map_map]; rfl
      rw [hmapG, h1, hswap]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      dsimp only [coeff]
      rw [Int.cast_list_sum, list_sum_mul, List.map_map, List.map_map]
      congr 1
    have hK_bound : ∀ σ : Fin r → Bool,
        |∑ B : Fin r → Bool, (coeff B : ℝ) *
          ∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1| ≤ (2 : ℝ) ^ K := by
      intro σ
      have htri : |∑ B : Fin r → Bool, (coeff B : ℝ) *
          ∏ j : Fin r, if B j then (if σ j then (1 : ℝ) else -1) * Real.sqrt (g j : ℝ) else 1| ≤
          ∑ B : Fin r → Bool, |(coeff B : ℝ)| * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun B _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)) (abs_nonneg _)
        cases B j
        · simp
        · cases σ j <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcoeff_le : ∀ B : Fin r → Bool,
          |(coeff B : ℝ)| * (∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1) ≤
          (ts.map fun t => if bt t = B then |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ)) else 0).sum := by
        intro B
        have hprod_nn : 0 ≤ ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1 :=
          Finset.prod_nonneg (fun j _ => by cases B j <;> positivity)
        have h1 : |(coeff B : ℝ)| ≤
            (ts.map fun t => if bt t = B then |(termH t : ℝ)| * (ct t : ℝ) else 0).sum := by
          dsimp only [coeff]
          rw [Int.cast_list_sum]
          generalize ts = xs
          induction xs with
          | nil => simp
          | cons t rest ih =>
            simp only [List.map_cons, List.sum_cons]
            refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
            by_cases hbt : bt t = B
            · simp [hbt, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ct t))]
            · simp [hbt]
        calc |(coeff B : ℝ)| * (∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1)
            ≤ (ts.map fun t => if bt t = B then |(termH t : ℝ)| * (ct t : ℝ) else 0).sum *
              (∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1) :=
                mul_le_mul_of_nonneg_right h1 hprod_nn
          _ = (ts.map fun t => if bt t = B then |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ)) else 0).sum := by
              rw [list_sum_mul, List.map_map]
              congr 1; apply List.map_congr_left; intro t _
              dsimp only [Function.comp_apply]
              by_cases hbt : bt t = B
              · subst hbt; simp only [↓reduceIte]
                rw [hrep t]; ring
              · simp [hbt]
      have hswap2 : (∑ B : Fin r → Bool,
          (ts.map fun t => if bt t = B then |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ)) else 0).sum) =
          (ts.map fun t => |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ))).sum := by
        have hswap : ∀ (xs : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth))
            (f : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth → (Fin r → Bool) → ℝ),
            (∑ B : Fin r → Bool, (xs.map fun t => f t B).sum) = (xs.map fun t => ∑ B : Fin r → Bool, f t B).sum := by
          intro xs f; induction xs with
          | nil => simp
          | cons x rest ih => simp [ih, Finset.sum_add_distrib]
        rw [hswap]
        congr 1; apply List.map_congr_left; intro t _
        rw [Finset.sum_eq_single (bt t)]
        · simp
        · intro B _ hB; simp [hB.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsqrt_le : (ts.map fun t => |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ))).sum ≤
          ((G * (ts.map fun t => (termH t).natAbs * termD t).sum : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_list_sum, list_mul_sum, List.map_map, List.map_map]
        have hlist : ∀ (xs : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)),
            (xs.map fun t => |(termH t : ℝ)| * ((G : ℝ) * Real.sqrt (termD t : ℝ))).sum ≤
            (xs.map fun t => (G : ℝ) * (((termH t).natAbs * termD t : ℕ) : ℝ)).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons t rest ih =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ ih
            have hD_ge : 1 ≤ termD t := Nat.succ_le_of_lt (Finset.prod_pos fun e _ => by
              by_cases he : ev (t.alphaWires e) = true
              · simp [he, (S.vecs e).normSq_pos]
              · simp [he])
            have hsq : Real.sqrt (termD t : ℝ) ≤ (termD t : ℝ) := by
              have h1 : (1 : ℝ) ≤ (termD t : ℝ) := by exact_mod_cast hD_ge
              nlinarith [Real.sq_sqrt (Nat.cast_nonneg (termD t)), Real.sqrt_nonneg (termD t : ℝ)]
            have habs : |(termH t : ℝ)| = ((termH t).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [habs, Nat.cast_mul]
            calc ((termH t).natAbs : ℝ) * ((G : ℝ) * Real.sqrt (termD t : ℝ))
                = ((G : ℝ) * ((termH t).natAbs : ℝ)) * Real.sqrt (termD t : ℝ) := by ring
              _ ≤ ((G : ℝ) * ((termH t).natAbs : ℝ)) * (termD t : ℝ) :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = (G : ℝ) * (((termH t).natAbs : ℝ) * (termD t : ℝ)) := by ring
        exact hlist ts
      have hlt_pow : ((G * (ts.map fun t => (termH t).natAbs * termD t).sum : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
          (G * (ts.map fun t => (termH t).natAbs * termD t).sum + 1)
        have hle : G * (ts.map fun t => (termH t).natAbs * termD t).sum ≤ 2 ^ K := by
          unfold K natBitLen; omega
        exact_mod_cast hle
      exact le_trans htri (le_trans (Finset.sum_le_sum fun B _ => hcoeff_le B) (by rw [hswap2]; exact le_trans hsqrt_le hlt_pow))
    have hne_G : (∑ B : Fin r → Bool, (coeff B : ℝ) * ∏ j : Fin r, if B j then Real.sqrt (g j : ℝ) else 1) ≠ 0 := by
      rw [← hsum_rep]; exact mul_ne_zero (ne_of_gt hG_pos_r) hne
    have hgap0 := sqClass_radical_gap r g coeff K hK_bound hne_G
    rw [← hsum_rep] at hgap0
    have hP_ge : K * (2 ^ r - 1) ≤ P := Nat.mul_le_mul_left K (Nat.sub_le _ _)
    have hpow_le : ((2 : ℝ) ^ P)⁻¹ ≤ ((2 : ℝ) ^ (K * (2 ^ r - 1)))⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K * (2 ^ r - 1)))
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP_ge)
    exact le_trans hpow_le hgap0
  -- Approximation error bound: `|(G : ℝ) * (A : ℝ) / 2^M - (G : ℝ) * S.evalTerms wf ts| < 2^{-(P + 2)}`
  have happrox : |(G : ℝ) * (A : ℝ) - (2 : ℝ) ^ M * ((G : ℝ) * S.evalTerms wf ts)| < (2 : ℝ) ^ (M - P - 2) := by
    have hterm_err : ∀ t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth,
        |((termH t * (Nat.sqrt (termD t * 4 ^ M) : ℤ) : ℤ) : ℝ) -
          (2 : ℝ) ^ M * ((termH t : ℝ) * Real.sqrt (termD t : ℝ))| ≤ |(termH t : ℝ)| := by
      intro t
      set a := Nat.sqrt (termD t * 4 ^ M)
      have hdiff : |(a : ℝ) - (2 : ℝ) ^ M * Real.sqrt (termD t : ℝ)| ≤ 1 :=
        natSqrt_four_pow_approx (termD t) M
      have heq : ((termH t * (a : ℤ) : ℤ) : ℝ) - (2 : ℝ) ^ M * ((termH t : ℝ) * Real.sqrt (termD t : ℝ)) =
          (termH t : ℝ) * ((a : ℝ) - (2 : ℝ) ^ M * Real.sqrt (termD t : ℝ)) := by push_cast; ring
      rw [heq, abs_mul]
      calc |(termH t : ℝ)| * |(a : ℝ) - (2 : ℝ) ^ M * Real.sqrt (termD t : ℝ)|
          ≤ |(termH t : ℝ)| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = |(termH t : ℝ)| := mul_one _
    have hsum_err : |(A : ℝ) - (2 : ℝ) ^ M * S.evalTerms wf ts| ≤
        ((ts.map fun t => (termH t).natAbs).sum : ℝ) := by
      have hgen : ∀ {α : Type} (xs : List α) (f g : α → ℝ) (b : α → ℝ),
          (∀ x, |f x - g x| ≤ b x) →
          |(xs.map f).sum - (xs.map g).sum| ≤ (xs.map b).sum := by
        intro α xs f g b hfg
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsp : (f x + (rest.map f).sum) - (g x + (rest.map g).sum) =
              (f x - g x) + ((rest.map f).sum - (rest.map g).sum) := by ring
          rw [hsp]
          exact le_trans (abs_add_le _ _) (add_le_add (hfg x) ih)
      rw [heval_eq]
      dsimp only [A]
      rw [Int.cast_list_sum, list_mul_sum, List.map_map, List.map_map, Nat.cast_list_sum, List.map_map]
      exact hgen ts
        (fun t => ((termH t * (Nat.sqrt (termD t * 4 ^ M) : ℤ) : ℤ) : ℝ))
        (fun t => (2 : ℝ) ^ M * ((termH t : ℝ) * Real.sqrt (termD t : ℝ)))
        (fun t => ((termH t).natAbs : ℝ))
        (fun t => by
          have habs : |(termH t : ℝ)| = ((termH t).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
          rw [← habs]; exact hterm_err t)
    have hG_lt : (G : ℝ) < (2 : ℝ) ^ natBitLen G := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) G
    have hH_lt : ((ts.map fun t => (termH t).natAbs).sum : ℝ) < (2 : ℝ) ^ natBitLen H := by
      have h1 : (ts.map fun t => (termH t).natAbs).sum < H := by dsimp only [H]; omega
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H
      exact_mod_cast lt_trans h1 h2
    have hfact : (G : ℝ) * (A : ℝ) - (2 : ℝ) ^ M * ((G : ℝ) * S.evalTerms wf ts) =
        (G : ℝ) * ((A : ℝ) - (2 : ℝ) ^ M * S.evalTerms wf ts) := by ring
    rw [hfact, abs_mul, abs_of_pos hG_pos_r]
    have hM_sub : natBitLen G + natBitLen H ≤ M - P - 2 := by dsimp only [M]; omega
    calc (G : ℝ) * |(A : ℝ) - (2 : ℝ) ^ M * S.evalTerms wf ts|
        ≤ (G : ℝ) * ((ts.map fun t => (termH t).natAbs).sum : ℝ) := mul_le_mul_of_nonneg_left hsum_err (le_of_lt hG_pos_r)
      _ < (2 : ℝ) ^ natBitLen G * (2 : ℝ) ^ natBitLen H := by
          have hnn : (0 : ℝ) ≤ ((ts.map fun t => (termH t).natAbs).sum : ℝ) := Nat.cast_nonneg _
          have h1 : (G : ℝ) * ((ts.map fun t => (termH t).natAbs).sum : ℝ) < (G : ℝ) * (2 : ℝ) ^ natBitLen H :=
            mul_lt_mul_of_pos_left hH_lt hG_pos_r
          have h2 : (G : ℝ) * (2 : ℝ) ^ natBitLen H < (2 : ℝ) ^ natBitLen G * (2 : ℝ) ^ natBitLen H :=
            mul_lt_mul_of_pos_right hG_lt (by positivity)
          linarith
      _ = (2 : ℝ) ^ (natBitLen G + natBitLen H) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (M - P - 2) := pow_le_pow_right₀ (by norm_num) hM_sub
  -- Combine `hgap` and `happrox` to get both `↔` equivalences
  have hT_r : (T : ℝ) = (2 : ℝ) ^ (M - P - 1) := by dsimp only [T]; push_cast; rfl
  have h2pow : (2 : ℝ) ^ (M - P - 1) = 2 * (2 : ℝ) ^ (M - P - 2) := by
    have hsub : M - P - 1 = (M - P - 2) + 1 := by dsimp only [M]; omega
    rw [hsub, pow_succ]; ring
  have h2M : (2 : ℝ) ^ M * ((2 : ℝ) ^ P)⁻¹ = 2 * (2 : ℝ) ^ (M - P - 1) := by
    have hsub : M = (M - P - 1) + 1 + P := by dsimp only [M]; omega
    conv_lhs => rw [hsub, pow_add, pow_add]
    have hP_ne : (2 : ℝ) ^ P ≠ 0 := by positivity
    field_simp [hP_ne]
  have hpos_imp : 0 < S.evalTerms wf ts → T < (G : ℤ) * A := by
    intro hpos
    have hg := hgap (ne_of_gt hpos)
    rw [abs_of_pos (mul_pos hG_pos_r hpos)] at hg
    have h1 : (2 : ℝ) ^ M * ((2 : ℝ) ^ P)⁻¹ ≤ (2 : ℝ) ^ M * ((G : ℝ) * S.evalTerms wf ts) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    rw [h2M] at h1
    have h2 : (T : ℝ) < (G : ℝ) * (A : ℝ) := by
      rw [abs_lt] at happrox
      rw [hT_r]; linarith [happrox.1, h2pow, pow_pos (by norm_num : (0 : ℝ) < 2) (M - P - 2)]
    exact_mod_cast h2
  have hneg_imp : S.evalTerms wf ts < 0 → (G : ℤ) * A < -T := by
    intro hneg
    have hg := hgap (ne_of_lt hneg)
    rw [abs_of_neg (mul_neg_of_pos_of_neg hG_pos_r hneg)] at hg
    have h1 : (2 : ℝ) ^ M * ((2 : ℝ) ^ P)⁻¹ ≤ -((2 : ℝ) ^ M * ((G : ℝ) * S.evalTerms wf ts)) := by
      have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)
      linarith
    rw [h2M] at h1
    have h2 : (G : ℝ) * (A : ℝ) < -(T : ℝ) := by
      rw [abs_lt] at happrox
      rw [hT_r]; linarith [happrox.2, h2pow, pow_pos (by norm_num : (0 : ℝ) < 2) (M - P - 2)]
    exact_mod_cast h2
  have hzero_imp : S.evalTerms wf ts = 0 → -T < (G : ℤ) * A ∧ (G : ℤ) * A < T := by
    intro hz
    rw [hz, mul_zero, mul_zero, sub_zero, abs_lt] at happrox
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (M - P - 2) := by positivity
    have h1 : -(T : ℝ) < (G : ℝ) * (A : ℝ) := by rw [hT_r]; linarith [happrox.1, h2pow]
    have h2 : (G : ℝ) * (A : ℝ) < (T : ℝ) := by rw [hT_r]; linarith [happrox.2, h2pow]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  constructor
  · constructor
    · intro hge
      rcases eq_or_lt_of_le hge with hz | hpos
      · exact (hzero_imp hz.symm).1
      · have := hpos_imp hpos
        have hT_pos : (0 : ℤ) < T := by dsimp only [T]; positivity
        omega
    · intro hlt
      by_contra hnot
      push Not at hnot
      have := hneg_imp hnot
      omega
  · constructor
    · exact hpos_imp
    · intro hgt
      by_contra hnot
      push Not at hnot
      rcases eq_or_lt_of_le hnot with hz | hneg
      · have := (hzero_imp hz).2; omega
      · have := hneg_imp hneg
        have hT_pos : (0 : ℤ) < T := by dsimp only [T]; positivity
        omega

end FewSquareClassesMath

/-! ### 3D. `PolyTM` Verifier and Corollary 52 (`TM2ComputableInPolyTime`) -/

section FewSquareClassesTM

/-- `2 ^ f x` in `PolyTM` whenever `f x` is bounded by a polynomial `P` in `(ea x).length`. -/
private lemma natPow2_polyTM {α : Type} {ea : α → List Bool} {f : α → ℕ}
    (hf : PolyTM ea encNat f) (P : Polynomial ℕ) (hP : ∀ x, f x ≤ P.eval (ea x).length) :
    PolyTM ea encNat (fun x => 2 ^ f x) := by
  have hstep : PolyTM encNat encNat (fun n => n + n) :=
    PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.id encNat) PolyTM.natAdd
  have hiter_eq : ∀ (k : ℕ), (fun n : ℕ => n + n)^[k] 1 = 2 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  have hIter := PolyTM.iter (PolyTM.const ea encNat 1) hstep hf P
    (Polynomial.C 2 * P + Polynomial.C 10) hP (fun x j hj => by
      rw [hiter_eq j]
      have h1 := encNat_length_le (2 ^ j)
      have hbl : natBitLen (2 ^ j) = j + 1 := by
        unfold natBitLen; rw [Nat.log_pow (by norm_num : 1 < 2)]
      have hjP : j ≤ P.eval (ea x).length := le_trans hj (hP x)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega)
  exact PolyTM.of_eq (fun x => hiter_eq (f x)) hIter

/-- Fixed power `n ↦ n ^ c` in `PolyTM`. -/
private lemma natPowConst_polyTM (c : ℕ) : PolyTM encNat encNat (fun n => n ^ c) := by
  induction c with
  | zero => exact PolyTM.of_eq (fun _ => by simp) (PolyTM.const encNat encNat 1)
  | succ c ih =>
    exact PolyTM.of_eq (fun n => by simp [pow_succ]) (PolyTM.comp₂ ih (PolyTM.id encNat) PolyTM.natMul)

/-- Decode LSB-first bit list back to `ℕ` (inverse of `natBitsLSB`). -/
private def natOfBitsLSB (bits : List Bool) : ℕ :=
  bits.reverse.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + if b then 1 else 0) 0

private lemma natOfBitsLSB_foldl (xs : List Bool) (init : ℕ) :
    xs.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + if b then 1 else 0) init =
    init * 2 ^ xs.length + xs.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + if b then 1 else 0) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, mul_zero, zero_add]
    rw [ih (2 * init + if b then 1 else 0), ih (if b then 1 else 0), pow_succ]
    ring

private lemma natOfBitsLSB_natBitsLSB (n : ℕ) : natOfBitsLSB (natBitsLSB n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natOfBitsLSB, natBitsLSB]
    | succ m =>
      unfold natOfBitsLSB
      rw [natBitsLSB]
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hih := ih ((m + 1) / 2) hdiv
      unfold natOfBitsLSB at hih
      rw [hih]
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private lemma natOfBitsLSB_polyTM : PolyTM (encList encBool) encNat natOfBitsLSB := by
  let step : Unit × ℕ × Bool → ℕ := fun t => 2 * t.2.1 + if t.2.2 then 1 else 0
  have hStep : PolyTM (encProd encUnit (encProd encNat encBool)) encNat step := by
    let eT := encProd encUnit (encProd encNat encBool)
    have hacc : PolyTM eT encNat (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have hb : PolyTM eT encBool (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have h2acc := PolyTM.comp₂ hacc hacc PolyTM.natAdd
    have hbit := PolyTM.ite hb (PolyTM.const eT encNat 1) (PolyTM.const eT encNat 0)
    exact PolyTM.of_eq (fun t => by dsimp only [step]; omega) (PolyTM.comp₂ h2acc hbit PolyTM.natAdd)
  have hFold := PolyTM.listFoldl splitEncBool hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    (fun u s₀ l k _ => by
      cases u
      have hbound : ∀ (xs : List Bool) (acc : ℕ),
          xs.foldl (fun s b => step ((), s, b)) acc ≤ (acc + 1) * 2 ^ xs.length := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons b rest ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons]
          have h1 : step ((), acc, b) ≤ 2 * acc + 1 := by cases b <;> simp [step]
          calc rest.foldl (fun s b => step ((), s, b)) (step ((), acc, b))
              ≤ (step ((), acc, b) + 1) * 2 ^ rest.length := ih _
            _ ≤ (2 * acc + 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
            _ = (acc + 1) * 2 ^ (rest.length + 1) := by rw [pow_succ]; ring
      have hb := hbound (l.take k) s₀
      set N := (encProd encUnit (encProd encNat (encList encBool)) ((), s₀, l)).length
      have hs0_len : (encNat s₀).length ≤ N :=
        le_trans (left_le_encProd_length encNat (encList encBool) (s₀, l))
          (right_le_encProd_length encUnit (encProd encNat (encList encBool)) ((), s₀, l))
      have hl_len : l.length ≤ N := by
        have h1 := encList_length_ge encBool l
        have h2 := right_le_encProd_length encNat (encList encBool) (s₀, l)
        have h3 := right_le_encProd_length encUnit (encProd encNat (encList encBool)) ((), s₀, l)
        dsimp only at h2 h3; omega
      have hs0_bl : natBitLen s₀ ≤ N := le_trans (natBitLen_le_encNat_length s₀) hs0_len
      have hlt_pow : (s₀ + 1) * 2 ^ (l.take k).length < 2 ^ (2 * N + 2) := by
        have ha : s₀ < 2 ^ N := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀
          unfold natBitLen at hs0_bl
          exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have ha1 : s₀ + 1 ≤ 2 ^ (N + 1) := by
          have : 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
          have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
          omega
        have hk_le : (l.take k).length ≤ N := by simp; omega
        have hp : 2 ^ (l.take k).length ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hk_le
        calc (s₀ + 1) * 2 ^ (l.take k).length
            ≤ 2 ^ (N + 1) * 2 ^ N := Nat.mul_le_mul ha1 hp
          _ = 2 ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega
          _ < 2 ^ (2 * N + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hbl_res : natBitLen ((l.take k).foldl (fun s b => step ((), s, b)) s₀) ≤ 2 * N + 2 := by
        change Nat.log 2 _ + 1 ≤ 2 * N + 2
        by_cases h0 : (l.take k).foldl (fun s b => step ((), s, b)) s₀ = 0
        · rw [h0]; simp
        · have hlog := Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt hb hlt_pow); omega
      have he := encNat_length_le ((l.take k).foldl (fun s b => step ((), s, b)) s₀)
      change (encNat ((l.take k).foldl (fun s b => step ((), s, b)) s₀)).length ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hRev := PolyTM.listReverse splitEncBool
  have hPrep := PolyTM.pair (PolyTM.const (encList encBool) encUnit ())
    (PolyTM.pair (PolyTM.const (encList encBool) encNat 0) hRev)
  have h0 := PolyTM.comp hPrep hFold
  exact PolyTM.of_eq (fun _ => rfl) h0

/-- Product of `vals` selected by Boolean mask `sel`. -/
private def prodSelectedNat (vals : List ℕ) (sel : List Bool) : ℕ :=
  (vals.foldl (fun (st : List Bool × ℕ) (v : ℕ) =>
    (st.1.tail, if st.1.headD false then st.2 * v else st.2)) (sel, 1)).2

private lemma prodSelectedNat_ofFn {m : ℕ} (vals : Fin m → ℕ) (sel : Fin m → Bool) :
    prodSelectedNat (List.ofFn vals) (List.ofFn sel) =
    ∏ e : Fin m, if sel e then vals e else 1 := by
  have haux : ∀ (vs : List ℕ) (bs : List Bool) (acc : ℕ),
      (vs.foldl (fun (st : List Bool × ℕ) (v : ℕ) =>
        (st.1.tail, if st.1.headD false then st.2 * v else st.2)) (bs, acc)).2 =
      acc * (List.zipWith (fun v b => if b then v else 1) vs bs).prod := by
    intro vs; induction vs with
    | nil => intro bs acc; simp
    | cons v rest ih =>
      intro bs acc
      cases bs with
      | nil =>
        simp only [List.foldl_cons, List.tail_nil, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
          List.zipWith_nil_right, List.prod_nil, mul_one]
        simpa using ih [] acc
      | cons b brest =>
        simp only [List.foldl_cons, List.tail_cons, List.headD_cons, List.zipWith_cons_cons, List.prod_cons]
        rw [ih]
        cases b <;> simp [mul_assoc]
  unfold prodSelectedNat
  rw [haux, one_mul]
  have hzip : List.zipWith (fun v b => if b then v else 1) (List.ofFn vals) (List.ofFn sel) =
      List.ofFn (fun e : Fin m => if sel e then vals e else 1) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [hzip, List.prod_ofFn]

private lemma prodSelectedNat_polyTM :
    PolyTM (encProd (encList encNat) (encList encBool)) encNat
      (fun p => prodSelectedNat p.1 p.2) := by
  let eSt := encProd (encList encBool) encNat
  let step : Unit × (List Bool × ℕ) × ℕ → List Bool × ℕ :=
    fun t => (t.2.1.1.tail, if t.2.1.1.headD false then t.2.1.2 * t.2.2 else t.2.1.2)
  have hStep : PolyTM (encProd encUnit (encProd eSt encNat)) eSt step := by
    let eT := encProd encUnit (encProd eSt encNat)
    have hrem : PolyTM eT (encList encBool) (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM eT encNat (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hv : PolyTM eT encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have htail := PolyTM.comp' hrem (PolyTM.listTail splitEncBool)
    have hhead := PolyTM.comp' hrem (PolyTM.listHeadD splitEncBool false)
    have hmul := PolyTM.comp₂ hacc hv PolyTM.natMul
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair htail (PolyTM.ite hhead hmul hacc))
  have hFold := PolyTM.listFoldl splitEncNat hStep (Polynomial.C 10 * Polynomial.X + Polynomial.C 30)
    (fun u s₀ l k _ => by
      cases u
      have hlen_rem : ∀ (vs : List ℕ) (st : List Bool × ℕ),
          (vs.foldl (fun s v => step ((), s, v)) st).1.length ≤ st.1.length := by
        intro vs; induction vs with
        | nil => intro st; exact le_rfl
        | cons v rest ih => intro st; simp only [List.foldl_cons]; exact le_trans (ih _) (by simp [step])
      have hval_le : ∀ (vs : List ℕ) (st : List Bool × ℕ),
          (vs.foldl (fun s v => step ((), s, v)) st).2 ≤ st.2 * (vs.map (max 1)).prod := by
        intro vs; induction vs with
        | nil => intro st; simp
        | cons v rest ih =>
          intro st; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          have h1 : (step ((), st, v)).2 ≤ st.2 * max 1 v := by
            dsimp only [step]
            cases st.1.headD false
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_mul_of_pos_right _ (by omega)
            · simp only [↓reduceIte]; exact Nat.mul_le_mul_left _ (le_max_right 1 v)
          calc (rest.foldl (fun s v => step ((), s, v)) (step ((), st, v))).2
              ≤ (step ((), st, v)).2 * (rest.map (max 1)).prod := ih _
            _ ≤ (st.2 * max 1 v) * (rest.map (max 1)).prod := Nat.mul_le_mul_right _ h1
            _ = st.2 * (max 1 v * (rest.map (max 1)).prod) := by ring
      have hprod_bl : ∀ (vs : List ℕ),
          natBitLen (vs.map (max 1)).prod ≤ (encList encNat vs).length + 1 := by
        intro vs; induction vs with
        | nil => simp [natBitLen, encList]
        | cons v rest ih =>
          simp only [List.map_cons, List.prod_cons, encList, List.length_cons, List.length_append]
          have hv : natBitLen (max 1 v) ≤ (encNat v).length := by
            by_cases h0 : v = 0
            · subst h0; simp [natBitLen, encNat]
            · rw [Nat.max_eq_right (Nat.pos_of_ne_zero h0)]; exact natBitLen_le_encNat_length v
          have hmul := natBitLen_mul_le (max 1 v) (rest.map (max 1)).prod
          omega
      have htake_prod : ((l.take k).map (max 1)).prod ≤ (l.map (max 1)).prod := by
        have hpos : ∀ xs : List ℕ, 1 ≤ (xs.map (max 1)).prod := by
          intro xs; induction xs with
          | nil => simp
          | cons v _ ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (by omega) ih
        conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.prod_append]
        exact Nat.le_mul_of_pos_right _ (hpos (l.drop k))
      set N := (encProd encUnit (encProd eSt (encList encNat)) ((), s₀, l)).length
      have hs0_len : (eSt s₀).length ≤ N :=
        le_trans (left_le_encProd_length eSt (encList encNat) (s₀, l))
          (right_le_encProd_length encUnit (encProd eSt (encList encNat)) ((), s₀, l))
      have hl_len : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length eSt (encList encNat) (s₀, l))
          (right_le_encProd_length encUnit (encProd eSt (encList encNat)) ((), s₀, l))
      have hs0_bl : natBitLen s₀.2 ≤ N :=
        le_trans (natBitLen_le_encNat_length s₀.2)
          (le_trans (right_le_encProd_length (encList encBool) encNat s₀) hs0_len)
      set r := (l.take k).foldl (fun s v => step ((), s, v)) s₀
      have hr_bl : natBitLen r.2 ≤ 2 * N + 2 := by
        have h1 := le_trans (hval_le (l.take k) s₀) (Nat.mul_le_mul_left _ htake_prod)
        have h2 : natBitLen r.2 ≤ natBitLen (s₀.2 * (l.map (max 1)).prod) :=
          Nat.add_le_add_right (Nat.log_mono_right h1) 1
        have h3 := natBitLen_mul_le s₀.2 (l.map (max 1)).prod
        have h4 := hprod_bl l
        omega
      have hlen_enc : ∀ bs : List Bool, (encList encBool bs).length = 2 * bs.length + 1 := by
        intro bs; induction bs with
        | nil => simp [encList]
        | cons _ _ ih => simp [encList, encBool, ih]; omega
      have hr_rem : (encList encBool r.1).length ≤ N := by
        have h1 : r.1.length ≤ s₀.1.length := hlen_rem (l.take k) s₀
        have h2 := left_le_encProd_length (encList encBool) encNat s₀
        dsimp only [eSt] at hs0_len
        rw [hlen_enc] at h2 ⊢; omega
      have hre := encNat_length_le r.2
      change (eSt r).length ≤ _
      dsimp only [eSt]
      rw [encProd_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  let eIn := encProd (encList encNat) (encList encBool)
  have hPrep : PolyTM eIn (encProd encUnit (encProd eSt (encList encNat)))
      (fun p => ((), ((p.2, 1), p.1))) :=
    PolyTM.pair (PolyTM.const eIn encUnit ())
      (PolyTM.pair (PolyTM.pair PolyTM.snd (PolyTM.const eIn encNat 1)) PolyTM.fst)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of (PolyTM.comp' hPrep hFold))

/-- Product of a `List ℕ` in `PolyTM`. -/
private lemma listProdNat_polyTM : PolyTM (encList encNat) encNat List.prod := by
  have h1 : PolyTM (encList encNat) (encList encBool) (fun l => l.map (fun _ => true)) := by
    have hm := PolyTM.listMap (ea := encUnit) (f := fun (_ : Unit) (_ : ℕ) => true)
      splitEncNat (PolyTM.const (encProd encUnit encNat) encBool true)
    have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const (encList encNat) encUnit ()) (PolyTM.id (encList encNat))) hm
    exact PolyTM.of_eq (fun _ => rfl) h0
  have h2 := PolyTM.comp (PolyTM.pair (PolyTM.id (encList encNat)) h1) prodSelectedNat_polyTM
  refine PolyTM.of_eq (fun l => ?_) h2
  have haux : ∀ (vs : List ℕ) (acc : ℕ),
      (vs.foldl (fun (st : List Bool × ℕ) (v : ℕ) =>
        (st.1.tail, if st.1.headD false then st.2 * v else st.2)) (vs.map (fun _ => true), acc)).2 =
      acc * vs.prod := by
    intro vs; induction vs with
    | nil => intro acc; simp
    | cons v rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.tail_cons, List.headD_cons, ↓reduceIte,
        List.prod_cons, ih, mul_assoc]
  simpa [prodSelectedNat] using haux l 1

/-- Sum of a `List ℕ` in `PolyTM`. -/
private lemma listSumNat_polyTM : PolyTM (encList encNat) encNat List.sum := by
  let step : Unit × ℕ × ℕ → ℕ := fun t => t.2.1 + t.2.2
  have hStep : PolyTM (encProd encUnit (encProd encNat encNat)) encNat step :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd
  have hFold := PolyTM.listFoldl splitEncNat hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    (fun u s₀ l k _ => by
      cases u
      have hfold_eq : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (fun s b => step ((), s, b)) acc = acc + xs.sum := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons x rest ih => intro acc; simp [step, ih]; omega
      have hsum_le : ∀ (xs : List ℕ), xs.sum < 2 ^ (encList encNat xs).length := by
        intro xs; induction xs with
        | nil => simp [encList]
        | cons x rest ih =>
          simp only [List.sum_cons, encList, List.length_cons, List.length_append]
          have hx_bl := natBitLen_le_encNat_length x
          have hx_lt : x < 2 ^ (encNat x).length := by
            have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
            unfold natBitLen at hx_bl
            exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : 2 ^ (encNat x).length ≤ 2 ^ ((encNat x).length + (encList encNat rest).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (encList encNat rest).length ≤ 2 ^ ((encNat x).length + (encList encNat rest).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ]; omega
      have htake : (l.take k).sum ≤ l.sum := by
        conv_rhs => rw [← List.take_append_drop k l, List.sum_append]
        omega
      set N := (encProd encUnit (encProd encNat (encList encNat)) ((), s₀, l)).length
      have hs0_len : (encNat s₀).length ≤ N :=
        le_trans (left_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length encUnit (encProd encNat (encList encNat)) ((), s₀, l))
      have hl_len : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length encUnit (encProd encNat (encList encNat)) ((), s₀, l))
      have hs0_lt : s₀ < 2 ^ N := by
        have hbl := le_trans (natBitLen_le_encNat_length s₀) hs0_len
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀
        unfold natBitLen at hbl
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hl_lt : l.sum < 2 ^ N := lt_of_lt_of_le (hsum_le l) (Nat.pow_le_pow_right (by norm_num) hl_len)
      have hres_lt : s₀ + (l.take k).sum < 2 ^ (N + 1) := by rw [pow_succ]; omega
      have hbl_res : natBitLen (s₀ + (l.take k).sum) ≤ N + 1 := by
        change Nat.log 2 _ + 1 ≤ N + 1
        by_cases h0 : s₀ + (l.take k).sum = 0
        · rw [h0]; simp
        · have hlog := Nat.log_lt_of_lt_pow h0 hres_lt; omega
      have he := encNat_length_le (s₀ + (l.take k).sum)
      change (encNat ((l.take k).foldl (fun s b => step ((), s, b)) s₀)).length ≤ _
      rw [hfold_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hPrep := PolyTM.pair (PolyTM.const (encList encNat) encUnit ())
    (PolyTM.pair (PolyTM.const (encList encNat) encNat 0) (PolyTM.id (encList encNat)))
  refine PolyTM.of_eq (fun l => ?_) (PolyTM.comp' hPrep hFold)
  have hfold_eq : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (fun s b => step ((), s, b)) acc = acc + xs.sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x rest ih => intro acc; simp [step, ih]; omega
  simpa using hfold_eq l 0

/-- Sum of a `List ℤ` in `PolyTM`. -/
private lemma listSumInt_polyTM : PolyTM (encList encInt) encInt List.sum := by
  let step : Unit × ℤ × ℤ → ℤ := fun t => t.2.1 + t.2.2
  have hStep : PolyTM (encProd encUnit (encProd encInt encInt)) encInt step :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of PolyTM.snd) PolyTM.intAdd
  have hFold := PolyTM.listFoldl splitEncInt hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 20)
    (fun u s₀ l k _ => by
      cases u
      have hfold_eq : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl (fun s b => step ((), s, b)) acc = acc + xs.sum := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons x rest ih => intro acc; simp [step, ih]; ring
      have habs_le : ∀ (xs : List ℤ), xs.sum.natAbs < 2 ^ (encList encInt xs).length := by
        intro xs; induction xs with
        | nil => simp [encList]
        | cons x rest ih =>
          simp only [List.sum_cons, encList, List.length_cons, List.length_append]
          have hx_bl : natBitLen x.natAbs ≤ (encInt x).length := by
            have := natBitLen_le_encNat_length x.natAbs
            unfold encInt; simp only [List.length_cons]; omega
          have hx_lt : x.natAbs < 2 ^ (encInt x).length := by
            have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.natAbs
            unfold natBitLen at hx_bl
            exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
          have htri : (x + rest.sum).natAbs ≤ x.natAbs + rest.sum.natAbs := Int.natAbs_add_le x rest.sum
          have h1 : 2 ^ (encInt x).length ≤ 2 ^ ((encInt x).length + (encList encInt rest).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (encList encInt rest).length ≤ 2 ^ ((encInt x).length + (encList encInt rest).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ]; omega
      set N := (encProd encUnit (encProd encInt (encList encInt)) ((), s₀, l)).length
      have hs0_len : (encInt s₀).length ≤ N :=
        le_trans (left_le_encProd_length encInt (encList encInt) (s₀, l))
          (right_le_encProd_length encUnit (encProd encInt (encList encInt)) ((), s₀, l))
      have hl_len : (encList encInt l).length ≤ N :=
        le_trans (right_le_encProd_length encInt (encList encInt) (s₀, l))
          (right_le_encProd_length encUnit (encProd encInt (encList encInt)) ((), s₀, l))
      have htake_len : (encList encInt (l.take k)).length ≤ (encList encInt l).length := by
        conv_rhs => rw [← List.take_append_drop k l]
        have hlen_app : ∀ (a b : List ℤ), (encList encInt (a ++ b)).length = (encList encInt a).length + (encList encInt b).length - 1 := by
          intro a; induction a with
          | nil => intro b; simp [encList]
          | cons x xs ih =>
            intro b
            have h1 : 1 ≤ (encList encInt xs).length := by cases xs <;> simp [encList]
            have h2 : 1 ≤ (encList encInt b).length := by cases b <;> simp [encList]
            simp [encList, ih]; omega
        rw [hlen_app]
        have hpos : 1 ≤ (encList encInt (l.drop k)).length := by cases l.drop k <;> simp [encList]
        omega
      have hs0_lt : s₀.natAbs < 2 ^ N := by
        have hbl : natBitLen s₀.natAbs ≤ N := by
          have := natBitLen_le_encNat_length s₀.natAbs
          unfold encInt at hs0_len; simp only [List.length_cons] at hs0_len; omega
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s₀.natAbs
        unfold natBitLen at hbl
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have htk_lt : (l.take k).sum.natAbs < 2 ^ N :=
        lt_of_lt_of_le (habs_le (l.take k)) (Nat.pow_le_pow_right (by norm_num) (le_trans htake_len hl_len))
      have hres_lt : (s₀ + (l.take k).sum).natAbs < 2 ^ (N + 1) := by
        have htri := Int.natAbs_add_le s₀ (l.take k).sum
        rw [pow_succ]; omega
      have hbl_res : natBitLen (s₀ + (l.take k).sum).natAbs ≤ N + 1 := by
        change Nat.log 2 _ + 1 ≤ N + 1
        by_cases h0 : (s₀ + (l.take k).sum).natAbs = 0
        · rw [h0]; simp
        · have hlog := Nat.log_lt_of_lt_pow h0 hres_lt; omega
      have he := encNat_length_le (s₀ + (l.take k).sum).natAbs
      change (encInt ((l.take k).foldl (fun s b => step ((), s, b)) s₀)).length ≤ _
      rw [hfold_eq]
      unfold encInt; simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hPrep := PolyTM.pair (PolyTM.const (encList encInt) encUnit ())
    (PolyTM.pair (PolyTM.const (encList encInt) encInt 0) (PolyTM.id (encList encInt)))
  refine PolyTM.of_eq (fun l => ?_) (PolyTM.comp' hPrep hFold)
  have hfold_eq : ∀ (xs : List ℤ) (acc : ℤ), xs.foldl (fun s b => step ((), s, b)) acc = acc + xs.sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x rest ih => intro acc; simp [step, ih]; ring
  simpa using hfold_eq l 0

/-- Conjunction of a `List Bool` in `PolyTM`. -/
private lemma listAnd_polyTM : PolyTM (encList encBool) encBool (fun bs => bs.all _root_.id) := by
  let step : Unit × Bool × Bool → Bool := fun t => t.2.1 && t.2.2
  have hStep : PolyTM (encProd encUnit (encProd encBool encBool)) encBool step :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of PolyTM.snd) PolyTM.band
  have hFold := PolyTM.listFoldl splitEncBool hStep (Polynomial.C 5) (fun _ _ _ _ _ => by simp [encBool])
  have hPrep := PolyTM.pair (PolyTM.const (encList encBool) encUnit ())
    (PolyTM.pair (PolyTM.const (encList encBool) encBool true) (PolyTM.id (encList encBool)))
  refine PolyTM.of_eq (fun bs => ?_) (PolyTM.comp' hPrep hFold)
  have haux : ∀ (xs : List Bool) (acc : Bool), xs.foldl (fun s b => step ((), s, b)) acc = (acc && xs.all _root_.id) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons b rest ih => intro acc; simp [step, ih, Bool.and_assoc]
  simpa using haux bs true

/-- Untyped view of `LengthProductRowSystem` matching `encodeLengthProductRowSystem` bit-for-bit. -/
private abbrev ULPRS :=
  ℕ × (List IntVec2 × (ℕ × (ℕ × (List RawGate × (ℕ × (ℕ × (ℕ × (List (List WRowTerm) × Option (List WRowTerm)))))))))

private def encULPRS : ULPRS → List Bool :=
  encCat encNat
    (encCat (encList encIntVec2)
      (encCat encNat
        (encCat encNat
          (encCat (encList encRawGate)
            (encCat encNat
              (encCat encNat
                (encCat encNat
                  (encCat (encList (encList encWRowTerm)) (encOption (encList encWRowTerm))))))))))

private def uLPRSOf (S : LengthProductRowSystem) : ULPRS :=
  (S.m, (List.ofFn S.vecs, (S.circuit.numInputs, (S.circuit.numGates,
    ((List.finRange S.circuit.numGates).map (fun k => wrsGateToRaw (S.circuit.gates k)),
      (S.accWire.1, (S.coeffWidth, (S.k,
        (List.ofFn (fun j => (S.rowTerms j).map wRowTermOf),
          S.strictRow.map (List.map wRowTermOf))))))))))

private lemma encodeLengthProductRowSystem_eq_encULPRS (S : LengthProductRowSystem) :
    encodeLengthProductRowSystem S = encULPRS (uLPRSOf S) := by
  unfold encodeLengthProductRowSystem encULPRS uLPRSOf encCat encBoolCircuit encFinFun
  rw [encList_encGate_eq]
  have hrows : encList (encList encRowTermSpec) (List.ofFn S.rowTerms) =
      encList (encList encWRowTerm) (List.ofFn fun j => (S.rowTerms j).map wRowTermOf) := by
    have hmap : List.ofFn (fun j => (S.rowTerms j).map wRowTermOf) =
        (List.ofFn S.rowTerms).map (List.map wRowTermOf) := by rw [List.map_ofFn]; rfl
    rw [hmap]
    generalize List.ofFn S.rowTerms = rs
    induction rs with
    | nil => rfl
    | cons r rest ih => simp [encList, encList_encRowTermSpec_eq, ih]
  have hstrict : encOption (encList encRowTermSpec) S.strictRow =
      encOption (encList encWRowTerm) (S.strictRow.map (List.map wRowTermOf)) := by
    cases S.strictRow with
    | none => rfl
    | some ts => simp [encOption, encList_encRowTermSpec_eq]
  rw [hrows, hstrict]
  simp only [List.append_assoc]

/-- Deterministic list of all wire indices referenced anywhere in `S : LengthProductRowSystem`. -/
private def lprsUsedWires (S : LengthProductRowSystem) : List ℕ :=
  S.accWire.1 ::
    ((List.finRange S.circuit.numGates).map (fun k => wrsGateToRaw (S.circuit.gates k))).flatMap rawGateInputs ++
    (List.ofFn (fun j => (S.rowTerms j).map wRowTermOf)).flatMap (fun row => row.flatMap (fun t => t.1 ++ t.2)) ++
    (match S.strictRow with
      | none => []
      | some ts => (ts.map wRowTermOf).flatMap (fun t => t.1 ++ t.2))

private lemma encList_length_ge_sum {α : Type*} (e : α → List Bool) (f : α → ℕ)
    (hf : ∀ x, f x ≤ (e x).length) (l : List α) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have := hf a
    omega

private lemma lprsUsedWires_length_le (S : LengthProductRowSystem) :
    (lprsUsedWires S).length ≤ (encodeLengthProductRowSystem S).length := by
  rw [encodeLengthProductRowSystem_eq_encULPRS]
  unfold lprsUsedWires encULPRS uLPRSOf encCat
  simp only [List.length_append, List.length_cons]
  have h1 : (((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k)).flatMap rawGateInputs).length ≤
      (encList encRawGate ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).length := by
    rw [List.length_flatMap]
    exact encList_length_ge_sum encRawGate (fun g => (rawGateInputs g).length) rawGateInputs_len_le _
  have hrow_le : ∀ row : List WRowTerm, (row.flatMap fun t => t.1 ++ t.2).length ≤ (encList encWRowTerm row).length := fun row => by
    rw [List.length_flatMap]
    refine encList_length_ge_sum encWRowTerm (fun t => (t.1 ++ t.2).length) (fun t => ?_) row
    unfold encWRowTerm encCat
    rw [List.length_append, List.length_append]
    have ha := encList_length_ge encNat t.1
    have hb := encList_length_ge encNat t.2
    omega
  have h2 : ((List.ofFn fun j => (S.rowTerms j).map wRowTermOf).flatMap
        (fun row => row.flatMap fun t => t.1 ++ t.2)).length ≤
      (encList (encList encWRowTerm) (List.ofFn fun j => (S.rowTerms j).map wRowTermOf)).length := by
    rw [List.length_flatMap]
    exact encList_length_ge_sum (encList encWRowTerm) (fun row => (row.flatMap fun t => t.1 ++ t.2).length) hrow_le _
  have h3 : (match S.strictRow with | none => [] | some ts => (ts.map wRowTermOf).flatMap (fun (t : WRowTerm) => t.1 ++ t.2)).length ≤
      (encOption (encList encWRowTerm) (S.strictRow.map (List.map wRowTermOf))).length := by
    cases S.strictRow with
    | none => simp [encOption]
    | some ts =>
      simp only [Option.map_some, encOption, List.length_cons]
      have := hrow_le (ts.map wRowTermOf); omega
  have hacc : 1 ≤ (encNat S.accWire.1).length := by unfold encNat; simp
  omega

private lemma lprs_evalWire_agree_of_used (S : LengthProductRowSystem)
    (wf₁ wf₂ : Fin S.circuit.numInputs → Bool)
    (hagree : ∀ (i : Fin S.circuit.numInputs), i.1 ∈ lprsUsedWires S → wf₁ i = wf₂ i)
    (idx : ℕ) (h : idx < S.circuit.numInputs + S.circuit.numGates)
    (hmem : idx < S.circuit.numInputs → idx ∈ lprsUsedWires S) :
    S.circuit.evalWire wf₁ idx h = S.circuit.evalWire wf₂ idx h := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    rw [BoolCircuit.evalWire, BoolCircuit.evalWire]
    by_cases hlt : idx < S.circuit.numInputs
    · simp only [hlt, ↓reduceDIte]
      exact hagree ⟨idx, hlt⟩ (hmem hlt)
    · simp only [hlt, ↓reduceDIte]
      set k : Fin S.circuit.numGates := ⟨idx - S.circuit.numInputs, by omega⟩
      have hk_val : k.1 = idx - S.circuit.numInputs := rfl
      have hgk_mem : wrsGateToRaw (S.circuit.gates k) ∈
          (List.finRange S.circuit.numGates).map (fun j => wrsGateToRaw (S.circuit.gates j)) :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      cases hg : S.circuit.gates k with
      | const b => rfl
      | not s =>
        dsimp only; congr 1
        refine ih s.1 (by have := s.2; omega) (by have := s.2; omega) (fun _ => ?_)
        unfold lprsUsedWires
        simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
        left; left; right
        refine ⟨wrsGateToRaw (S.circuit.gates k), hgk_mem, ?_⟩
        simp [hg, wrsGateToRaw, rawGateInputs]
      | and s₁ s₂ =>
        dsimp only; congr 1
        · refine ih s₁.1 (by have := s₁.2; omega) (by have := s₁.2; omega) (fun _ => ?_)
          unfold lprsUsedWires
          simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
          left; left; right
          refine ⟨wrsGateToRaw (S.circuit.gates k), hgk_mem, ?_⟩
          simp [hg, wrsGateToRaw, rawGateInputs]
        · refine ih s₂.1 (by have := s₂.2; omega) (by have := s₂.2; omega) (fun _ => ?_)
          unfold lprsUsedWires
          simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
          left; left; right
          refine ⟨wrsGateToRaw (S.circuit.gates k), hgk_mem, ?_⟩
          simp [hg, wrsGateToRaw, rawGateInputs]

set_option maxHeartbeats 800000 in
/-- **Appendix E Corollary 52 (`cor:few-square-classes`, `TM2ComputableInPolyTime`)**:
for every fixed `c : ℕ`, `CONN` restricted to instances whose squared boundary-edge lengths
generate a subgroup of `ℚˣ / (ℚˣ)²` of size `2^r ≤ N^c` (where `N = (encodeConn inst).length`)
belongs to `NP` (`InNP_TM`). -/
theorem corollary_52_few_square_classes_in_np_tm (c : ℕ) :
    InNP_TM encodeConn (fun inst => HasFewSquareClasses c inst ∧ CONN.Accepted inst) := by
  have hRedS : PolyTM encodeConn encodeLengthProductRowSystem (fun inst => connToRowSystemPoly (normalizeConn inst)) :=
    normalizeConn_polyTM.comp connToRowSystemPoly_polyTM
  obtain ⟨Q_S, hQ_S⟩ := PolyTM.output_poly hRedS
  obtain ⟨C_S, d_S, hC_S⟩ := poly_eval_le_C_mul_pow Q_S
  -- Upper bound on `M` (for `Nat.sqrt` precision) when `checkBasisFn = true`:
  -- `M = P + natBitLen G + natBitLen H + 4 ≤ (N^c + 2) * ((2 * c * (N + 1) + 4) * Q_S(N) + 10) + 10`.
  let Poly_M : Polynomial ℕ :=
    (Polynomial.X ^ c + Polynomial.C 2) *
      ((Polynomial.C (2 * c) * (Polynomial.X + Polynomial.C 1) + Polynomial.C 4) * Q_S + Polynomial.C 10) +
      Polynomial.C 10
  obtain ⟨C_M, d_M, hC_M⟩ := poly_eval_le_C_mul_pow Poly_M
  let boundM (N : ℕ) : ℕ := C_M * (N + 1) ^ d_M
  -- Check one row `(termsHD, strict)` using clamped precision `M' = min M (boundM N)`
  let checkRowFn (N : ℕ) (pow2r G : ℕ) (strict : Bool) (termsHD : List (ℤ × ℕ)) : Bool :=
    let K := natBitLen (G * (termsHD.map fun p => p.1.natAbs * p.2).sum + 1)
    let P := K * pow2r
    let H := (termsHD.map fun p => p.1.natAbs).sum + 1
    let M := min (P + natBitLen G + natBitLen H + 4) (boundM N)
    let pow4M := 2 ^ (2 * M)
    let T : ℤ := (2 ^ (M - P - 1) : ℕ)
    let A : ℤ := (termsHD.map fun p => p.1 * (Nat.sqrt (p.2 * pow4M) : ℤ)).sum
    if strict then decide (T < (G : ℤ) * A) else decide (-T < (G : ℤ) * A)
  -- Check basis certificate `(idxs, B_es)` against `(N, normSqs)`
  let checkBasisFn (N : ℕ) (normSqs : List ℕ) (idxs : List ℕ) (B_es : List (List Bool)) : Bool :=
    let r := idxs.length
    let rOk := decide (r ≤ c * natBitLen N)
    let rClamp := min r (c * N)
    let pow2r := 2 ^ rClamp
    let powOk := decide (pow2r ≤ N ^ c)
    let idxsOk := idxs.all (fun idx => decide (idx < normSqs.length))
    let bLenOk := decide (B_es.length = normSqs.length) && B_es.all (fun be => decide (be.length = r))
    let gs := idxs.map (fun idx => normSqs.getD idx 1)
    let sqOk := (B_es.foldl (fun (st : List ℕ × Bool) (be : List Bool) =>
      let de := st.1.headD 1
      let m := de * prodSelectedNat gs be
      (st.1.tail, st.2 && decide (Nat.sqrt m * Nat.sqrt m = m))) (normSqs, true)).2
    rOk && powOk && idxsOk && bLenOk && sqOk
  -- Complete verifier function `verify (inst, w_all)`
  let verifyFn : ConnInstance × List Bool → Bool := fun p =>
    let inst := p.1
    let w_all := p.2
    let N := (encodeConn inst).length
    let S := connToRowSystemPoly (normalizeConn inst)
    match decPair w_all with
    | none => false
    | some (w₁, w_circ) =>
      match decPair w₁ with
      | none => false
      | some (w_idxs, w_Bs) =>
        match decBitsList w_idxs, decBitsList w_Bs with
        | some idxsBits, some B_es =>
          let idxs := idxsBits.map natOfBitsLSB
          let normSqs := (List.ofFn S.vecs).map IntVec2.normSq
          if checkBasisFn N normSqs idxs B_es then
            let rClamp := min idxs.length (c * N)
            let pow2r := 2 ^ rClamp
            let gs := idxs.map (fun idx => normSqs.getD idx 1)
            let G := gs.prod
            let inW := lprsUsedWires S
            let uGates := (List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k)
            let gv := evalGates S.circuit.numInputs inW w_circ uGates
            let ev (idx : ℕ) : Bool :=
              if idx < S.circuit.numInputs then lookupWire inW w_circ idx
              else gv.getD (idx - S.circuit.numInputs) false
            let accOk := ev S.accWire.1
            let evalRowHD (row : List WRowTerm) : List (ℤ × ℕ) :=
              row.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat normSqs (t.2.map ev))
            let weakRows := List.ofFn fun j => (S.rowTerms j).map wRowTermOf
            let weakOk := (weakRows.map fun row => checkRowFn N pow2r G false (evalRowHD row)).all _root_.id
            let strictOk := match S.strictRow.map (List.map wRowTermOf) with
              | none => true
              | some srow => checkRowFn N pow2r G true (evalRowHD srow)
            accOk && weakOk && strictOk
          else false
        | _, _ => false
  -- Build `PolyTM` for `verifyFn`
  have hVerify : PolyTM (fun p : ConnInstance × List Bool => encPair (encodeConn p.1) p.2) encBool verifyFn := by
    let eIn := fun p : ConnInstance × List Bool => encPair (encodeConn p.1) p.2
    -- 1. `checkRowFn` in `PolyTM` (with `N` encoded in unary so `N ≤ (eRowIn t).length`)
    let eRowIn := encProd (encProd encUnary (encProd encNat (encProd encNat encBool))) (encList (encProd encInt encNat))
    have hCheckRow : PolyTM eRowIn encBool (fun t => checkRowFn t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2) := by
      have hN : PolyTM eRowIn encNat (fun t => t.1.1) := by
        have h0 := PolyTM.comp (PolyTM.fst_of (PolyTM.fst (eb := encProd encUnary (encProd encNat (encProd encNat encBool))) (ec := encList (encProd encInt encNat)))) PolyTM.unaryToNat
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hPow2r : PolyTM eRowIn encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
      have hG : PolyTM eRowIn encNat (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
      have hStrict : PolyTM eRowIn encBool (fun t => t.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
      have hTerms : PolyTM eRowIn (encList (encProd encInt encNat)) (fun t => t.2) := PolyTM.snd
      have hMapHD : PolyTM (encProd encUnit (encList (encProd encInt encNat))) (encList encNat)
          (fun q => q.2.map fun p => p.1.natAbs * p.2) := by
        have h1 : PolyTM (encProd encUnit (encProd encInt encNat)) encNat (fun q => q.2.1.natAbs * q.2.2) :=
          PolyTM.comp₂ (PolyTM.comp' (PolyTM.fst_of (PolyTM.snd (eb := encUnit) (ec := encProd encInt encNat))) PolyTM.intNatAbs)
            (PolyTM.snd_of (PolyTM.snd (eb := encUnit) (ec := encProd encInt encNat))) PolyTM.natMul
        exact PolyTM.listMap (ea := encUnit) (f := fun (_ : Unit) (p : ℤ × ℕ) => p.1.natAbs * p.2)
          (HasPolySplitter.prod splitEncNat) h1
      have hSumHD : PolyTM eRowIn encNat (fun t => (t.2.map fun p => p.1.natAbs * p.2).sum) := by
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eRowIn encUnit ()) hTerms) hMapHD
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp h0 listSumNat_polyTM)
      have hK : PolyTM eRowIn encNat (fun t => natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1)) :=
        PolyTM.comp' (PolyTM.comp' (PolyTM.comp₂ hG hSumHD PolyTM.natMul) PolyTM.natSucc) PolyTM.natBitLen
      have hP : PolyTM eRowIn encNat (fun t =>
          natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1) :=
        PolyTM.comp₂ hK hPow2r PolyTM.natMul
      have hMapH : PolyTM (encProd encUnit (encList (encProd encInt encNat))) (encList encNat)
          (fun q => q.2.map fun p => p.1.natAbs) := by
        have h1 : PolyTM (encProd encUnit (encProd encInt encNat)) encNat (fun q => q.2.1.natAbs) :=
          PolyTM.comp' (PolyTM.fst_of (PolyTM.snd (eb := encUnit) (ec := encProd encInt encNat))) PolyTM.intNatAbs
        exact PolyTM.listMap (ea := encUnit) (f := fun (_ : Unit) (p : ℤ × ℕ) => p.1.natAbs)
          (HasPolySplitter.prod splitEncNat) h1
      have hH : PolyTM eRowIn encNat (fun t => (t.2.map fun p => p.1.natAbs).sum + 1) := by
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eRowIn encUnit ()) hTerms) hMapH
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' (PolyTM.comp h0 listSumNat_polyTM) PolyTM.natSucc)
      have hMRaw : PolyTM eRowIn encNat (fun t =>
          natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
          natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) :=
        PolyTM.comp₂
          (PolyTM.comp₂ (PolyTM.comp₂ hP (PolyTM.comp' hG PolyTM.natBitLen) PolyTM.natAdd)
            (PolyTM.comp' hH PolyTM.natBitLen) PolyTM.natAdd)
          (PolyTM.const eRowIn encNat 4) PolyTM.natAdd
      have hBoundM : PolyTM eRowIn encNat (fun t => boundM t.1.1) :=
        PolyTM.comp₂ (PolyTM.const eRowIn encNat C_M)
          (PolyTM.comp' (PolyTM.comp' hN PolyTM.natSucc) (natPowConst_polyTM d_M)) PolyTM.natMul
      have hM : PolyTM eRowIn encNat (fun t =>
          min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
            natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1)) :=
        PolyTM.of_eq (fun _ => by simp [min_def]) (PolyTM.ite (PolyTM.comp₂ hMRaw hBoundM PolyTM.natBle) hMRaw hBoundM)
      have hN_le_len : ∀ t : (ℕ × ℕ × ℕ × Bool) × List (ℤ × ℕ), t.1.1 ≤ (eRowIn t).length := fun t => by
        have h1 : t.1.1 ≤ (encUnary t.1.1).length := by simp [encUnary]
        have h2 := left_le_encProd_length encUnary (encProd encNat (encProd encNat encBool)) t.1
        have h3 := left_le_encProd_length (encProd encUnary (encProd encNat (encProd encNat encBool)))
          (encList (encProd encInt encNat)) t
        exact le_trans h1 (le_trans h2 h3)
      have h2M : PolyTM eRowIn encNat (fun t =>
          2 * min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
            natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1)) :=
        PolyTM.of_eq (fun _ => by omega) (PolyTM.comp₂ hM hM PolyTM.natAdd)
      have hPow4M : PolyTM eRowIn encNat (fun t =>
          2 ^ (2 * min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
            natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1))) :=
        natPow2_polyTM h2M (Polynomial.C (2 * C_M) * (Polynomial.X + Polynomial.C 1) ^ d_M) (fun t => by
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          have h2 : boundM t.1.1 ≤ C_M * ((eRowIn t).length + 1) ^ d_M :=
            Nat.mul_le_mul_left C_M (Nat.pow_le_pow_left (Nat.add_le_add_right (hN_le_len t) 1) d_M)
          refine le_trans (Nat.mul_le_mul_left 2 (le_trans (Nat.min_le_right _ _) h2)) ?_
          rw [mul_assoc])
      have hExpT : PolyTM eRowIn encNat (fun t =>
          min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
            natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1) -
          natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 - 1) :=
        PolyTM.comp' (PolyTM.comp₂ hM hP PolyTM.natSub) PolyTM.natPred
      have hT : PolyTM eRowIn encInt (fun t =>
          ((2 ^ (min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
            natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1) -
          natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 - 1) : ℕ) : ℤ)) :=
        PolyTM.comp'
          (natPow2_polyTM hExpT (Polynomial.C C_M * (Polynomial.X + Polynomial.C 1) ^ d_M) (fun t => by
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
            refine le_trans (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.min_le_right _ (boundM t.1.1)))) ?_
            exact Nat.mul_le_mul_left C_M (Nat.pow_le_pow_left (Nat.add_le_add_right (hN_le_len t) 1) d_M)))
          PolyTM.intOfNat
      have hMapA : PolyTM (encProd encNat (encList (encProd encInt encNat))) (encList encInt)
          (fun q => q.2.map fun p => p.1 * (Nat.sqrt (p.2 * q.1) : ℤ)) := by
        have h1 : PolyTM (encProd encNat (encProd encInt encNat)) encInt
            (fun q => q.2.1 * (Nat.sqrt (q.2.2 * q.1) : ℤ)) :=
          PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd (eb := encNat) (ec := encProd encInt encNat)))
            (PolyTM.comp' (PolyTM.comp'
              (PolyTM.comp₂ (PolyTM.snd_of (PolyTM.snd (eb := encNat) (ec := encProd encInt encNat)))
                (PolyTM.fst (eb := encNat) (ec := encProd encInt encNat)) PolyTM.natMul)
              PolyTM.natSqrt) PolyTM.intOfNat)
            PolyTM.intMul
        exact PolyTM.listMap (ea := encNat) (f := fun (pw : ℕ) (p : ℤ × ℕ) => p.1 * (Nat.sqrt (p.2 * pw) : ℤ))
          (HasPolySplitter.prod splitEncNat) h1
      have hA : PolyTM eRowIn encInt (fun t =>
          (t.2.map fun p => p.1 * (Nat.sqrt (p.2 * 2 ^ (2 *
            min (natBitLen (t.1.2.2.1 * (t.2.map fun p => p.1.natAbs * p.2).sum + 1) * t.1.2.1 +
              natBitLen t.1.2.2.1 + natBitLen ((t.2.map fun p => p.1.natAbs).sum + 1) + 4) (boundM t.1.1))) : ℤ)).sum) := by
        have h0 := PolyTM.comp (PolyTM.pair hPow4M hTerms) hMapA
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp h0 listSumInt_polyTM)
      have hGA := PolyTM.comp₂ (PolyTM.comp' hG PolyTM.intOfNat) hA PolyTM.intMul
      have hPos := PolyTM.comp₂ hT hGA PolyTM.intBlt
      have hNeg := PolyTM.comp₂ (PolyTM.comp' hT PolyTM.intNeg) hGA PolyTM.intBlt
      exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite hStrict hPos hNeg)
    -- 2. `checkBasisFn` in `PolyTM` (with `N` encoded in unary)
    let eBasisIn := encProd (encProd encUnary (encList encNat)) (encProd (encList encNat) (encList (encList encBool)))
    have hCheckBasis : PolyTM eBasisIn encBool (fun t => checkBasisFn t.1.1 t.1.2 t.2.1 t.2.2) := by
      have hN : PolyTM eBasisIn encNat (fun t => t.1.1) := by
        have h0 := PolyTM.comp (PolyTM.fst_of (PolyTM.fst (eb := encProd encUnary (encList encNat)) (ec := encProd (encList encNat) (encList (encList encBool))))) PolyTM.unaryToNat
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hNormSqs : PolyTM eBasisIn (encList encNat) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
      have hIdxs : PolyTM eBasisIn (encList encNat) (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
      have hBes : PolyTM eBasisIn (encList (encList encBool)) (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
      have hR : PolyTM eBasisIn encNat (fun t => t.2.1.length) := PolyTM.comp' hIdxs (PolyTM.listLen splitEncNat)
      have hNormLen : PolyTM eBasisIn encNat (fun t => t.1.2.length) := PolyTM.comp' hNormSqs (PolyTM.listLen splitEncNat)
      have hROk : PolyTM eBasisIn encBool (fun t => decide (t.2.1.length ≤ c * natBitLen t.1.1)) :=
        PolyTM.comp₂ hR (PolyTM.comp₂ (PolyTM.const eBasisIn encNat c) (PolyTM.comp' hN PolyTM.natBitLen) PolyTM.natMul) PolyTM.natBle
      have hcN : PolyTM eBasisIn encNat (fun t => c * t.1.1) :=
        PolyTM.comp₂ (PolyTM.const eBasisIn encNat c) hN PolyTM.natMul
      have hRClamp : PolyTM eBasisIn encNat (fun t => min t.2.1.length (c * t.1.1)) :=
        PolyTM.of_eq (fun _ => by simp [min_def]) (PolyTM.ite (PolyTM.comp₂ hR hcN PolyTM.natBle) hR hcN)
      have hN_le_len : ∀ t : (ℕ × List ℕ) × (List ℕ × List (List Bool)), t.1.1 ≤ (eBasisIn t).length := fun t => by
        have h1 : t.1.1 ≤ (encUnary t.1.1).length := by simp [encUnary]
        have h2 := left_le_encProd_length encUnary (encList encNat) t.1
        have h3 := left_le_encProd_length (encProd encUnary (encList encNat))
          (encProd (encList encNat) (encList (encList encBool))) t
        exact le_trans h1 (le_trans h2 h3)
      have hPow2r : PolyTM eBasisIn encNat (fun t => 2 ^ min t.2.1.length (c * t.1.1)) :=
        natPow2_polyTM hRClamp (Polynomial.C c * Polynomial.X) (fun t => by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          exact le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left c (hN_le_len t)))
      have hPowOk : PolyTM eBasisIn encBool (fun t => decide (2 ^ min t.2.1.length (c * t.1.1) ≤ t.1.1 ^ c)) :=
        PolyTM.comp₂ hPow2r (PolyTM.comp' hN (natPowConst_polyTM c)) PolyTM.natBle
      have hIdxsOk : PolyTM eBasisIn encBool (fun t => t.2.1.all (fun idx => decide (idx < t.1.2.length))) := by
        have h1 : PolyTM (encProd encNat encNat) encBool (fun q => decide (q.2 < q.1)) :=
          PolyTM.comp₂ (PolyTM.snd (eb := encNat) (ec := encNat)) (PolyTM.fst (eb := encNat) (ec := encNat)) PolyTM.natBlt
        have hm := PolyTM.listMap (ea := encNat) (f := fun (m idx : ℕ) => decide (idx < m)) splitEncNat h1
        have h0 := PolyTM.comp (PolyTM.pair hNormLen hIdxs) hm
        refine PolyTM.of_eq (fun t => ?_) (PolyTM.comp h0 listAnd_polyTM)
        simp [List.all_map]
      have hBLenOk : PolyTM eBasisIn encBool (fun t =>
          decide (t.2.2.length = t.1.2.length) && t.2.2.all (fun be => decide (be.length = t.2.1.length))) := by
        have h1 := PolyTM.comp₂ (PolyTM.comp' hBes (PolyTM.listLen (splitEncList splitEncBool))) hNormLen PolyTM.natBeq
        have h2a : PolyTM (encProd encNat (encList encBool)) encBool (fun q => decide (q.2.length = q.1)) :=
          PolyTM.comp₂ (PolyTM.comp' (PolyTM.snd (eb := encNat) (ec := encList encBool)) (PolyTM.listLen splitEncBool))
            (PolyTM.fst (eb := encNat) (ec := encList encBool)) PolyTM.natBeq
        have hm := PolyTM.listMap (ea := encNat) (f := fun (r : ℕ) (be : List Bool) => decide (be.length = r))
          (splitEncList splitEncBool) h2a
        have h2 : PolyTM eBasisIn encBool (fun t => t.2.2.all (fun be => decide (be.length = t.2.1.length))) :=
          PolyTM.of_eq (fun t => by simp [List.all_map, Function.comp_def])
            (PolyTM.comp (PolyTM.comp (PolyTM.pair hR hBes) hm) listAnd_polyTM)
        exact PolyTM.comp₂ h1 h2 PolyTM.band
      have hGs : PolyTM eBasisIn (encList encNat) (fun t => t.2.1.map (fun idx => t.1.2.getD idx 1)) := by
        have h1 : PolyTM (encProd (encList encNat) encNat) encNat (fun q => q.1.getD q.2 1) :=
          PolyTM.listGetD splitEncNat 1
        have hm := PolyTM.listMap (ea := encList encNat) (f := fun (ns : List ℕ) (idx : ℕ) => ns.getD idx 1) splitEncNat h1
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.pair hNormSqs hIdxs) hm)
      have hSqOk : PolyTM eBasisIn encBool (fun t =>
          (t.2.2.foldl (fun (st : List ℕ × Bool) (be : List Bool) =>
            let de := st.1.headD 1
            let m := de * prodSelectedNat (t.2.1.map fun idx => t.1.2.getD idx 1) be
            (st.1.tail, st.2 && decide (Nat.sqrt m * Nat.sqrt m = m))) (t.1.2, true)).2) := by
        let eSt := encProd (encList encNat) encBool
        let step : List ℕ × (List ℕ × Bool) × List Bool → List ℕ × Bool := fun q =>
          let de := q.2.1.1.headD 1
          let m := de * prodSelectedNat q.1 q.2.2
          (q.2.1.1.tail, q.2.1.2 && decide (Nat.sqrt m * Nat.sqrt m = m))
        have hStep : PolyTM (encProd (encList encNat) (encProd eSt (encList encBool))) eSt step := by
          let eQ := encProd (encList encNat) (encProd eSt (encList encBool))
          have hgs : PolyTM eQ (encList encNat) (fun q => q.1) := PolyTM.fst
          have hrem : PolyTM eQ (encList encNat) (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
          have hok : PolyTM eQ encBool (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
          have hbe : PolyTM eQ (encList encBool) (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
          have hde : PolyTM eQ encNat (fun q => q.2.1.1.headD 1) := PolyTM.comp' hrem (PolyTM.listHeadD splitEncNat 1)
          have hprod : PolyTM eQ encNat (fun q => prodSelectedNat q.1 q.2.2) := by
            have h0 := PolyTM.comp (PolyTM.pair hgs hbe) prodSelectedNat_polyTM
            exact PolyTM.of_eq (fun _ => rfl) h0
          have hm : PolyTM eQ encNat (fun q => q.2.1.1.headD 1 * prodSelectedNat q.1 q.2.2) :=
            PolyTM.comp₂ hde hprod PolyTM.natMul
          have hsq : PolyTM eQ encBool (fun q =>
              decide (Nat.sqrt (q.2.1.1.headD 1 * prodSelectedNat q.1 q.2.2) *
                Nat.sqrt (q.2.1.1.headD 1 * prodSelectedNat q.1 q.2.2) =
                q.2.1.1.headD 1 * prodSelectedNat q.1 q.2.2)) :=
            PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp' hm PolyTM.natSqrt) (PolyTM.comp' hm PolyTM.natSqrt) PolyTM.natMul) hm PolyTM.natBeq
          exact PolyTM.pair (PolyTM.comp' hrem (PolyTM.listTail splitEncNat)) (PolyTM.comp₂ hok hsq PolyTM.band)
        have hFold := PolyTM.listFoldl (splitEncList splitEncBool) hStep (Polynomial.C 2 * Polynomial.X + Polynomial.C 10)
          (fun gs s₀ l k _ => by
            have hrem_le : ∀ (xs : List (List Bool)) (st : List ℕ × Bool),
                (encList encNat (xs.foldl (fun s b => step (gs, s, b)) st).1).length ≤ (encList encNat st.1).length := by
              intro xs; induction xs with
              | nil => intro st; simp
              | cons _ rest ih =>
                intro st
                refine le_trans (ih _) ?_
                cases hs : st.1 with
                | nil => simp [step, hs, encList]
                | cons _ _ => simp [step, hs, encList]; omega
            have h1 := hrem_le (l.take k) s₀
            have h2 := left_le_encProd_length (encList encNat) encBool s₀
            have h3 := left_le_encProd_length eSt (encList (encList encBool)) (s₀, l)
            have h4 := right_le_encProd_length (encList encNat) (encProd eSt (encList (encList encBool))) (gs, s₀, l)
            dsimp only [eSt] at h3 h4 ⊢
            rw [encProd_length]
            simp only [encBool, List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
            omega)
        have hPrep := PolyTM.pair hGs (PolyTM.pair (PolyTM.pair hNormSqs (PolyTM.const eBasisIn encBool true)) hBes)
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.snd_of (PolyTM.comp hPrep hFold))
      exact PolyTM.of_eq (fun _ => rfl)
        (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ hROk hPowOk PolyTM.band) hIdxsOk PolyTM.band) hBLenOk PolyTM.band) hSqOk PolyTM.band)
    -- 3. Assemble `verifyFn` in `PolyTM`
    have hInst : PolyTM eIn encodeConn Prod.fst := PolyTM.fst (eb := encodeConn) (ec := _root_.id)
    have hWall : PolyTM eIn _root_.id Prod.snd := PolyTM.snd (eb := encodeConn) (ec := _root_.id)
    have hN : PolyTM eIn encNat (fun p => (encodeConn p.1).length) := by
      have h0 := PolyTM.comp hInst (PolyTM.encLen encodeConn)
      exact PolyTM.of_eq (fun _ => rfl) h0
    have hNUnary : PolyTM eIn encUnary (fun p => (encodeConn p.1).length) :=
      PolyTM.natToUnary hN Polynomial.X (fun p => by
        simp only [Polynomial.eval_X]
        exact left_le_encProd_length encodeConn _root_.id p)
    have hS : PolyTM eIn encodeLengthProductRowSystem (fun p => connToRowSystemPoly (normalizeConn p.1)) := by
      have h0 := PolyTM.comp hInst hRedS
      exact PolyTM.of_eq (fun _ => rfl) h0
    have hULPRS : PolyTM eIn encULPRS (fun p => uLPRSOf (connToRowSystemPoly (normalizeConn p.1))) :=
      PolyTM.comp' hS (PolyTM.reindex encodeLengthProductRowSystem_eq_encULPRS)
    have hTail1 := PolyTM.comp' hULPRS (splitEncNat.snd_concat (eb := _))
    have hVecs : PolyTM eIn (encList encIntVec2) (fun p => List.ofFn (connToRowSystemPoly (normalizeConn p.1)).vecs) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' hTail1 ((splitEncList splitEncIntVec2).fst_concat (eb := _)))
    have hTail2 := PolyTM.comp' hTail1 ((splitEncList splitEncIntVec2).snd_concat (eb := _))
    have hNumIn : PolyTM eIn encNat (fun p => (connToRowSystemPoly (normalizeConn p.1)).circuit.numInputs) := by
      have h0 := PolyTM.comp hTail2 (splitEncNat.fst_concat (eb := _))
      exact PolyTM.of_eq (fun _ => rfl) h0
    have hTail3 := PolyTM.comp' hTail2 (splitEncNat.snd_concat (eb := _))
    have hTail4 := PolyTM.comp' hTail3 (splitEncNat.snd_concat (eb := _))
    have hGates : PolyTM eIn (encList encRawGate)
        (fun p => (List.finRange (connToRowSystemPoly (normalizeConn p.1)).circuit.numGates).map
          fun k => wrsGateToRaw ((connToRowSystemPoly (normalizeConn p.1)).circuit.gates k)) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' hTail4 ((splitEncList splitEncRawGate).fst_concat (eb := _)))
    have hTail5 := PolyTM.comp' hTail4 ((splitEncList splitEncRawGate).snd_concat (eb := _))
    have hAccW : PolyTM eIn encNat (fun p => (connToRowSystemPoly (normalizeConn p.1)).accWire.1) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' hTail5 (splitEncNat.fst_concat (eb := _)))
    have hTail6 := PolyTM.comp' hTail5 (splitEncNat.snd_concat (eb := _))
    have hTail7 := PolyTM.comp' hTail6 (splitEncNat.snd_concat (eb := _))
    have hTail8 := PolyTM.comp' hTail7 (splitEncNat.snd_concat (eb := _))
    have hWeakRows : PolyTM eIn (encList (encList encWRowTerm))
        (fun p => List.ofFn fun j => ((connToRowSystemPoly (normalizeConn p.1)).rowTerms j).map wRowTermOf) :=
      PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' hTail8 ((splitEncList (splitEncList splitEncWRowTerm)).fst_concat (eb := _)))
    have hStrictRow : PolyTM eIn (encOption (encList encWRowTerm))
        (fun p => (connToRowSystemPoly (normalizeConn p.1)).strictRow.map (List.map wRowTermOf)) := by
      have h0 := PolyTM.comp hTail8 ((splitEncList (splitEncList splitEncWRowTerm)).snd_concat (eb := _))
      exact PolyTM.of_eq (fun _ => rfl) h0
    -- `normSqs`
    have hNormSqs : PolyTM eIn (encList encNat)
        (fun p => (List.ofFn (connToRowSystemPoly (normalizeConn p.1)).vecs).map IntVec2.normSq) := by
      have hns : PolyTM (encProd encUnit encIntVec2) encNat (fun q => q.2.normSq) := by
        have hv : PolyTM (encProd encUnit encIntVec2) (encCat encInt encInt) (fun q => (q.2.a, q.2.b)) :=
          PolyTM.comp' (PolyTM.snd (eb := encUnit) (ec := encIntVec2))
            (PolyTM.reindex (ea := encIntVec2) (eb := encCat encInt encInt) (f := fun v : IntVec2 => (v.a, v.b)) (fun _ => rfl))
        have ha : PolyTM (encProd encUnit encIntVec2) encNat (fun q => q.2.a.natAbs) := by
          have h0 := PolyTM.comp (PolyTM.comp hv (splitEncInt.fst_concat (eb := encInt))) PolyTM.intNatAbs
          exact PolyTM.of_eq (fun _ => rfl) h0
        have hb : PolyTM (encProd encUnit encIntVec2) encNat (fun q => q.2.b.natAbs) := by
          have h0 := PolyTM.comp (PolyTM.comp hv (splitEncInt.snd_concat (eb := encInt))) PolyTM.intNatAbs
          exact PolyTM.of_eq (fun _ => rfl) h0
        exact PolyTM.of_eq (fun q => by simp [IntVec2.normSq, sq])
          (PolyTM.comp₂ (PolyTM.comp₂ ha ha PolyTM.natMul) (PolyTM.comp₂ hb hb PolyTM.natMul) PolyTM.natAdd)
      have hm := PolyTM.listMap (ea := encUnit) (f := fun (_ : Unit) (v : IntVec2) => v.normSq) splitEncIntVec2 hns
      have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eIn encUnit ()) hVecs) hm
      exact PolyTM.of_eq (fun _ => rfl) h0
    -- `lprsUsedWires S`
    have hUsedWires : PolyTM eIn (encList encNat) (fun p => lprsUsedWires (connToRowSystemPoly (normalizeConn p.1))) := by
      have hGateWires : PolyTM eIn (encList encNat)
          (fun p => ((List.finRange (connToRowSystemPoly (normalizeConn p.1)).circuit.numGates).map
            fun k => wrsGateToRaw ((connToRowSystemPoly (normalizeConn p.1)).circuit.gates k)).flatMap rawGateInputs) := by
        have hfm := PolyTM.listFlatMap (ea := encUnit) (f := fun (_ : Unit) (g : RawGate) => rawGateInputs g)
          splitEncRawGate (PolyTM.comp' (PolyTM.snd (eb := encUnit) (ec := encRawGate)) rawGateInputs_polyTM)
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eIn encUnit ()) hGates) hfm
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hTermWires : PolyTM (encProd encUnit (encList encWRowTerm)) (encList encNat)
          (fun q => q.2.flatMap fun t => t.1 ++ t.2) := by
        have h1 : PolyTM (encProd encUnit encWRowTerm) (encList encNat) (fun q => q.2.1 ++ q.2.2) := by
          have ht1 := PolyTM.comp' (PolyTM.snd (eb := encUnit) (ec := encWRowTerm)) ((splitEncList splitEncNat).fst_concat (eb := encList encNat))
          have ht2 := PolyTM.comp' (PolyTM.snd (eb := encUnit) (ec := encWRowTerm)) ((splitEncList splitEncNat).snd_concat (eb := encList encNat))
          exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ ht1 ht2 (PolyTM.listAppend encNat))
        exact PolyTM.listFlatMap (ea := encUnit) (f := fun (_ : Unit) (t : WRowTerm) => t.1 ++ t.2) splitEncWRowTerm h1
      have hWeakWires : PolyTM eIn (encList encNat)
          (fun p => (List.ofFn fun j => ((connToRowSystemPoly (normalizeConn p.1)).rowTerms j).map wRowTermOf).flatMap
            (fun row => row.flatMap fun t => t.1 ++ t.2)) := by
        have hfm := PolyTM.listFlatMap (ea := encUnit)
          (f := fun (_ : Unit) (row : List WRowTerm) => row.flatMap fun t => t.1 ++ t.2)
          (splitEncList splitEncWRowTerm) hTermWires
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eIn encUnit ()) hWeakRows) hfm
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hStrictWires : PolyTM eIn (encList encNat)
          (fun p => match (connToRowSystemPoly (normalizeConn p.1)).strictRow.map (List.map wRowTermOf) with
            | none => []
            | some ts => ts.flatMap fun t => t.1 ++ t.2) := by
        have ho := PolyTM.optionElim (PolyTM.listNil encUnit encNat) hTermWires
        refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp (PolyTM.pair (PolyTM.const eIn encUnit ()) hStrictRow) ho)
        dsimp only [Function.comp_apply]
        cases (connToRowSystemPoly (normalizeConn p.1)).strictRow <;> rfl
      have h1 := PolyTM.comp₂ (PolyTM.comp₂ hAccW hGateWires (PolyTM.listCons encNat)) hWeakWires (PolyTM.listAppend encNat)
      refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp₂ h1 hStrictWires (PolyTM.listAppend encNat))
      unfold lprsUsedWires
      cases (connToRowSystemPoly (normalizeConn p.1)).strictRow <;> rfl
    -- Pack instance data `D = ((N_unary, normSqs), (numIn, (uGates, (accW, (inW, (weakRows, strictRow))))))`
    let eData := encProd (encProd encUnary (encList encNat))
      (encProd encNat (encProd (encList encRawGate) (encProd encNat
        (encProd (encList encNat) (encProd (encList (encList encWRowTerm)) (encOption (encList encWRowTerm)))))))
    let dataFn (p : ConnInstance × List Bool) :=
      (((encodeConn p.1).length, (List.ofFn (connToRowSystemPoly (normalizeConn p.1)).vecs).map IntVec2.normSq),
        ((connToRowSystemPoly (normalizeConn p.1)).circuit.numInputs,
          ((List.finRange (connToRowSystemPoly (normalizeConn p.1)).circuit.numGates).map
              fun k => wrsGateToRaw ((connToRowSystemPoly (normalizeConn p.1)).circuit.gates k),
            ((connToRowSystemPoly (normalizeConn p.1)).accWire.1,
              (lprsUsedWires (connToRowSystemPoly (normalizeConn p.1)),
                (List.ofFn fun j => ((connToRowSystemPoly (normalizeConn p.1)).rowTerms j).map wRowTermOf,
                  (connToRowSystemPoly (normalizeConn p.1)).strictRow.map (List.map wRowTermOf)))))))
    have hData : PolyTM eIn eData dataFn :=
      PolyTM.pair (PolyTM.pair hNUnary hNormSqs)
        (PolyTM.pair hNumIn (PolyTM.pair hGates (PolyTM.pair hAccW (PolyTM.pair hUsedWires (PolyTM.pair hWeakRows hStrictRow)))))
    -- Inner checker given `(data, (w_circ, (idxsBits, B_es)))`
    let eInner := encProd eData (encProd (encList encBool) (encProd (encList (encList encBool)) (encList (encList encBool))))
    let innerFn : ((ℕ × List ℕ) × ℕ × List RawGate × ℕ × List ℕ × List (List WRowTerm) × Option (List WRowTerm)) ×
        List Bool × List (List Bool) × List (List Bool) → Bool := fun q =>
      let N := q.1.1.1
      let normSqs := q.1.1.2
      let numIn := q.1.2.1
      let uGates := q.1.2.2.1
      let accW := q.1.2.2.2.1
      let inW := q.1.2.2.2.2.1
      let weakRows := q.1.2.2.2.2.2.1
      let strictRow := q.1.2.2.2.2.2.2
      let w_circ := q.2.1
      let idxs := q.2.2.1.map natOfBitsLSB
      let B_es := q.2.2.2
      if checkBasisFn N normSqs idxs B_es then
        let rClamp := min idxs.length (c * N)
        let pow2r := 2 ^ rClamp
        let gs := idxs.map (fun idx => normSqs.getD idx 1)
        let G := gs.prod
        let gv := evalGates numIn inW w_circ uGates
        let ev (idx : ℕ) : Bool :=
          if idx < numIn then lookupWire inW w_circ idx else gv.getD (idx - numIn) false
        let accOk := ev accW
        let evalRowHD (row : List WRowTerm) : List (ℤ × ℕ) :=
          row.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat normSqs (t.2.map ev))
        let weakOk := (weakRows.map fun row => checkRowFn N pow2r G false (evalRowHD row)).all _root_.id
        let strictOk := match strictRow with
          | none => true
          | some srow => checkRowFn N pow2r G true (evalRowHD srow)
        accOk && weakOk && strictOk
      else false
    have hInner : PolyTM eInner encBool innerFn := by
      have hN_u : PolyTM eInner encUnary (fun q => q.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hN_n : PolyTM eInner encNat (fun q => q.1.1.1) := by
        have h0 := PolyTM.comp hN_u PolyTM.unaryToNat
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hNS : PolyTM eInner (encList encNat) (fun q => q.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have hNI : PolyTM eInner encNat (fun q => q.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
      have hUG : PolyTM eInner (encList encRawGate) (fun q => q.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
      have hAW : PolyTM eInner encNat (fun q => q.1.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
      have hIW : PolyTM eInner (encList encNat) (fun q => q.1.2.2.2.2.1) :=
        PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
      have hWR : PolyTM eInner (encList (encList encWRowTerm)) (fun q => q.1.2.2.2.2.2.1) :=
        PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))))
      have hSR : PolyTM eInner (encOption (encList encWRowTerm)) (fun q => q.1.2.2.2.2.2.2) :=
        PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))))
      have hWC : PolyTM eInner (encList encBool) (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
      have hIB : PolyTM eInner (encList (encList encBool)) (fun q => q.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
      have hBE : PolyTM eInner (encList (encList encBool)) (fun q => q.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
      have hIdxs : PolyTM eInner (encList encNat) (fun q => q.2.2.1.map natOfBitsLSB) := by
        have hm := PolyTM.listMap (ea := encUnit) (f := fun (_ : Unit) (bs : List Bool) => natOfBitsLSB bs)
          (splitEncList splitEncBool) (PolyTM.comp' (PolyTM.snd (eb := encUnit) (ec := encList encBool)) natOfBitsLSB_polyTM)
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.const eInner encUnit ()) hIB) hm
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hBasisOk : PolyTM eInner encBool (fun q => checkBasisFn q.1.1.1 q.1.1.2 (q.2.2.1.map natOfBitsLSB) q.2.2.2) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.pair hN_u hNS) (PolyTM.pair hIdxs hBE)) hCheckBasis
      -- `pow2r` and `G`
      have hR := PolyTM.comp' hIdxs (PolyTM.listLen splitEncNat)
      have hcN := PolyTM.comp₂ (PolyTM.const eInner encNat c) hN_n PolyTM.natMul
      have hRClamp : PolyTM eInner encNat (fun q => min (q.2.2.1.map natOfBitsLSB).length (c * q.1.1.1)) :=
        PolyTM.of_eq (fun _ => by simp [min_def]) (PolyTM.ite (PolyTM.comp₂ hR hcN PolyTM.natBle) hR hcN)
      have hPow2r : PolyTM eInner encNat (fun q => 2 ^ min (q.2.2.1.map natOfBitsLSB).length (c * q.1.1.1)) :=
        natPow2_polyTM hRClamp (Polynomial.C c * Polynomial.X) (fun q => by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have h1 : q.1.1.1 ≤ (encUnary q.1.1.1).length := by simp [encUnary]
          have h2 := left_le_encProd_length encUnary (encList encNat) q.1.1
          have h3 := left_le_encProd_length (encProd encUnary (encList encNat))
            (encProd encNat (encProd (encList encRawGate) (encProd encNat
              (encProd (encList encNat) (encProd (encList (encList encWRowTerm)) (encOption (encList encWRowTerm))))))) q.1
          have h4 := left_le_encProd_length eData
            (encProd (encList encBool) (encProd (encList (encList encBool)) (encList (encList encBool)))) q
          exact le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left c (le_trans h1 (le_trans h2 (le_trans h3 h4)))))
      have hGs : PolyTM eInner (encList encNat) (fun q => (q.2.2.1.map natOfBitsLSB).map fun idx => q.1.1.2.getD idx 1) := by
        have hm := PolyTM.listMap (ea := encList encNat) (f := fun (ns : List ℕ) (idx : ℕ) => ns.getD idx 1)
          splitEncNat (PolyTM.listGetD splitEncNat 1)
        have h0 := PolyTM.comp (PolyTM.pair hNS hIdxs) hm
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hG : PolyTM eInner encNat (fun q => ((q.2.2.1.map natOfBitsLSB).map fun idx => q.1.1.2.getD idx 1).prod) := by
        have h0 := PolyTM.comp hGs listProdNat_polyTM
        exact PolyTM.of_eq (fun _ => rfl) h0
      -- Evaluate circuit gates
      have hGV : PolyTM eInner (encList encBool) (fun q => evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1) := by
        have h0 := PolyTM.comp (PolyTM.pair (PolyTM.pair hNI (PolyTM.pair hIW hWC)) hUG) evalGates_polyTM
        exact PolyTM.of_eq (fun _ => rfl) h0
      -- Wire evaluator context `ctx = (normSqs, (numIn, (inW, (w_circ, gv))))`
      let eCtx := encProd (encList encNat) (encProd encNat (encProd (encList encNat) (encProd (encList encBool) (encList encBool))))
      have hCtx : PolyTM eInner eCtx
          (fun q => (q.1.1.2, (q.1.2.1, (q.1.2.2.2.2.1, (q.2.1, evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1))))) :=
        PolyTM.pair hNS (PolyTM.pair hNI (PolyTM.pair hIW (PolyTM.pair hWC hGV)))
      have hEvWire : PolyTM (encProd eCtx encNat) encBool (fun t =>
          if t.2 < t.1.2.1 then lookupWire t.1.2.2.1 t.1.2.2.2.1 t.2
          else t.1.2.2.2.2.getD (t.2 - t.1.2.1) false) := by
        let eE := encProd eCtx encNat
        have hni : PolyTM eE encNat (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
        have hiw : PolyTM eE (encList encNat) (fun t => t.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
        have hwc : PolyTM eE (encList encBool) (fun t => t.1.2.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
        have hgv : PolyTM eE (encList encBool) (fun t => t.1.2.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
        have hidx : PolyTM eE encNat (fun t => t.2) := PolyTM.snd
        have hlt := PolyTM.comp₂ hidx hni PolyTM.natBlt
        have hbr1 : PolyTM eE encBool (fun t => lookupWire t.1.2.2.1 t.1.2.2.2.1 t.2) := by
          have h0 := PolyTM.comp (PolyTM.pair (PolyTM.pair hiw hwc) hidx) lookupWire_polyTM
          exact PolyTM.of_eq (fun _ => rfl) h0
        have hbr2 : PolyTM eE encBool (fun t => t.1.2.2.2.2.getD (t.2 - t.1.2.1) false) := by
          have h0 := PolyTM.comp (PolyTM.pair hgv (PolyTM.comp₂ hidx hni PolyTM.natSub)) (PolyTM.listGetD splitEncBool false)
          exact PolyTM.of_eq (fun _ => rfl) h0
        exact PolyTM.of_eq (fun t => by simp) (PolyTM.ite hlt hbr1 hbr2)
      have hAccOk : PolyTM eInner encBool (fun q =>
          if q.1.2.2.2.1 < q.1.2.1 then lookupWire q.1.2.2.2.2.1 q.2.1 q.1.2.2.2.1
          else (evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1).getD (q.1.2.2.2.1 - q.1.2.1) false) := by
        have h0 := PolyTM.comp (PolyTM.pair hCtx hAW) hEvWire
        exact PolyTM.of_eq (fun _ => rfl) h0
      -- `evalRowHD` in `PolyTM`
      have hEvalTerm : PolyTM (encProd eCtx encWRowTerm) (encProd encInt encNat) (fun t =>
          let ev (idx : ℕ) := if idx < t.1.2.1 then lookupWire t.1.2.2.1 t.1.2.2.2.1 idx else t.1.2.2.2.2.getD (idx - t.1.2.1) false
          (uTwosComplement (t.2.1.map ev), prodSelectedNat t.1.1 (t.2.2.map ev))) := by
        let eT := encProd eCtx encWRowTerm
        have hctx : PolyTM eT eCtx Prod.fst := PolyTM.fst
        have hns : PolyTM eT (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
        have ht1 : PolyTM eT (encList encNat) (fun t => t.2.1) :=
          PolyTM.comp' (PolyTM.snd (eb := eCtx) (ec := encWRowTerm)) ((splitEncList splitEncNat).fst_concat (eb := encList encNat))
        have ht2 : PolyTM eT (encList encNat) (fun t => t.2.2) :=
          PolyTM.comp' (PolyTM.snd (eb := eCtx) (ec := encWRowTerm)) ((splitEncList splitEncNat).snd_concat (eb := encList encNat))
        have hMapEv := PolyTM.listMap (ea := eCtx)
          (f := fun (ctx : List ℕ × ℕ × List ℕ × List Bool × List Bool) (idx : ℕ) =>
            if idx < ctx.2.1 then lookupWire ctx.2.2.1 ctx.2.2.2.1 idx else ctx.2.2.2.2.getD (idx - ctx.2.1) false)
          splitEncNat hEvWire
        have hC := PolyTM.comp' (PolyTM.comp (PolyTM.pair hctx ht1) hMapEv) uTwosComplement_polyTM
        have hD := PolyTM.comp' (PolyTM.pair hns (PolyTM.comp (PolyTM.pair hctx ht2) hMapEv)) prodSelectedNat_polyTM
        exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair hC hD)
      have hEvalRow : PolyTM (encProd eCtx (encList encWRowTerm)) (encList (encProd encInt encNat)) (fun q =>
          let ev (idx : ℕ) := if idx < q.1.2.1 then lookupWire q.1.2.2.1 q.1.2.2.2.1 idx else q.1.2.2.2.2.getD (idx - q.1.2.1) false
          q.2.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat q.1.1 (t.2.map ev))) :=
        PolyTM.listMap (ea := eCtx)
          (f := fun ctx (t : WRowTerm) =>
            let ev (idx : ℕ) := if idx < ctx.2.1 then lookupWire ctx.2.2.1 ctx.2.2.2.1 idx else ctx.2.2.2.2.getD (idx - ctx.2.1) false
            (uTwosComplement (t.1.map ev), prodSelectedNat ctx.1 (t.2.map ev)))
          splitEncWRowTerm hEvalTerm
      -- Check weak rows & strict row
      let eRowCtx := encProd (encProd encUnary (encProd encNat encNat)) eCtx
      have hRowCtx : PolyTM eInner eRowCtx
          (fun q => ((q.1.1.1, (2 ^ min (q.2.2.1.map natOfBitsLSB).length (c * q.1.1.1),
            ((q.2.2.1.map natOfBitsLSB).map fun idx => q.1.1.2.getD idx 1).prod)),
            (q.1.1.2, (q.1.2.1, (q.1.2.2.2.2.1, (q.2.1, evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1)))))) :=
        PolyTM.pair (PolyTM.pair hN_u (PolyTM.pair hPow2r hG)) hCtx
      let checkOneRowFn (strict : Bool) : ((ℕ × ℕ × ℕ) × (List ℕ × ℕ × List ℕ × List Bool × List Bool)) × List WRowTerm → Bool := fun q =>
        let ev (idx : ℕ) := if idx < q.1.2.2.1 then lookupWire q.1.2.2.2.1 q.1.2.2.2.2.1 idx else q.1.2.2.2.2.2.getD (idx - q.1.2.2.1) false
        let hd := q.2.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat q.1.2.1 (t.2.map ev))
        checkRowFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 strict hd
      have hCheckOneRow (strict : Bool) : PolyTM (encProd eRowCtx (encList encWRowTerm)) encBool (checkOneRowFn strict) := by
        let eQ := encProd eRowCtx (encList encWRowTerm)
        have hhd := PolyTM.comp (PolyTM.pair (PolyTM.snd_of (PolyTM.fst (eb := eRowCtx) (ec := encList encWRowTerm)))
          (PolyTM.snd (eb := eRowCtx) (ec := encList encWRowTerm))) hEvalRow
        have hhdr : PolyTM eQ (encProd encUnary (encProd encNat (encProd encNat encBool)))
            (fun q => (q.1.1.1, (q.1.1.2.1, (q.1.1.2.2, strict)))) :=
          PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
            (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
              (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))) (PolyTM.const eQ encBool strict)))
        have h0 := PolyTM.comp (PolyTM.pair hhdr hhd) hCheckRow
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hWeakOk : PolyTM eInner encBool (fun q =>
          let ev (idx : ℕ) := if idx < q.1.2.1 then lookupWire q.1.2.2.2.2.1 q.2.1 idx
            else (evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1).getD (idx - q.1.2.1) false
          (q.1.2.2.2.2.2.1.map fun row =>
            checkRowFn q.1.1.1 (2 ^ min (q.2.2.1.map natOfBitsLSB).length (c * q.1.1.1))
              ((q.2.2.1.map natOfBitsLSB).map fun idx => q.1.1.2.getD idx 1).prod false
              (row.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat q.1.1.2 (t.2.map ev)))).all _root_.id) := by
        have hm := PolyTM.listMap (ea := eRowCtx)
          (f := fun rc (row : List WRowTerm) => checkOneRowFn false (rc, row))
          (splitEncList splitEncWRowTerm) (hCheckOneRow false)
        have h0 := PolyTM.comp (PolyTM.comp (PolyTM.pair hRowCtx hWR) hm) listAnd_polyTM
        exact PolyTM.of_eq (fun _ => rfl) h0
      have hStrictOk : PolyTM eInner encBool (fun q =>
          let ev (idx : ℕ) := if idx < q.1.2.1 then lookupWire q.1.2.2.2.2.1 q.2.1 idx
            else (evalGates q.1.2.1 q.1.2.2.2.2.1 q.2.1 q.1.2.2.1).getD (idx - q.1.2.1) false
          match q.1.2.2.2.2.2.2 with
          | none => true
          | some srow => checkRowFn q.1.1.1 (2 ^ min (q.2.2.1.map natOfBitsLSB).length (c * q.1.1.1))
              ((q.2.2.1.map natOfBitsLSB).map fun idx => q.1.1.2.getD idx 1).prod true
              (srow.map fun t => (uTwosComplement (t.1.map ev), prodSelectedNat q.1.1.2 (t.2.map ev)))) := by
        have ho := PolyTM.optionElim (PolyTM.const eRowCtx encBool true) (hCheckOneRow true)
        have h0 := PolyTM.comp (PolyTM.pair hRowCtx hSR) ho
        refine PolyTM.of_eq (fun q => ?_) h0
        dsimp only [Function.comp_apply]
        cases q.1.2.2.2.2.2.2 <;> rfl
      have hBody := PolyTM.comp₂ (PolyTM.comp₂ hAccOk hWeakOk PolyTM.band) hStrictOk PolyTM.band
      have hIte := PolyTM.ite hBasisOk hBody (PolyTM.const eInner encBool false)
      exact PolyTM.of_eq (fun _ => rfl) hIte
    -- Decode `w_Bs`, `w_idxs`, `w₁`, `w_all` via nested `PolyTM.optionElim`
    have hStep3 : PolyTM (encProd (encProd eData (encProd (encList encBool) (encList (encList encBool))))
        (encOption (encList (encList encBool)))) encBool
        (fun q => q.2.elim false (fun B_es => innerFn (q.1.1, (q.1.2.1, (q.1.2.2, B_es))))) := by
      have hSome := PolyTM.comp
        (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
          (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
            (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) PolyTM.snd))) hInner
      exact PolyTM.optionElim (PolyTM.const _ encBool false) hSome
    have hStep2 : PolyTM (encProd (encProd eData (encProd (encList encBool) _root_.id))
        (encOption (encList (encList encBool)))) encBool
        (fun q => q.2.elim false (fun idxsBits =>
          (decBitsList q.1.2.2).elim false (fun B_es => innerFn (q.1.1, (q.1.2.1, (idxsBits, B_es)))))) := by
      have hSome := PolyTM.comp
        (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) PolyTM.snd))
          (PolyTM.comp (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) decBitsList_polyTM)) hStep3
      exact PolyTM.optionElim (PolyTM.const _ encBool false) hSome
    have hStep1 : PolyTM (encProd (encProd eData (encList encBool)) (encOption (encProd _root_.id _root_.id))) encBool
        (fun q => q.2.elim false (fun p₁ =>
          (decBitsList p₁.1).elim false (fun idxsBits =>
            (decBitsList p₁.2).elim false (fun B_es => innerFn (q.1.1, (q.1.2, (idxsBits, B_es))))))) := by
      have hSome := PolyTM.comp
        (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)))
          (PolyTM.comp (PolyTM.fst_of PolyTM.snd) decBitsList_polyTM)) hStep2
      exact PolyTM.optionElim (PolyTM.const _ encBool false) hSome
    have hStep0 : PolyTM (encProd eData (encOption (encProd _root_.id _root_.id))) encBool
        (fun q => q.2.elim false (fun p₀ =>
          (decPair p₀.1).elim false (fun p₁ =>
            (decBitsList p₁.1).elim false (fun idxsBits =>
              (decBitsList p₁.2).elim false (fun B_es => innerFn (q.1, (p₀.2, (idxsBits, B_es)))))))) := by
      have hSome := PolyTM.comp
        (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.bitsToEncListBool))
          (PolyTM.comp (PolyTM.fst_of PolyTM.snd) decPair_polyTM)) hStep1
      exact PolyTM.optionElim (PolyTM.const _ encBool false) hSome
    have hAll := PolyTM.comp (PolyTM.pair hData (PolyTM.comp hWall decPair_polyTM)) hStep0
    refine PolyTM.of_eq (fun p => ?_) hAll
    dsimp only [Function.comp_apply, verifyFn, dataFn, innerFn]
    cases decPair p.2 with
    | none => rfl
    | some p₀ =>
      dsimp only [Option.elim]
      cases decPair p₀.1 with
      | none => rfl
      | some p₁ =>
        dsimp only [Option.elim]
        cases decBitsList p₁.1 with
        | none => rfl
        | some ib =>
          dsimp only [Option.elim]
          cases decBitsList p₁.2 with
          | none => rfl
          | some bes => rfl
  -- Witness length polynomial bound: `C_wit * (N + 1) ^ d_wit`
  -- `w_idxs` has `≤ c * N` entries each of bit-length `≤ L_S`; `w_Bs` has `S.m ≤ L_S` lists each of length `≤ c * N`;
  -- `w_circ` has length `≤ L_S`. Total length `≤ 100 * (c + 1) * (N + 1) * (L_S + 1)^2 + 100`.
  let C_wit := 200 * (c + 1) * (C_S + 1) ^ 2 + 200
  let d_wit := 2 * d_S + 2
  obtain ⟨mVerify⟩ := hVerify
  refine ⟨⟨verifyFn, mVerify, C_wit, d_wit, fun inst => ?_⟩⟩
  set N := (encodeConn inst).length
  set S := connToRowSystemPoly (normalizeConn inst)
  set L_S := (encodeLengthProductRowSystem S).length
  have hN_pos : 1 ≤ N := by
    unfold N encodeConn encNat; simp; omega
  have hLS_le : L_S ≤ Q_S.eval N := hQ_S inst
  have hLS_C : L_S ≤ C_S * (N + 1) ^ d_S := le_trans hLS_le (hC_S N)
  -- Helper: `M ≤ boundM N` for any row `ts` of `S` when `r ≤ c * natBitLen N` and `2 ^ r ≤ N ^ c`
  have hM_le_bound : ∀ (r : ℕ) (idxs : Fin r → Fin S.m) (wf : Fin S.circuit.numInputs → Bool)
      (ts : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)),
      (encList encWRowTerm (ts.map wRowTermOf)).length ≤ L_S →
      r ≤ c * natBitLen N → 2 ^ r ≤ N ^ c →
      let g : Fin r → ℕ := fun j => (S.vecs (idxs j)).normSq
      let G : ℕ := ∏ j : Fin r, g j
      let ev (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool := S.circuit.evalWire wf idx.1 idx.2
      let termH (t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) : ℤ :=
        twosComplement (fun b => ev (t.coeffWires b))
      let termD (t : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) : ℕ :=
        ∏ e : Fin S.m, if ev (t.alphaWires e) then (S.vecs e).normSq else 1
      let K : ℕ := natBitLen (G * (ts.map fun t => (termH t).natAbs * termD t).sum + 1)
      let P : ℕ := K * 2 ^ r
      let H : ℕ := (ts.map fun t => (termH t).natAbs).sum + 1
      P + natBitLen G + natBitLen H + 4 ≤ boundM N := by
    intro r idxs wf ts hts_len hr_bl hr_pow g G ev termH termD K P H
    have hbl_N : natBitLen N ≤ N := by
      unfold natBitLen
      have := Nat.log_lt_self 2 (by omega : N ≠ 0)
      omega
    have hr_le : r ≤ c * (N + 1) := le_trans hr_bl (Nat.mul_le_mul_left c (by omega))
    -- Bound `(S.vecs e).normSq < 2 ^ (2 * (encIntVec2 (S.vecs e)).length)`
    have hvec_lt : ∀ v : IntVec2, v.normSq < 2 ^ (2 * (encIntVec2 v).length) := fun v => by
      have ha_bl : natBitLen v.a.natAbs ≤ (encInt v.a).length := by
        have := natBitLen_le_encNat_length v.a.natAbs; unfold encInt; simp; omega
      have hb_bl : natBitLen v.b.natAbs ≤ (encInt v.b).length := by
        have := natBitLen_le_encNat_length v.b.natAbs; unfold encInt; simp; omega
      have ha_lt : v.a.natAbs < 2 ^ (encInt v.a).length :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) v.a.natAbs) (Nat.pow_le_pow_right (by norm_num) ha_bl)
      have hb_lt : v.b.natAbs < 2 ^ (encInt v.b).length :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) v.b.natAbs) (Nat.pow_le_pow_right (by norm_num) hb_bl)
      have hlen_v : (encIntVec2 v).length = (encInt v.a).length + (encInt v.b).length := by
        unfold encIntVec2; rw [List.length_append]
      have ha_le : v.a.natAbs < 2 ^ ((encIntVec2 v).length - 1) := by
        have hpos_b : 1 ≤ (encInt v.b).length := by unfold encInt; simp
        exact lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hb_le : v.b.natAbs < 2 ^ ((encIntVec2 v).length - 1) := by
        have hpos_a : 1 ≤ (encInt v.a).length := by unfold encInt; simp
        exact lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hpos_v : 1 ≤ (encIntVec2 v).length := by unfold encIntVec2 encInt; simp
      have ha2 : v.a.natAbs ^ 2 < 2 ^ (2 * (encIntVec2 v).length - 2) := by
        calc v.a.natAbs ^ 2 < (2 ^ ((encIntVec2 v).length - 1)) ^ 2 := Nat.pow_lt_pow_left ha_le (by norm_num)
          _ = 2 ^ (2 * (encIntVec2 v).length - 2) := by rw [← pow_mul]; congr 1; omega
      have hb2 : v.b.natAbs ^ 2 < 2 ^ (2 * (encIntVec2 v).length - 2) := by
        calc v.b.natAbs ^ 2 < (2 ^ ((encIntVec2 v).length - 1)) ^ 2 := Nat.pow_lt_pow_left hb_le (by norm_num)
          _ = 2 ^ (2 * (encIntVec2 v).length - 2) := by rw [← pow_mul]; congr 1; omega
      have hpow2 : 2 ^ (2 * (encIntVec2 v).length - 2) + 2 ^ (2 * (encIntVec2 v).length - 2) ≤ 2 ^ (2 * (encIntVec2 v).length) := by
        have h1 : 2 ^ (2 * (encIntVec2 v).length - 2) + 2 ^ (2 * (encIntVec2 v).length - 2) = 2 ^ (2 * (encIntVec2 v).length - 1) := by
          have : 2 * (encIntVec2 v).length - 1 = (2 * (encIntVec2 v).length - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [h1]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold IntVec2.normSq; omega
    -- Sum of `(encIntVec2 (S.vecs e)).length` is `≤ L_S`
    have hsum_vec_len : (∑ e : Fin S.m, (encIntVec2 (S.vecs e)).length) ≤ L_S := by
      have h1 : (List.ofFn (fun e : Fin S.m => (encIntVec2 (S.vecs e)).length)).sum ≤
          (encList encIntVec2 (List.ofFn S.vecs)).length := by
        have hmap : List.ofFn (fun e : Fin S.m => (encIntVec2 (S.vecs e)).length) =
            (List.ofFn S.vecs).map (fun v => (encIntVec2 v).length) := by rw [List.map_ofFn]; rfl
        rw [hmap]
        exact encList_length_ge_sum encIntVec2 (fun v => (encIntVec2 v).length) (fun _ => le_refl _) _
      have h2 : (encList encIntVec2 (List.ofFn S.vecs)).length ≤ L_S := by
        change (encList encIntVec2 (List.ofFn S.vecs)).length ≤ (encodeLengthProductRowSystem S).length
        rw [encodeLengthProductRowSystem_eq_encULPRS]
        unfold encULPRS uLPRSOf encCat; simp only [List.length_append]; omega
      rw [← Fin.sum_ofFn]
      exact le_trans h1 h2
    have htermD_le : ∀ t, termD t ≤ 2 ^ (2 * L_S) := fun t => by
      dsimp only [termD]
      calc (∏ e : Fin S.m, if ev (t.alphaWires e) then (S.vecs e).normSq else 1)
          ≤ ∏ e : Fin S.m, 2 ^ (2 * (encIntVec2 (S.vecs e)).length) :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun e _ => by
              split_ifs
              · exact le_of_lt (hvec_lt (S.vecs e))
              · exact Nat.one_le_two_pow)
        _ = 2 ^ (∑ e : Fin S.m, 2 * (encIntVec2 (S.vecs e)).length) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = 2 ^ (2 * ∑ e : Fin S.m, (encIntVec2 (S.vecs e)).length) := by rw [← Finset.mul_sum]
        _ ≤ 2 ^ (2 * L_S) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hsum_vec_len)
    have hG_le : G ≤ 2 ^ (2 * r * L_S) := by
      dsimp only [G, g]
      have heach : ∀ j : Fin r, (S.vecs (idxs j)).normSq ≤ 2 ^ (2 * L_S) := fun j => by
        have hlen_j : (encIntVec2 (S.vecs (idxs j))).length ≤ L_S :=
          le_trans (Finset.single_le_sum (f := fun e : Fin S.m => (encIntVec2 (S.vecs e)).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (idxs j))) hsum_vec_len
        exact le_trans (le_of_lt (hvec_lt _)) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hlen_j))
      calc (∏ j : Fin r, (S.vecs (idxs j)).normSq)
          ≤ ∏ _j : Fin r, 2 ^ (2 * L_S) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => heach j)
        _ = (2 ^ (2 * L_S)) ^ r := by simp
        _ = 2 ^ (2 * r * L_S) := by rw [← pow_mul]; congr 1; ring
    have hG_bl : natBitLen G ≤ 2 * r * L_S + 1 := by
      unfold natBitLen
      have h1 : Nat.log 2 G ≤ 2 * r * L_S := by
        by_cases h0 : G = 0
        · rw [h0]; simp
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt hG_le (Nat.pow_lt_pow_right (by norm_num) (by omega))))
      omega
    have hts_card : ts.length ≤ L_S := by
      have h1 := encList_length_ge encWRowTerm (ts.map wRowTermOf)
      rw [List.length_map] at h1; omega
    have htermH_le : ∀ t ∈ ts, (termH t).natAbs ≤ 2 ^ L_S := fun t ht => by
      have hcw_le : S.coeffWidth ≤ L_S := by
        have hmem : wRowTermOf t ∈ ts.map wRowTermOf := List.mem_map.mpr ⟨t, ht, rfl⟩
        have h1 : (encWRowTerm (wRowTermOf t)).length ≤ (encList encWRowTerm (ts.map wRowTermOf)).length := by
          clear hts_len hts_card
          generalize ts.map wRowTermOf = xs at hmem
          induction xs with
          | nil => cases hmem
          | cons y ys ih =>
            simp only [encList, List.length_cons, List.length_append]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := ih hmem'; omega
        have h2 : S.coeffWidth ≤ (encWRowTerm (wRowTermOf t)).length := by
          have h3 := encList_length_ge encNat (List.ofFn fun b => (t.coeffWires b).1)
          rw [List.length_ofFn] at h3
          change S.coeffWidth ≤ (encList encNat (List.ofFn fun b => (t.coeffWires b).1) ++
            encList encNat (List.ofFn fun e => (t.alphaWires e).1)).length
          rw [List.length_append]; omega
        exact le_trans h2 (le_trans h1 hts_len)
      have htc : |(twosComplement (fun b => ev (t.coeffWires b)) : ℤ)| ≤ 2 ^ S.coeffWidth := by
        unfold twosComplement
        by_cases h0 : S.coeffWidth = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte]
          have hsum_nonneg : (0 : ℤ) ≤ ∑ b : Fin (S.coeffWidth - 1),
              if ev (t.coeffWires ⟨b.1, by omega⟩) then (2 : ℤ) ^ b.1 else 0 :=
            Finset.sum_nonneg (fun b _ => by split_ifs <;> positivity)
          have hsum_lt : (∑ b : Fin (S.coeffWidth - 1),
              if ev (t.coeffWires ⟨b.1, by omega⟩) then (2 : ℤ) ^ b.1 else 0) < (2 : ℤ) ^ (S.coeffWidth - 1) := by
            have hle : (∑ b : Fin (S.coeffWidth - 1),
                if ev (t.coeffWires ⟨b.1, by omega⟩) then (2 : ℤ) ^ b.1 else 0) ≤
                ∑ b : Fin (S.coeffWidth - 1), (2 : ℤ) ^ b.1 :=
              Finset.sum_le_sum (fun b _ => by
                split_ifs
                · exact le_refl _
                · exact pow_nonneg (by norm_num) b.1)
            have hgeom : ∀ w : ℕ, (∑ b : Fin w, (2 : ℤ) ^ b.1) + 1 = (2 : ℤ) ^ w := fun w => by
              induction w with
              | zero => simp
              | succ w' ih => rw [Fin.sum_univ_castSucc, pow_succ]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
            linarith [hgeom (S.coeffWidth - 1)]
          have hpow_le : (2 : ℤ) ^ (S.coeffWidth - 1) ≤ (2 : ℤ) ^ S.coeffWidth :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
          by_cases hmsb : ev (t.coeffWires ⟨S.coeffWidth - 1, by omega⟩) = true
          · rw [if_pos hmsb, abs_le]; constructor <;> linarith
          · rw [if_neg hmsb, sub_zero, abs_le]; constructor <;> linarith
      have hnat : (termH t).natAbs ≤ 2 ^ S.coeffWidth := by
        dsimp only [termH]
        have : ((twosComplement (fun b => ev (t.coeffWires b))).natAbs : ℤ) ≤ ((2 ^ S.coeffWidth : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs]; exact_mod_cast htc
        exact_mod_cast this
      exact le_trans hnat (Nat.pow_le_pow_right (by norm_num) hcw_le)
    have hH_le : H < 2 ^ (2 * L_S + 2) := by
      have hsum_H : (ts.map fun t => (termH t).natAbs).sum ≤ ts.length * 2 ^ L_S := by
        have hgen : ∀ {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B := by
          intro α xs f B hf; induction xs with
          | nil => simp
          | cons x rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hf x List.mem_cons_self
            have := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
            omega
        exact hgen ts _ _ htermH_le
      have hL_lt : L_S < 2 ^ L_S := Nat.lt_two_pow_self
      dsimp only [H]
      calc (ts.map fun t => (termH t).natAbs).sum + 1
          ≤ L_S * 2 ^ L_S + 1 := by
            have := Nat.mul_le_mul_right (2 ^ L_S) hts_card; omega
        _ ≤ 2 ^ L_S * 2 ^ L_S + 2 ^ L_S := by
            have : 1 ≤ 2 ^ L_S := Nat.one_le_two_pow
            have := Nat.mul_le_mul_right (2 ^ L_S) (le_of_lt hL_lt); omega
        _ < 2 ^ (2 * L_S + 2) := by
            have h1 : 2 ^ L_S * 2 ^ L_S = 2 ^ (2 * L_S) := by rw [← pow_add]; congr 1; omega
            have h2 : 2 ^ L_S ≤ 2 ^ (2 * L_S) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h3 : 2 ^ (2 * L_S + 2) = 4 * 2 ^ (2 * L_S) := by rw [pow_add]; ring
            have h4 : 1 ≤ 2 ^ (2 * L_S) := Nat.one_le_two_pow
            omega
    have hH_bl : natBitLen H ≤ 2 * L_S + 2 := by
      unfold natBitLen
      have := Nat.log_lt_of_lt_pow (by dsimp only [H]; omega) hH_le
      omega
    have hK_le : K ≤ (2 * r + 4) * L_S + 3 := by
      have hsum_HD : (ts.map fun t => (termH t).natAbs * termD t).sum < 2 ^ (4 * L_S + 1) := by
        have hgen : ∀ {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B := by
          intro α xs f B hf; induction xs with
          | nil => simp
          | cons x rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hf x List.mem_cons_self
            have := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
            omega
        have h1 := hgen ts (fun t => (termH t).natAbs * termD t) (2 ^ L_S * 2 ^ (2 * L_S))
          (fun t ht => Nat.mul_le_mul (htermH_le t ht) (htermD_le t))
        have hL_lt : L_S < 2 ^ L_S := Nat.lt_two_pow_self
        calc (ts.map fun t => (termH t).natAbs * termD t).sum
            ≤ L_S * (2 ^ L_S * 2 ^ (2 * L_S)) := le_trans h1 (Nat.mul_le_mul_right _ hts_card)
          _ < 2 ^ L_S * (2 ^ L_S * 2 ^ (2 * L_S)) :=
              Nat.mul_lt_mul_of_pos_right hL_lt (by positivity)
          _ = 2 ^ (4 * L_S) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ < 2 ^ (4 * L_S + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have harg_lt : G * (ts.map fun t => (termH t).natAbs * termD t).sum + 1 < 2 ^ ((2 * r + 4) * L_S + 2) := by
        have hmul : G * (ts.map fun t => (termH t).natAbs * termD t).sum ≤ 2 ^ (2 * r * L_S) * 2 ^ (4 * L_S + 1) :=
          Nat.mul_le_mul hG_le (le_of_lt hsum_HD)
        have h1 : 2 ^ (2 * r * L_S) * 2 ^ (4 * L_S + 1) = 2 ^ ((2 * r + 4) * L_S + 1) := by
          rw [← pow_add]; congr 1; ring
        have h2 : 2 ^ ((2 * r + 4) * L_S + 2) = 2 * 2 ^ ((2 * r + 4) * L_S + 1) := by rw [pow_succ]; ring
        have h3 : 1 ≤ 2 ^ ((2 * r + 4) * L_S + 1) := Nat.one_le_two_pow
        omega
      dsimp only [K]; unfold natBitLen
      have := Nat.log_lt_of_lt_pow (by omega) harg_lt
      omega
    have hP_le : P ≤ ((2 * r + 4) * L_S + 3) * N ^ c := Nat.mul_le_mul hK_le hr_pow
    have htot : P + natBitLen G + natBitLen H + 4 ≤ Poly_M.eval N := by
      have hbase : (2 * r + 4) * L_S + 10 ≤ ((2 * c * (N + 1) + 4) * Q_S.eval N + 10) := by
        have h1 : 2 * r + 4 ≤ 2 * c * (N + 1) + 4 := by
          have : 2 * r ≤ 2 * (c * (N + 1)) := Nat.mul_le_mul_left 2 hr_le
          have : 2 * (c * (N + 1)) = 2 * c * (N + 1) := by ring
          omega
        have := Nat.mul_le_mul h1 hLS_le; omega
      have hPoly : Poly_M.eval N =
          (N ^ c + 2) * ((2 * c * (N + 1) + 4) * Q_S.eval N + 10) + 10 := by
        simp [Poly_M]
      rw [hPoly]
      have hsum_GH : natBitLen G + natBitLen H + 4 ≤ 2 * ((2 * r + 4) * L_S + 10) := by
        have h1 : 2 * r * L_S + 2 * L_S ≤ (2 * r + 4) * L_S := by
          have : (2 * r + 4) * L_S = 2 * r * L_S + 4 * L_S := by ring
          omega
        omega
      calc P + natBitLen G + natBitLen H + 4
          ≤ ((2 * r + 4) * L_S + 3) * N ^ c + 2 * ((2 * r + 4) * L_S + 10) := by omega
        _ ≤ ((2 * r + 4) * L_S + 10) * N ^ c + 2 * ((2 * r + 4) * L_S + 10) := by
            have := Nat.mul_le_mul_right (N ^ c) (by omega : (2 * r + 4) * L_S + 3 ≤ (2 * r + 4) * L_S + 10)
            omega
        _ = (N ^ c + 2) * ((2 * r + 4) * L_S + 10) := by ring
        _ ≤ (N ^ c + 2) * ((2 * c * (N + 1) + 4) * Q_S.eval N + 10) := Nat.mul_le_mul_left _ hbase
        _ ≤ (N ^ c + 2) * ((2 * c * (N + 1) + 4) * Q_S.eval N + 10) + 10 := by omega
    exact le_trans htot (hC_M N)
  -- Helper: `sqOk` fold invariant
  have hSqFold_iff : ∀ (gs : List ℕ) (bes : List (List Bool)) (ns : List ℕ) (acc : Bool)
      (hlen : bes.length = ns.length),
      (bes.foldl (fun (st : List ℕ × Bool) (be : List Bool) =>
        let de := st.1.headD 1
        let m := de * prodSelectedNat gs be
        (st.1.tail, st.2 && decide (Nat.sqrt m * Nat.sqrt m = m))) (ns, acc)).2 = true ↔
      acc = true ∧ ∀ (i : Fin ns.length),
        let m := ns.get i * prodSelectedNat gs (bes.get ⟨i.1, by omega⟩)
        Nat.sqrt m ^ 2 = m := by
    intro gs bes
    induction bes with
    | nil =>
      intro ns acc hlen
      cases ns with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons be rest ih =>
      intro ns acc hlen
      cases ns with
      | nil => simp at hlen
      | cons d ds =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.foldl_cons, List.headD_cons, List.tail_cons]
        rw [ih ds _ hlen, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hacc, h0⟩, hrest⟩
          refine ⟨hacc, fun i => ?_⟩
          cases i using Fin.cases with
          | zero => simpa [sq] using h0
          | succ j => exact hrest j
        · rintro ⟨hacc, hall⟩
          refine ⟨⟨hacc, ?_⟩, fun j => hall j.succ⟩
          simpa [sq] using hall 0
  -- Helper: `evalRowHD` matches `(termH, termD)`
  have hevalRowHD_eq : ∀ (wf : Fin S.circuit.numInputs → Bool) (w_circ : List Bool),
      (∀ (i : Fin S.circuit.numInputs), i.1 ∈ lprsUsedWires S → lookupWire (lprsUsedWires S) w_circ i.1 = wf i) →
      ∀ (ts : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth)),
      (∀ t ∈ ts, (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
        (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S)) →
      let inW := lprsUsedWires S
      let uGates := (List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k)
      let gv := evalGates S.circuit.numInputs inW w_circ uGates
      let ev (idx : ℕ) : Bool := if idx < S.circuit.numInputs then lookupWire inW w_circ idx else gv.getD (idx - S.circuit.numInputs) false
      (ts.map wRowTermOf).map (fun t =>
          (uTwosComplement (t.1.map ev), prodSelectedNat ((List.ofFn S.vecs).map IntVec2.normSq) (t.2.map ev))) =
        ts.map (fun t =>
          (twosComplement (fun b => S.circuit.evalWire wf (t.coeffWires b).1 (t.coeffWires b).2),
           ∏ e : Fin S.m, if S.circuit.evalWire wf (t.alphaWires e).1 (t.alphaWires e).2 then (S.vecs e).normSq else 1)) := by
    intro wf w_circ hagree ts hmem inW uGates gv ev
    have hwf' : ∀ (idx : ℕ) (h : idx < S.circuit.numInputs + S.circuit.numGates),
        (idx < S.circuit.numInputs → idx ∈ inW) → ev idx = S.circuit.evalWire wf idx h := by
      intro idx h hm
      let wf' : Fin S.circuit.numInputs → Bool := fun i => lookupWire inW w_circ i.1
      have hev_wf' : ev idx = S.circuit.evalWire wf' idx h := evalGates_correct S.circuit inW w_circ idx h
      rw [hev_wf']
      exact lprs_evalWire_agree_of_used S wf' wf hagree idx h hm
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    rcases hmem t ht with ⟨hcw, haw⟩
    dsimp only [Function.comp_apply, wRowTermOf]
    congr 1
    · rw [List.map_ofFn, uTwosComplement_ofFn]
      congr 1; funext b
      exact hwf' (t.coeffWires b).1 (t.coeffWires b).2 (hcw b)
    · have hnorm_ofFn : (List.ofFn S.vecs).map IntVec2.normSq = List.ofFn (fun e : Fin S.m => (S.vecs e).normSq) := by
        rw [List.map_ofFn]; rfl
      rw [hnorm_ofFn, List.map_ofFn, prodSelectedNat_ofFn]
      refine Finset.prod_congr rfl (fun e _ => ?_)
      have hev := hwf' (t.alphaWires e).1 (t.alphaWires e).2 (haw e)
      simp only [Function.comp_apply, hev]
  -- Main iff proof
  constructor
  · -- Forward: `HasFewSquareClasses c inst ∧ CONN.Accepted inst → ∃ w_all, ...`
    rintro ⟨hfew, hacc⟩
    have hbasis := (hasFewSquareClasses_iff_edgeBasis c inst).mp hfew
    rcases hbasis with ⟨r, idxs, B, hr_pow, hB_sq⟩
    have hS_acc : S.Accepted := (connToRowSystemPoly_iff (normalizeConn inst)).mpr ((normalizeConn_accepted_iff inst).mpr hacc)
    rcases hS_acc with ⟨wf, haccW, hweak, hstrict⟩
    -- Build witness `w_all`
    let idxsL : List ℕ := List.ofFn (fun j : Fin r => (idxs j).1)
    let idxsBits : List (List Bool) := idxsL.map natBitsLSB
    let B_es : List (List Bool) := List.ofFn (fun e : Fin S.m => List.ofFn (fun j : Fin r => decide (j ∈ B e)))
    let w_idxs : List Bool := encList (encList encBool) idxsBits
    let w_Bs : List Bool := encList (encList encBool) B_es
    let w₁ : List Bool := encPair w_idxs w_Bs
    let w_circ : List Bool := (lprsUsedWires S).map (fun idx => if h : idx < S.circuit.numInputs then wf ⟨idx, h⟩ else false)
    let w_all : List Bool := encPair w₁ w_circ
    have hr_bl : r ≤ c * natBitLen N := by
      cases c with
      | zero =>
        simp only [pow_zero, zero_mul] at hr_pow ⊢
        have : r = 0 := by
          by_contra hne
          have : 2 ≤ 2 ^ r := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
      | succ c' =>
        have hN_lt : N < 2 ^ natBitLen N := Nat.lt_pow_succ_log_self (by norm_num) N
        have hpow_lt : N ^ (c' + 1) < (2 ^ natBitLen N) ^ (c' + 1) := Nat.pow_lt_pow_left hN_lt (by omega)
        rw [← pow_mul] at hpow_lt
        have h2lt : 2 ^ r < 2 ^ (natBitLen N * (c' + 1)) := lt_of_le_of_lt hr_pow hpow_lt
        have hr_lt : r < natBitLen N * (c' + 1) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2lt
        rw [Nat.mul_comm] at hr_lt; omega
    have hr_le_cN : r ≤ c * N := by
      have hbl_N : natBitLen N ≤ N := by
        unfold natBitLen; have := Nat.log_lt_self 2 (by omega : N ≠ 0); omega
      exact le_trans hr_bl (Nat.mul_le_mul_left c hbl_N)
    refine ⟨w_all, ?_, ?_⟩
    · -- Polynomial witness length bound
      have hSm_le : S.m ≤ L_S := by
        have h1 := encList_length_ge encIntVec2 (List.ofFn S.vecs)
        rw [List.length_ofFn] at h1
        have h2 : (encList encIntVec2 (List.ofFn S.vecs)).length ≤ L_S := by
          change _ ≤ (encodeLengthProductRowSystem S).length
          rw [encodeLengthProductRowSystem_eq_encULPRS]; unfold encULPRS uLPRSOf encCat; simp; omega
        omega
      have hencList_bound : ∀ (xs : List (List Bool)) (B : ℕ),
          (∀ x ∈ xs, x.length ≤ B) → (encList (encList encBool) xs).length ≤ xs.length * (2 * B + 5) + 1 := by
        intro xs B hB
        rw [encList_encList_encBool_length]
        have hsum : (xs.map fun w => 2 * w.length + 2).sum ≤ xs.length * (2 * B + 5) := by
          induction xs with
          | nil => simp
          | cons x rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hx := hB x List.mem_cons_self
            have hr := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
            have hmul : (rest.length + 1) * (2 * B + 5) = rest.length * (2 * B + 5) + (2 * B + 5) := by ring
            omega
        omega
      have hnatBits_len : ∀ n : ℕ, (natBitsLSB n).length ≤ n := by
        intro n; induction n using Nat.strongRecOn with
        | ind n ih =>
          cases n with
          | zero => simp [natBitsLSB]
          | succ m =>
            rw [natBitsLSB]; simp only [List.length_cons]
            have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
            have := ih ((m + 1) / 2) hdiv; omega
      have hw_idxs_len : w_idxs.length ≤ r * (2 * L_S + 5) + 1 := by
        have h1 := hencList_bound idxsBits L_S (fun bs hbs => by
          rcases List.mem_map.mp hbs with ⟨idx, hidx, rfl⟩
          rcases List.mem_ofFn.mp hidx with ⟨j, rfl⟩
          have hbl := hnatBits_len (idxs j).1
          have hlt : (idxs j).1 < L_S := lt_of_lt_of_le (idxs j).2 hSm_le
          omega)
        have hlen_ib : idxsBits.length = r := by simp [idxsBits, idxsL]
        rw [hlen_ib] at h1; exact h1
      have hw_Bs_len : w_Bs.length ≤ S.m * (2 * r + 5) + 1 := by
        have h1 := hencList_bound B_es r (fun be hbe => by
          rcases List.mem_ofFn.mp hbe with ⟨e, rfl⟩; simp)
        have hlen_be : B_es.length = S.m := by simp [B_es]
        rw [hlen_be] at h1; exact h1
      have hw_circ_len : w_circ.length ≤ L_S := by
        have h1 : w_circ.length = (lprsUsedWires S).length := by simp [w_circ]
        rw [h1]; exact lprsUsedWires_length_le S
      have hwall_len : w_all.length ≤ 4 * (r * (2 * L_S + 5)) + 2 * (S.m * (2 * r + 5)) + L_S + 20 := by
        dsimp only [w_all, w₁]
        rw [encPair_length, encPair_length]
        omega
      have h1 : r ≤ (c + 1) * (N + 1) := by
        have := Nat.mul_le_mul_right (N + 1) (Nat.le_succ c)
        exact le_trans hr_le_cN (le_trans (Nat.mul_le_mul_left c (Nat.le_succ N)) this)
      have h2 : L_S + 1 ≤ (C_S + 1) * (N + 1) ^ d_S := by
        have hpow_ge : 1 ≤ (N + 1) ^ d_S := Nat.one_le_pow _ _ (by omega)
        have : (C_S + 1) * (N + 1) ^ d_S = C_S * (N + 1) ^ d_S + (N + 1) ^ d_S := by ring
        omega
      have hprod_le : (r + 1) * (L_S + 1) ≤ (c + 1) * (C_S + 1) * (N + 1) ^ (d_S + 1) + (C_S + 1) * (N + 1) ^ d_S := by
        have hstep : (r + 1) * (L_S + 1) = r * (L_S + 1) + (L_S + 1) := by ring
        rw [hstep]
        have hm1 : r * (L_S + 1) ≤ ((c + 1) * (N + 1)) * ((C_S + 1) * (N + 1) ^ d_S) := Nat.mul_le_mul h1 h2
        have hm2 : ((c + 1) * (N + 1)) * ((C_S + 1) * (N + 1) ^ d_S) = (c + 1) * (C_S + 1) * (N + 1) ^ (d_S + 1) := by
          rw [pow_succ]; ring
        omega
      have hpow_mono : (N + 1) ^ d_S ≤ (N + 1) ^ d_wit := Nat.pow_le_pow_right (by omega) (by dsimp only [d_wit]; omega)
      have hpow_mono1 : (N + 1) ^ (d_S + 1) ≤ (N + 1) ^ d_wit := Nat.pow_le_pow_right (by omega) (by dsimp only [d_wit]; omega)
      have hpow_one : 1 ≤ (N + 1) ^ d_wit := Nat.one_le_pow _ _ (by omega)
      have hA : r * (2 * L_S + 5) ≤ 5 * ((r + 1) * (L_S + 1)) := by
        have hL1 : 2 * L_S + 5 ≤ 5 * (L_S + 1) := by omega
        calc r * (2 * L_S + 5) ≤ (r + 1) * (5 * (L_S + 1)) := Nat.mul_le_mul (Nat.le_succ r) hL1
          _ = 5 * ((r + 1) * (L_S + 1)) := by ring
      have hB : S.m * (2 * r + 5) ≤ 5 * ((r + 1) * (L_S + 1)) := by
        have hr1 : 2 * r + 5 ≤ 5 * (r + 1) := by omega
        calc S.m * (2 * r + 5) ≤ (L_S + 1) * (5 * (r + 1)) := Nat.mul_le_mul (by omega) hr1
          _ = 5 * ((r + 1) * (L_S + 1)) := by ring
      have hC : L_S ≤ (r + 1) * (L_S + 1) :=
        le_trans (Nat.le_succ L_S) (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
      have hmain : (r + 1) * (L_S + 1) ≤ 2 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit := by
        have hcs : C_S + 1 ≤ (C_S + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        have ht1 : (c + 1) * (C_S + 1) * (N + 1) ^ (d_S + 1) ≤ (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (c + 1) hcs) hpow_mono1
        have ht2 : (C_S + 1) * (N + 1) ^ d_S ≤ (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit :=
          Nat.mul_le_mul (le_trans hcs (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))) hpow_mono
        have h2eq : 2 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit =
            (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit + (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit := by ring
        omega
      have h31 : 4 * (r * (2 * L_S + 5)) + 2 * (S.m * (2 * r + 5)) + L_S ≤ 31 * ((r + 1) * (L_S + 1)) := by omega
      have h31m : 31 * ((r + 1) * (L_S + 1)) ≤ 200 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit := by
        calc 31 * ((r + 1) * (L_S + 1))
            ≤ 31 * (2 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit) := Nat.mul_le_mul_left 31 hmain
          _ = 62 * ((c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit) := by ring
          _ ≤ 200 * ((c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 200 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit := by ring
      have hCwit_expand : C_wit * (N + 1) ^ d_wit =
          200 * (c + 1) * (C_S + 1) ^ 2 * (N + 1) ^ d_wit + 200 * (N + 1) ^ d_wit := by
        dsimp only [C_wit]; ring
      omega
    · -- `verifyFn (inst, w_all) = true`
      dsimp only [verifyFn]
      rw [decPair_encPair w₁ w_circ]; dsimp only
      rw [decPair_encPair w_idxs w_Bs]; dsimp only
      rw [decBitsList_encList idxsBits, decBitsList_encList B_es]; dsimp only
      have hidxs_dec : idxsBits.map natOfBitsLSB = idxsL := by
        simp [idxsBits, List.map_map, Function.comp_def, natOfBitsLSB_natBitsLSB]
      rw [hidxs_dec]
      set normSqs := (List.ofFn S.vecs).map IntVec2.normSq
      have hnorm_ofFn : normSqs = List.ofFn (fun e : Fin S.m => (S.vecs e).normSq) := by
        simp [normSqs, List.map_ofFn, Function.comp_def]
      have hgs_eq : idxsL.map (fun idx => normSqs.getD idx 1) = List.ofFn (fun j : Fin r => (S.vecs (idxs j)).normSq) := by
        rw [hnorm_ofFn]
        dsimp only [idxsL]
        rw [List.map_ofFn]
        congr 1; funext j
        have hlt : (idxs j).1 < (List.ofFn fun e : Fin S.m => (S.vecs e).normSq).length := by
          rw [List.length_ofFn]; exact (idxs j).2
        dsimp only [Function.comp_apply]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp
      have hG_eq : (idxsL.map (fun idx => normSqs.getD idx 1)).prod = ∏ j : Fin r, (S.vecs (idxs j)).normSq := by
        rw [hgs_eq, Fin.prod_ofFn]
      have hmin_r : min idxsL.length (c * N) = r := by
        have hlen : idxsL.length = r := by simp [idxsL]
        rw [hlen]; exact Nat.min_eq_left hr_le_cN
      have hbasis_true : checkBasisFn N normSqs idxsL B_es = true := by
        dsimp only [checkBasisFn]
        rw [hmin_r, hgs_eq]
        have hlen_idxs : idxsL.length = r := by simp [idxsL]
        have hlen_ns : normSqs.length = S.m := by simp [normSqs]
        have hlen_be : B_es.length = S.m := by simp [B_es]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · rw [hlen_idxs]; exact hr_bl
        · exact hr_pow
        · intro idx hidx
          rcases List.mem_ofFn.mp hidx with ⟨j, rfl⟩
          rw [hlen_ns]; exact (idxs j).2
        · omega
        · intro be hbe
          rcases List.mem_ofFn.mp hbe with ⟨e, rfl⟩
          rw [hlen_idxs]; simp
        · rw [hSqFold_iff _ B_es normSqs true (by omega)]
          refine ⟨rfl, fun i => ?_⟩
          have hi_lt : i.1 < S.m := by omega
          let e : Fin S.m := ⟨i.1, hi_lt⟩
          have hns_i : normSqs.get i = (S.vecs e).normSq := by
            simp only [normSqs, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]; rfl
          have hbe_i : B_es.get ⟨i.1, by omega⟩ = List.ofFn (fun j : Fin r => decide (j ∈ B e)) := by
            simp only [B_es, List.get_eq_getElem, List.getElem_ofFn]; rfl
          rw [hns_i, hbe_i, prodSelectedNat_ofFn]
          have hprod_B : (∏ j : Fin r, if decide (j ∈ B e) = true then (S.vecs (idxs j)).normSq else 1) =
              ∏ j ∈ B e, (S.vecs (idxs j)).normSq := by
            simp only [decide_eq_true_eq, Finset.prod_ite_mem, Finset.univ_inter]
          rw [hprod_B]
          exact hB_sq e
      rw [if_pos hbasis_true, hmin_r, hG_eq]
      -- Wire lookup agrees with `wf` on `lprsUsedWires S`
      have hagree : ∀ (i : Fin S.circuit.numInputs), i.1 ∈ lprsUsedWires S →
          lookupWire (lprsUsedWires S) w_circ i.1 = wf i := fun i hi => by
        dsimp only [w_circ]
        unfold lookupWire
        rw [lookupWire_map_aux _ i.1 _ false, if_pos hi, dif_pos i.2]
      -- `accOk = true`
      have hacc_true : (if S.accWire.1 < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ S.accWire.1
          else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
            ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
            (S.accWire.1 - S.circuit.numInputs) false) = true := by
        let wf' : Fin S.circuit.numInputs → Bool := fun i => lookupWire (lprsUsedWires S) w_circ i.1
        have h1 := evalGates_correct S.circuit (lprsUsedWires S) w_circ S.accWire.1 S.accWire.2
        rw [h1, lprs_evalWire_agree_of_used S wf' wf hagree S.accWire.1 S.accWire.2 (fun _ => by
          unfold lprsUsedWires; exact List.mem_cons_self)]
        exact haccW
      -- Helper for checking a row `ts` via `row_sign_decision_of_sqClass`
      have hcheck_row_iff : ∀ (ts : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth))
          (strict : Bool),
          (encList encWRowTerm (ts.map wRowTermOf)).length ≤ L_S →
          (∀ t ∈ ts, (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
            (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S)) →
          (checkRowFn N (2 ^ r) (∏ j : Fin r, (S.vecs (idxs j)).normSq) strict
            ((ts.map wRowTermOf).map fun t =>
              (uTwosComplement (t.1.map fun idx =>
                if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                  ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                  (idx - S.circuit.numInputs) false),
              prodSelectedNat normSqs (t.2.map fun idx =>
                if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                  ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                  (idx - S.circuit.numInputs) false))) = true ↔
          (if strict then 0 < S.evalTerms wf ts else 0 ≤ S.evalTerms wf ts)) := by
        intro ts strict hts_len hts_mem
        rw [hevalRowHD_eq wf w_circ hagree ts hts_mem]
        have hM_le := hM_le_bound r idxs wf ts hts_len hr_bl hr_pow
        have hdec := row_sign_decision_of_sqClass S r idxs B (fun e => ⟨Nat.sqrt _, (hB_sq e).symm⟩) wf ts
        dsimp only [checkRowFn]
        simp only [List.map_map, Function.comp_def]
        rw [Nat.min_eq_left hM_le]
        have h4M : ∀ m, 2 ^ (2 * m) = 4 ^ m := fun m => by rw [pow_mul]; norm_num
        simp only [h4M, Nat.cast_pow, Nat.cast_ofNat]
        cases strict with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact hdec.1.symm
        | true =>
          simp only [↓reduceIte, decide_eq_true_eq]
          exact hdec.2.symm
      -- Weak rows ok
      have hweak_true : ((List.ofFn fun j => (S.rowTerms j).map wRowTermOf).map fun row =>
          checkRowFn N (2 ^ r) (∏ j : Fin r, (S.vecs (idxs j)).normSq) false
            (row.map fun t =>
              (uTwosComplement (t.1.map fun idx =>
                if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                  ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                  (idx - S.circuit.numInputs) false),
              prodSelectedNat normSqs (t.2.map fun idx =>
                if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                  ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                  (idx - S.circuit.numInputs) false)))).all _root_.id = true := by
        rw [List.all_eq_true]
        intro b hb
        rcases List.mem_map.mp hb with ⟨row, hrow, rfl⟩
        rcases List.mem_ofFn.mp hrow with ⟨j, rfl⟩
        have hj_len : (encList encWRowTerm ((S.rowTerms j).map wRowTermOf)).length ≤ L_S := by
          have hmem : (S.rowTerms j).map wRowTermOf ∈ List.ofFn (fun i => (S.rowTerms i).map wRowTermOf) :=
            List.mem_ofFn.mpr ⟨j, rfl⟩
          have h1 : (encList encWRowTerm ((S.rowTerms j).map wRowTermOf)).length ≤
              (encList (encList encWRowTerm) (List.ofFn fun i => (S.rowTerms i).map wRowTermOf)).length := by
            generalize List.ofFn (fun i => (S.rowTerms i).map wRowTermOf) = rs at hmem
            induction rs with
            | nil => cases hmem
            | cons r0 rs' ih =>
              simp only [encList, List.length_cons, List.length_append]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · omega
              · have := ih hmem'; omega
          have h2 : (encList (encList encWRowTerm) (List.ofFn fun i => (S.rowTerms i).map wRowTermOf)).length ≤ L_S := by
            change _ ≤ (encodeLengthProductRowSystem S).length
            rw [encodeLengthProductRowSystem_eq_encULPRS]; unfold encULPRS uLPRSOf encCat; simp; omega
          exact le_trans h1 h2
        have hj_mem : ∀ t ∈ S.rowTerms j,
            (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
            (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S) := fun t ht => by
          have hrow_mem : (S.rowTerms j).map wRowTermOf ∈ List.ofFn (fun i => (S.rowTerms i).map wRowTermOf) :=
            List.mem_ofFn.mpr ⟨j, rfl⟩
          have ht_mem : wRowTermOf t ∈ (S.rowTerms j).map wRowTermOf := List.mem_map.mpr ⟨t, ht, rfl⟩
          constructor
          · intro b _
            unfold lprsUsedWires
            simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
            left; right
            refine ⟨(S.rowTerms j).map wRowTermOf, hrow_mem, wRowTermOf t, ht_mem, ?_⟩
            simp [wRowTermOf]
          · intro e _
            unfold lprsUsedWires
            simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
            left; right
            refine ⟨(S.rowTerms j).map wRowTermOf, hrow_mem, wRowTermOf t, ht_mem, ?_⟩
            simp [wRowTermOf]
        exact (hcheck_row_iff (S.rowTerms j) false hj_len hj_mem).mpr (hweak j)
      -- Strict row ok
      have hstrict_true : (match S.strictRow.map (List.map wRowTermOf) with
          | none => true
          | some srow => checkRowFn N (2 ^ r) (∏ j : Fin r, (S.vecs (idxs j)).normSq) true
              (srow.map fun t =>
                (uTwosComplement (t.1.map fun idx =>
                  if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                  else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                    ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                    (idx - S.circuit.numInputs) false),
                prodSelectedNat normSqs (t.2.map fun idx =>
                  if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                  else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                    ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                    (idx - S.circuit.numInputs) false)))) = true := by
        cases hsr : S.strictRow with
        | none => rfl
        | some ts =>
          simp only [Option.map_some]
          have hts_len : (encList encWRowTerm (ts.map wRowTermOf)).length ≤ L_S := by
            change _ ≤ (encodeLengthProductRowSystem S).length
            rw [encodeLengthProductRowSystem_eq_encULPRS]; unfold encULPRS uLPRSOf encCat
            rw [hsr]; simp [encOption]; omega
          have hts_mem : ∀ t ∈ ts,
              (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
              (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S) := fun t ht => by
            have ht_mem : wRowTermOf t ∈ ts.map wRowTermOf := List.mem_map.mpr ⟨t, ht, rfl⟩
            constructor
            · intro b _
              unfold lprsUsedWires; rw [hsr]
              simp only [List.mem_append, List.mem_flatMap]
              right; refine ⟨wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
            · intro e _
              unfold lprsUsedWires; rw [hsr]
              simp only [List.mem_append, List.mem_flatMap]
              right; refine ⟨wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
          exact (hcheck_row_iff ts true hts_len hts_mem).mpr (hstrict ts hsr)
      rw [hacc_true, hweak_true, hstrict_true]; rfl
  · -- Backward: `(∃ w_all, w_all.length ≤ ... ∧ verifyFn (inst, w_all) = true) → HasFewSquareClasses c inst ∧ CONN.Accepted inst`
    rintro ⟨w_all, _, hval⟩
    dsimp only [verifyFn] at hval
    cases h0 : decPair w_all with
    | none => rw [h0] at hval; simp at hval
    | some p₀ =>
      rcases p₀ with ⟨w₁, w_circ⟩
      rw [h0] at hval; dsimp only at hval
      cases h1 : decPair w₁ with
      | none => rw [h1] at hval; simp at hval
      | some p₁ =>
        rcases p₁ with ⟨w_idxs, w_Bs⟩
        rw [h1] at hval; dsimp only at hval
        cases h2 : decBitsList w_idxs with
        | none => rw [h2] at hval; simp at hval
        | some idxsBits =>
          rw [h2] at hval
          cases h3 : decBitsList w_Bs with
          | none => rw [h3] at hval; simp at hval
          | some B_es =>
            rw [h3] at hval; dsimp only at hval
            set idxsL := idxsBits.map natOfBitsLSB
            set normSqs := (List.ofFn S.vecs).map IntVec2.normSq
            by_cases hbas : checkBasisFn N normSqs idxsL B_es = true
            · rw [if_pos hbas] at hval
              simp only [Bool.and_eq_true] at hval
              rcases hval with ⟨⟨haccOk, hweakOk⟩, hstrictOk⟩
              -- Unpack `checkBasisFn N normSqs idxsL B_es = true`
              dsimp only [checkBasisFn] at hbas
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbas
              rcases hbas with ⟨⟨⟨⟨hr_bl, hr_pow_clamp⟩, hidxs_lt⟩, ⟨hB_len, hBe_len⟩⟩, hsq_fold⟩
              set r := idxsL.length
              have hbl_N : natBitLen N ≤ N := by
                unfold natBitLen; have := Nat.log_lt_self 2 (by omega : N ≠ 0); omega
              have hr_le_cN : r ≤ c * N := le_trans hr_bl (Nat.mul_le_mul_left c hbl_N)
              have hmin_r : min r (c * N) = r := Nat.min_eq_left hr_le_cN
              rw [hmin_r] at hr_pow_clamp hweakOk hstrictOk
              have hlen_ns : normSqs.length = S.m := by simp [normSqs]
              -- Construct `idxs : Fin r → Fin S.m` and `B : Fin S.m → Finset (Fin r)`
              let idxs : Fin r → Fin S.m := fun j =>
                ⟨idxsL.get j, by
                  have hlt := hidxs_lt (idxsL.get j) (List.get_mem idxsL j)
                  omega⟩
              let B : Fin S.m → Finset (Fin r) := fun e =>
                Finset.univ.filter fun j => (B_es.get ⟨e.1, by omega⟩).getD j.1 false = true
              have hgs_eq : idxsL.map (fun idx => normSqs.getD idx 1) =
                  List.ofFn (fun j : Fin r => (S.vecs (idxs j)).normSq) := by
                apply List.ext_getElem (by simp [r])
                intro k hk1 hk2
                have hk' : k < idxsL.length := by simp at hk1; exact hk1
                simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD]
                have hk_lt : idxsL[k]'hk' < normSqs.length := hidxs_lt (idxsL[k]'hk') (List.getElem_mem hk')
                rw [List.getElem?_eq_getElem hk_lt]
                simp only [Option.getD_some, normSqs, List.getElem_map, List.getElem_ofFn]
                rfl
              have hG_eq : (idxsL.map (fun idx => normSqs.getD idx 1)).prod =
                  ∏ j : Fin r, (S.vecs (idxs j)).normSq := by
                rw [hgs_eq, Fin.prod_ofFn]
              rw [hG_eq] at hweakOk hstrictOk
              have hB_sq : ∀ e : Fin S.m,
                  Nat.sqrt ((S.vecs e).normSq * ∏ j ∈ B e, (S.vecs (idxs j)).normSq) ^ 2 =
                    (S.vecs e).normSq * ∏ j ∈ B e, (S.vecs (idxs j)).normSq := by
                have hfold := (hSqFold_iff _ B_es normSqs true hB_len).mp hsq_fold
                intro e
                have he := hfold.2 ⟨e.1, by omega⟩
                have hns_e : normSqs.get ⟨e.1, by omega⟩ = (S.vecs e).normSq := by
                  simp only [normSqs, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
                have hbe_e : B_es.get ⟨e.1, by omega⟩ = List.ofFn (fun j : Fin r => (B_es.get ⟨e.1, by omega⟩).getD j.1 false) := by
                  have hblen : (B_es.get ⟨e.1, by omega⟩).length = r := hBe_len _ (List.get_mem B_es _)
                  apply List.ext_getElem (by rw [List.length_ofFn]; exact hblen)
                  intro k hk1 hk2
                  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hk1, Option.getD_some]
                rw [hns_e, hgs_eq, hbe_e, prodSelectedNat_ofFn] at he
                have hprod_B : (∏ j : Fin r, if (B_es.get ⟨e.1, by omega⟩).getD j.1 false = true then (S.vecs (idxs j)).normSq else 1) =
                    ∏ j ∈ B e, (S.vecs (idxs j)).normSq := by
                  dsimp only [B]; rw [Finset.prod_filter]
                rw [hprod_B] at he
                exact he
              -- 1. `HasFewSquareClasses c inst`
              have hfew : HasFewSquareClasses c inst :=
                (hasFewSquareClasses_iff_edgeBasis c inst).mpr ⟨r, idxs, B, hr_pow_clamp, hB_sq⟩
              -- 2. `CONN.Accepted inst`
              let wf : Fin S.circuit.numInputs → Bool := fun i => lookupWire (lprsUsedWires S) w_circ i.1
              have hagree : ∀ (i : Fin S.circuit.numInputs), i.1 ∈ lprsUsedWires S →
                  lookupWire (lprsUsedWires S) w_circ i.1 = wf i := fun _ _ => rfl
              have haccW : S.circuit.evalWire wf S.accWire.1 S.accWire.2 = true := by
                rw [← evalGates_correct S.circuit (lprsUsedWires S) w_circ S.accWire.1 S.accWire.2]
                exact haccOk
              have hcheck_row_iff : ∀ (ts : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth))
                  (strict : Bool),
                  (encList encWRowTerm (ts.map wRowTermOf)).length ≤ L_S →
                  (∀ t ∈ ts, (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
                    (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S)) →
                  (checkRowFn N (2 ^ r) (∏ j : Fin r, (S.vecs (idxs j)).normSq) strict
                    ((ts.map wRowTermOf).map fun t =>
                      (uTwosComplement (t.1.map fun idx =>
                        if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                        else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                          ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                          (idx - S.circuit.numInputs) false),
                      prodSelectedNat normSqs (t.2.map fun idx =>
                        if idx < S.circuit.numInputs then lookupWire (lprsUsedWires S) w_circ idx
                        else (evalGates S.circuit.numInputs (lprsUsedWires S) w_circ
                          ((List.finRange S.circuit.numGates).map fun k => wrsGateToRaw (S.circuit.gates k))).getD
                          (idx - S.circuit.numInputs) false))) = true ↔
                  (if strict then 0 < S.evalTerms wf ts else 0 ≤ S.evalTerms wf ts)) := by
                intro ts strict hts_len hts_mem
                rw [hevalRowHD_eq wf w_circ hagree ts hts_mem]
                have hM_le := hM_le_bound r idxs wf ts hts_len hr_bl hr_pow_clamp
                have hdec := row_sign_decision_of_sqClass S r idxs B (fun e => ⟨Nat.sqrt _, (hB_sq e).symm⟩) wf ts
                dsimp only [checkRowFn]
                simp only [List.map_map, Function.comp_def]
                rw [Nat.min_eq_left hM_le]
                have h4M : ∀ m, 2 ^ (2 * m) = 4 ^ m := fun m => by rw [pow_mul]; norm_num
                simp only [h4M, Nat.cast_pow, Nat.cast_ofNat]
                cases strict with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                  exact hdec.1.symm
                | true =>
                  simp only [↓reduceIte, decide_eq_true_eq]
                  exact hdec.2.symm
              have hweak : ∀ j : Fin S.k, 0 ≤ S.evalTerms wf (S.rowTerms j) := fun j => by
                have hall := List.all_eq_true.mp hweakOk
                have hmem_row : (S.rowTerms j).map wRowTermOf ∈ List.ofFn (fun i => (S.rowTerms i).map wRowTermOf) :=
                  List.mem_ofFn.mpr ⟨j, rfl⟩
                have hrow_ok := hall _ (List.mem_map.mpr ⟨_, hmem_row, rfl⟩)
                have hj_len : (encList encWRowTerm ((S.rowTerms j).map wRowTermOf)).length ≤ L_S := by
                  have h1 : (encList encWRowTerm ((S.rowTerms j).map wRowTermOf)).length ≤
                      (encList (encList encWRowTerm) (List.ofFn fun i => (S.rowTerms i).map wRowTermOf)).length := by
                    generalize List.ofFn (fun i => (S.rowTerms i).map wRowTermOf) = rs at hmem_row
                    induction rs with
                    | nil => cases hmem_row
                    | cons r0 rs' ih =>
                      simp only [encList, List.length_cons, List.length_append]
                      rcases List.mem_cons.mp hmem_row with rfl | hmem'
                      · omega
                      · have := ih hmem'; omega
                  have h2 : (encList (encList encWRowTerm) (List.ofFn fun i => (S.rowTerms i).map wRowTermOf)).length ≤ L_S := by
                    change _ ≤ (encodeLengthProductRowSystem S).length
                    rw [encodeLengthProductRowSystem_eq_encULPRS]; unfold encULPRS uLPRSOf encCat; simp; omega
                  exact le_trans h1 h2
                have hj_mem : ∀ t ∈ S.rowTerms j,
                    (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
                    (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S) := fun t ht => by
                  have ht_mem : wRowTermOf t ∈ (S.rowTerms j).map wRowTermOf := List.mem_map.mpr ⟨t, ht, rfl⟩
                  constructor
                  · intro b _
                    unfold lprsUsedWires
                    simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
                    left; right; refine ⟨_, hmem_row, wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
                  · intro e _
                    unfold lprsUsedWires
                    simp only [List.mem_append, List.mem_cons, List.mem_flatMap]
                    left; right; refine ⟨_, hmem_row, wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
                exact (hcheck_row_iff (S.rowTerms j) false hj_len hj_mem).mp hrow_ok
              have hstrict : ∀ ts, S.strictRow = some ts → 0 < S.evalTerms wf ts := fun ts hsr => by
                rw [hsr] at hstrictOk
                simp only [Option.map_some] at hstrictOk
                have hts_len : (encList encWRowTerm (ts.map wRowTermOf)).length ≤ L_S := by
                  change _ ≤ (encodeLengthProductRowSystem S).length
                  rw [encodeLengthProductRowSystem_eq_encULPRS]; unfold encULPRS uLPRSOf encCat
                  rw [hsr]; simp [encOption]; omega
                have hts_mem : ∀ t ∈ ts,
                    (∀ b : Fin S.coeffWidth, (t.coeffWires b).1 < S.circuit.numInputs → (t.coeffWires b).1 ∈ lprsUsedWires S) ∧
                    (∀ e : Fin S.m, (t.alphaWires e).1 < S.circuit.numInputs → (t.alphaWires e).1 ∈ lprsUsedWires S) := fun t ht => by
                  have ht_mem : wRowTermOf t ∈ ts.map wRowTermOf := List.mem_map.mpr ⟨t, ht, rfl⟩
                  constructor
                  · intro b _
                    unfold lprsUsedWires; rw [hsr]
                    simp only [List.mem_append, List.mem_flatMap]
                    right; refine ⟨wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
                  · intro e _
                    unfold lprsUsedWires; rw [hsr]
                    simp only [List.mem_append, List.mem_flatMap]
                    right; refine ⟨wRowTermOf t, ht_mem, ?_⟩; simp [wRowTermOf]
                exact (hcheck_row_iff ts true hts_len hts_mem).mp hstrictOk
              have hS_acc : S.Accepted := ⟨wf, haccW, hweak, hstrict⟩
              exact ⟨hfew, (normalizeConn_accepted_iff inst).mp ((connToRowSystemPoly_iff (normalizeConn inst)).mp hS_acc)⟩
            · rw [if_neg hbas] at hval; simp at hval

/-- **Appendix E Corollary 52 (Rational Edge Lengths, `c = 0`, `TM2ComputableInPolyTime`)**:
`CONN` restricted to instances whose boundary edges all have rational Euclidean lengths
belongs to `NP` (`InNP_TM`). -/
theorem corollary_52_rational_edges_in_np_tm :
    InNP_TM encodeConn (fun inst => HasRationalEdgeLengths inst ∧ CONN.Accepted inst) := by
  obtain ⟨V⟩ := corollary_52_few_square_classes_in_np_tm 0
  refine ⟨⟨V.verify, V.polyTime, V.C, V.d, fun inst => ?_⟩⟩
  rw [hasRationalEdgeLengths_iff_fewSquareClasses_zero]
  exact V.correct inst

end FewSquareClassesTM

end FewSqInternal

/-- **Appendix E Corollary 52 (`cor:few-square-classes`, `TM2ComputableInPolyTime`)**:
for every fixed `c : ℕ`, `CONN` restricted to instances whose squared boundary-edge lengths
generate a subgroup of `ℚˣ / (ℚˣ)²` of size `2^r ≤ N^c` (where `N = (encodeConn inst).length`)
belongs to `NP` (`InNPTM encodeConn`). -/
theorem corollary_52_few_square_classes_in_np_tm (c : ℕ) :
    InNPTM encodeConn (fun inst => HasFewSquareClasses c inst ∧ CONN.Accepted inst) :=
  FewSqInternal.to_inNPTM (FewSqInternal.corollary_52_few_square_classes_in_np_tm c)

/-- **Appendix E Corollary 52 (Subgroup Rank Form, `TM2ComputableInPolyTime`)**:
for every fixed `c : ℕ`, `CONN` restricted to instances whose squared boundary-edge lengths
generate a subgroup of `ℚˣ / (ℚˣ)²` of `𝔽₂`-rank at most `c * log₂ N` belongs to `NP`
(`InNPTM encodeConn`). -/
theorem corollary_52_few_square_classes_rank_in_np_tm (c : ℕ) :
    InNPTM encodeConn (fun inst =>
      (edgeSquareClassRank inst : ℝ) ≤ (c : ℝ) * Real.logb 2 ((encodeConn inst).length : ℝ) ∧
        CONN.Accepted inst) := by
  obtain ⟨V⟩ := corollary_52_few_square_classes_in_np_tm c
  refine ⟨{
    verify := V.verify
    polyTime := V.polyTime
    bound := V.bound
    sound := fun inst w hw => by
      obtain ⟨hfew, hacc⟩ := V.sound inst w hw
      exact ⟨(hasFewSquareClasses_iff_subgroup_rank c inst).mp hfew, hacc⟩
    complete := fun inst ⟨hrank, hacc⟩ =>
      V.complete inst ⟨(hasFewSquareClasses_iff_subgroup_rank c inst).mpr hrank, hacc⟩ }⟩

/-- **Appendix E Corollary 52 (Rational Edge Lengths, `c = 0`, `TM2ComputableInPolyTime`)**:
`CONN` restricted to instances whose boundary edges all have rational Euclidean lengths
belongs to `NP` (`InNPTM encodeConn`). -/
theorem corollary_52_rational_edges_in_np_tm :
    InNPTM encodeConn (fun inst => HasRationalEdgeLengths inst ∧ CONN.Accepted inst) :=
  FewSqInternal.to_inNPTM FewSqInternal.corollary_52_rational_edges_in_np_tm

end ConnLean
