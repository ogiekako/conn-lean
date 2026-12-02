import ConnLean.Millennium.Bridge
import ConnLean.Millennium.Transduce
import ConnLean.TM2NormalForm

/-!
# From the definitions of LeanMillenniumPrizeProblems back to those of this repository

`ConnLean.Millennium.Bridge` shows that `InNPTM` and `PolyTimeTMReduction` imply the notions of
LeanMillenniumPrizeProblems.  This file proves the converse:

* `inNPTM_of_inNP`: `Millennium.InNondeterministicPolynomialTime E A` implies `InNPTM ea A`,
  where `E` is the `FinEncoding` with alphabet `Bool` and encoding function `ea`;
* `tmReduction_of_polynomialTimeReducible`: `Millennium.PolynomialTimeReducible E F A B` gives a
  `PolyTimeTMReduction ea eb A B`.

Together with the forward direction, `inNPTM_iff_inNP` and `polyTimeTMReducible_iff` state that
the two sets of definitions agree.

The certificates of the Millennium definition are strings over an arbitrary finite alphabet
`Γ₁`; those of `InNPTM` are bit-strings.  A symbol `γ` is written in unary as
`true^(e γ) false`, where `e : Γ₁ ≃ Fin n` (`encWit`), and read back by a finite-state decoder
(`decWit`).  The verifier of `InNPTM` decodes the bit-string `w`, runs the Millennium checking
machine on `x # decWit w` (a finite-state transducer turns `encPair (ea x) w` into this string,
`polyTM_precomp_transduce`), and checks `|decWit w| ≤ |x| ^ k`.
-/

namespace ConnLean.MillenniumBridge

open ConnLean ConnLean.Millennium

/-! ## Changing the input of a machine along a map -/

/-- A machine computing `f` from `ea` also computes `f ∘ g` from any encoding `ec` with
`ec c = ea (g c)`. -/
def tm2Reindex {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (m : Turing.TM2ComputableInPolyTime ea eb f) (g : γ → α) (ec : γ → List αΓ)
    (hc : ∀ c, ec c = ea (g c)) : Turing.TM2ComputableInPolyTime ec eb (f ∘ g) :=
  ⟨m.toTM2ComputableAux, m.time, fun c => by rw [hc c]; exact m.outputsFun (g c)⟩

/-! ## Unary code of a finite alphabet -/

section Unary

variable (n : ℕ)

/-- Decoder state: the number of `true`s read since the last `false`, capped at `n`. -/
def decStep : Fin (n + 1) → Bool → Fin (n + 1)
  | i, true => ⟨min (i.val + 1) n, by omega⟩
  | _, false => 0

/-- On `false`, emit the symbol numbered by the counter (if it is below `n`). -/
def decOut {Γ : Type} (e : Γ ≃ Fin n) : Fin (n + 1) → Bool → Option Γ
  | _, true => none
  | i, false => if h : i.val < n then some (e.symm ⟨i.val, h⟩) else none

lemma transduce_replicate_true {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T)
    (hout : ∀ q, out q true = none) (m : ℕ) (q : Q) :
    transduce δ out q (List.replicate m true) = [] := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, hout, ih]

lemma foldl_decStep_replicate (m : ℕ) (i : Fin (n + 1)) :
    ((List.replicate m true).foldl (decStep n) i).val = min (i.val + m) n := by
  induction m generalizing i with
  | zero => simpa using (Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)).symm
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [decStep]
    omega

variable {Γ : Type} (e : Γ ≃ Fin n)

/-- The unary code of a symbol: `true^(e γ) false`. -/
def encSym (γ : Γ) : List Bool := List.replicate (e γ).val true ++ [false]

/-- The unary code of a string of symbols. -/
def encWit (y : List Γ) : List Bool := y.flatMap (encSym n e)

/-- Decoding a bit-string into a string of symbols. -/
def decWit (w : List Bool) : List Γ := transduce (decStep n) (decOut n e) 0 w

lemma transduce_encSym (γ : Γ) (rest : List Bool) :
    transduce (decStep n) (decOut n e) 0 (encSym n e γ ++ rest) =
      γ :: transduce (decStep n) (decOut n e) 0 rest := by
  have hfold : (List.replicate (e γ).val true).foldl (decStep n) 0 = ⟨(e γ).val, by omega⟩ := by
    apply Fin.ext
    rw [foldl_decStep_replicate]
    simp only [Fin.val_zero, Nat.zero_add]
    exact Nat.min_eq_left (e γ).isLt.le
  rw [encSym, List.append_assoc, transduce_append, hfold,
    transduce_replicate_true _ _ (fun _ => rfl)]
  simp [decOut, decStep]

lemma decWit_encWit (y : List Γ) : decWit n e (encWit n e y) = y := by
  induction y with
  | nil => rfl
  | cons γ y ih =>
    simp only [encWit, List.flatMap_cons] at ih ⊢
    rw [decWit, transduce_encSym, ← decWit, ih]

lemma encWit_length_le (y : List Γ) : (encWit n e y).length ≤ n * y.length := by
  induction y with
  | nil => simp [encWit]
  | cons γ y ih =>
    simp only [encWit, List.flatMap_cons, List.length_append] at ih ⊢
    have : (encSym n e γ).length ≤ n := by
      simp only [encSym, List.length_append, List.length_replicate, List.length_singleton]
      exact (e γ).isLt
    rw [List.length_cons, Nat.mul_succ]
    omega

/-! ### The transducer from `encPair x w` to the Millennium pair string `x # decWit w` -/

/-- States: `inl false` expects the tag bit of a symbol of `x`, `inl true` expects its value,
`inr i` is the decoder on `w`. -/
def pairStep : Bool ⊕ Fin (n + 1) → Bool → Bool ⊕ Fin (n + 1)
  | .inl false, true => .inl true
  | .inl false, false => .inr 0
  | .inl true, _ => .inl false
  | .inr i, b => .inr (decStep n i b)

def pairOut : Bool ⊕ Fin (n + 1) → Bool → Option (Bool ⊕ Option Γ)
  | .inl false, true => none
  | .inl false, false => some (.inr none)
  | .inl true, b => some (.inl b)
  | .inr i, b => (decOut n e i b).map (fun γ => .inr (some γ))

lemma transduce_pair_wit (i : Fin (n + 1)) (w : List Bool) :
    transduce (pairStep n) (pairOut n e) (.inr i) w =
      (transduce (decStep n) (decOut n e) i w).map (fun γ => .inr (some γ)) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    simp only [transduce_cons, pairStep, pairOut, ih, List.map_append]
    cases decOut n e i b <;> simp

lemma transduce_pair (x w : List Bool) :
    transduce (pairStep n) (pairOut n e) (.inl false) (encPair x w) =
      x.map Sum.inl ++ Sum.inr none :: (decWit n e w).map (fun γ => Sum.inr (some γ)) := by
  induction x with
  | nil =>
    simp only [encPair, List.flatMap_nil, List.nil_append, List.singleton_append,
      transduce_cons, pairStep, pairOut, transduce_pair_wit, decWit, List.map_nil]
    rfl
  | cons b x ih =>
    simp only [encPair, List.append_assoc, List.singleton_append] at ih ⊢
    simp [ih, pairStep, pairOut]

end Unary

/-! ## The converse direction -/

/-- **NP of LeanMillenniumPrizeProblems ⟹ NP of this repository.** -/
theorem inNPTM_of_inNP {α : Type} {ea : α → List Bool} (he : Function.Injective ea)
    {A : α → Prop}
    (h : _root_.Millennium.InNondeterministicPolynomialTime (finEncodingOfInjective ea he) A) :
    InNPTM ea A := by
  obtain ⟨Γ₁, hΓ, R, k, ⟨f, M, hf⟩, hL⟩ := h
  letI : Fintype Γ₁ := hΓ
  classical
  let n := Fintype.card Γ₁
  let e : Γ₁ ≃ Fin n := Fintype.equivFin Γ₁
  -- the Millennium checking machine, run on `x # decWit w`
  let g : α × List Bool → α × List Γ₁ := fun p => (p.1, decWit n e p.2)
  have h1 : PolyTM (encProd ea _root_.id) encBool (fun p => f (g p)) := by
    have M' := tm2Reindex M g
      (fun p => transduce (pairStep n) (pairOut n e) (.inl false) (encPair (ea p.1) p.2))
      (fun p => transduce_pair n e (ea p.1) p.2)
    exact PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
      (polyTM_precomp_transduce (fun p : α × List Bool => encPair (ea p.1) p.2)
        (pairStep n) (pairOut n e) (.inl false) (.inl true) ⟨M'⟩)
  -- the length of the decoded certificate
  have hlen : PolyTM _root_.id encNat (fun w => (decWit n e w).length) := by
    have hm : PolyTM
        (fun w => transduce (decStep n) (fun q b => (decOut n e q b).map (fun _ => true)) 0 w)
        encNat (fun w => (decWit n e w).length) :=
      PolyTM.of_eq (fun w => by simp [transduce_map, decWit])
        (PolyTM.encLen (fun w =>
          transduce (decStep n) (fun q b => (decOut n e q b).map (fun _ => true)) 0 w))
    obtain ⟨m⟩ := hm
    exact polyTM_precomp_transduce _root_.id (decStep n)
      (fun q b => (decOut n e q b).map (fun _ => true)) 0 true ⟨m⟩
  have h2 : PolyTM (encProd ea _root_.id) encNat (fun p => (decWit n e p.2).length) := by
    have := PolyTM.comp (PolyTM.snd (eb := ea) (ec := _root_.id)) hlen
    exact this
  have h3 : PolyTM (encProd ea _root_.id) encNat (fun p => (ea p.1).length ^ k) :=
    PolyTM.natPow_on (fa := fun p : α × List Bool => (ea p.1).length)
      (PolyTM.comp (g := fun a => (ea a).length)
        (PolyTM.fst (eb := ea) (ec := _root_.id)) (PolyTM.encLen ea))
      (PolyTM.const _ encNat k) (Polynomial.C k) (fun _ => by simp)
  have h4 : PolyTM (encProd ea _root_.id) encBool
      (fun p => decide ((decWit n e p.2).length ≤ (ea p.1).length ^ k)) :=
    PolyTM.comp₂ h2 h3 PolyTM.natBle
  refine ⟨{
    verify := fun p => f (g p) && decide ((decWit n e p.2).length ≤ (ea p.1).length ^ k)
    polyTime := PolyTM.comp₂ h1 h4 PolyTM.band
    bound := Polynomial.C n * Polynomial.X ^ k
    sound := ?_
    complete := ?_ }⟩
  · intro x w hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact (hL x).2 ⟨decWit n e w, hv.2, (hf (x, decWit n e w)).2 hv.1⟩
  · intro x hx
    obtain ⟨y, hy, hR⟩ := (hL x).1 hx
    refine ⟨encWit n e y, ?_, ?_⟩
    · have := encWit_length_le n e y
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact this.trans (Nat.mul_le_mul_left _ hy)
    · simp only [g, decWit_encWit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hf (x, y)).1 hR, hy⟩

/-- **Reductions of LeanMillenniumPrizeProblems ⟹ reductions of this repository.** -/
theorem tmReduction_of_polynomialTimeReducible {α β : Type} {ea : α → List Bool}
    {eb : β → List Bool} (ha : Function.Injective ea) (hb : Function.Injective eb)
    {A : α → Prop} {B : β → Prop}
    (h : _root_.Millennium.PolynomialTimeReducible
      (finEncodingOfInjective ea ha) (finEncodingOfInjective eb hb) A B) :
    Nonempty (PolyTimeTMReduction ea eb A B) := by
  obtain ⟨f, M, hf⟩ := h
  exact ⟨⟨f, hf, M⟩⟩

/-! ## The two sets of definitions agree -/

theorem inNPTM_iff_inNP {α : Type} {ea : α → List Bool} (he : Function.Injective ea)
    (hlen : ∀ x, 2 ≤ (ea x).length) (A : α → Prop) :
    InNPTM ea A ↔
      _root_.Millennium.InNondeterministicPolynomialTime (finEncodingOfInjective ea he) A :=
  ⟨inNP_of_inNPTM he hlen, inNPTM_of_inNP he⟩

theorem polyTimeTMReducible_iff {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : Function.Injective ea) (hb : Function.Injective eb) (A : α → Prop) (B : β → Prop) :
    Nonempty (PolyTimeTMReduction ea eb A B) ↔
      _root_.Millennium.PolynomialTimeReducible
        (finEncodingOfInjective ea ha) (finEncodingOfInjective eb hb) A B :=
  ⟨fun ⟨R⟩ => polynomialTimeReducible_of_tm ha hb R,
    tmReduction_of_polynomialTimeReducible ha hb⟩

end ConnLean.MillenniumBridge

#print axioms ConnLean.MillenniumBridge.inNPTM_iff_inNP
#print axioms ConnLean.MillenniumBridge.polyTimeTMReducible_iff
