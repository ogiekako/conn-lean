import ConnLean.Encoding

/-!
# Compositional Polynomial-Time `TM2ComputableInPolyTime` Core Library

This file builds a complete, compositional Cobham / bounded-iteration polynomial-time closure kit
directly on Mathlib's `Turing.FinTM2` and `Turing.TM2ComputableInPolyTime`, with zero custom
computation models and zero `sorry`s.

## Main Components
1. `PolyTM ea eb f` (`Nonempty (Turing.TM2ComputableInPolyTime ea eb f)`) and polynomial/step helpers.
2. `tm2_stack_length_bound`: general stack-length growth bound for any `FinTM2` execution.
3. Universal `Subroutine` embedding theorem (`Subroutine.run_outputsInTime`) and reusable stack-loop
   combinators (`moveRev`, `copyRev`, `clearStk`, `encPairMove`, `unpackPair`, `unpackDiscard`).
4. Basic operations on `List Bool`: `id`, `of_eq`, `const`, `cons`, `tail`, `isNil`, `headD`, `reverse`.
5. Sequential composition: `PolyTM.comp`.
6. Self-delimiting pairing (`encPair`), projections (`fst`, `snd`), `append_pair`, `concat`.
7. Conditional: `PolyTM.ite`.
8. Bounded iteration: `PolyTM.iter`.
9. Prefix-free splitters (`HasPolySplitter`, `splitEncBool`, `splitEncNat`, `splitEncUnary`,
   `splitEncInt`, `splitEncRat`, `splitEncOption`, `splitEncList`, etc.).
-/

open Turing StateTransition

namespace ConnLean

/-! ## Section 1: `PolyTM` Definition, `EvalsToInTime` & `Polynomial` Helpers -/

/-- A function `f : α → β` is computable in polynomial time with respect to binary encodings
`ea : α → List Bool` and `eb : β → List Bool` if there exists a Mathlib
`Turing.TM2ComputableInPolyTime ea eb f`. -/
abbrev PolyTM {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

lemma PolyTM.mk_of_nonempty {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (time : Polynomial ℕ)
    (h : ∀ a, Nonempty (TM2OutputsInTime tm (List.map eIn.invFun (ea a))
      (some (List.map eOut.invFun (eb (f a)))) (time.eval (ea a).length))) :
    PolyTM ea eb f :=
  ⟨⟨⟨tm, eIn, eOut⟩, time, fun a => Classical.choice (h a)⟩⟩

lemma list_map_equiv_cast_symm {α β : Type} (h : α = β) (l : List β) :
    List.map (Equiv.cast h).invFun l = h ▸ l := by
  subst h; simp

lemma PolyTM.mk_bool {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (tm : FinTM2) (h₀ : tm.Γ tm.k₀ = Bool) (h₁ : tm.Γ tm.k₁ = Bool)
    (time : Polynomial ℕ)
    (h : ∀ a, Nonempty (TM2OutputsInTime tm (h₀ ▸ ea a) (some (h₁ ▸ eb (f a)))
      (time.eval (ea a).length))) :
    PolyTM ea eb f := by
  refine PolyTM.mk_of_nonempty tm (Equiv.cast h₀) (Equiv.cast h₁) time (fun a => ?_)
  obtain ⟨hout⟩ := h a
  rw [list_map_equiv_cast_symm h₀, list_map_equiv_cast_symm h₁]
  exact ⟨hout⟩

lemma iterate_flip_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_flip_bind_none f n

def evalsToInTime_of_step {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 where
  steps := 1
  evals_in_steps := by simpa [flip] using h
  steps_le_m := le_rfl

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsToInTime_mono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

def evalsToInTime_step_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) :=
  evalsToInTime_mono (evalsToInTime_trans (evalsToInTime_of_step hstep) hrest) (by omega)

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-! ## Section 2: General `TM2` Stack Length Bound -/

/-- Maximum number of `push` operations executed along any single path of a `TM2.Stmt`. -/
def stmtPushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      exact h
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]
      exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushBound]
  | halt =>
    simp [TM2.stepAux, stmtPushBound]

/-- Maximum number of `push`es performed in any single step of a `FinTM2`. -/
def tmPushBound (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushBound (tm.m l))

lemma stmtPushBound_le_tmPushBound (tm : FinTM2) (l : tm.Λ) :
    stmtPushBound (tm.m l) ≤ tmPushBound tm := by
  letI : Fintype tm.Λ := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => stmtPushBound (tm.m l)) (Finset.mem_univ l)

lemma step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmPushBound tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      injection h with h
      subst h
      exact le_trans (stepAux_stk_length_le (tm.m l) v S k)
        (Nat.add_le_add_left (stmtPushBound_le_tmPushBound tm l) _)

/-- General `FinTM2` stack-length growth bound: after `t` steps, every stack has grown by at most
`tmPushBound tm * t`. -/
theorem tm2_stack_length_bound (tm : FinTM2) :
    ∀ (t : ℕ) (c₀ c : tm.Cfg),
      (flip bind tm.step)^[t] (some c₀) = some c →
      ∀ k : tm.K, (c.stk k).length ≤ (c₀.stk k).length + tmPushBound tm * t
  | 0, c₀, c, h, k => by
    simp only [Function.iterate_zero, id_eq] at h
    injection h with h
    subst h
    simp
  | t + 1, c₀, c, h, k => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[t] (tm.step c₀) = some c at h
    cases hstep : tm.step c₀ with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some c₁ =>
      rw [hstep] at h
      have h1 := step_stk_length_le tm hstep k
      have h2 := tm2_stack_length_bound tm t c₁ c h k
      calc (c.stk k).length
          ≤ (c₁.stk k).length + tmPushBound tm * t := h2
        _ ≤ ((c₀.stk k).length + tmPushBound tm) + tmPushBound tm * t := Nat.add_le_add_right h1 _
        _ = (c₀.stk k).length + tmPushBound tm * (t + 1) := by ring

lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  simp only [initList]
  split_ifs with h
  · subst h; simp
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk tm.k₁ = l := by
  simp [haltList]

/-- Polynomial upper bound on the output encoding length of any `TM2ComputableInPolyTime`. -/
noncomputable def outputLengthPoly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (tmPushBound h.tm) * h.time

lemma output_length_le_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (outputLengthPoly h).eval (ea a).length := by
  have hout := h.outputsFun a
  have hbound := tm2_stack_length_bound h.tm hout.steps _ _ hout.evals_in_steps h.tm.k₁
  rw [haltList_stk_k₁, List.length_map] at hbound
  have hinit := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (ea a)) h.tm.k₁
  rw [List.length_map] at hinit
  simp only [outputLengthPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hsteps : tmPushBound h.tm * hout.steps ≤ tmPushBound h.tm * h.time.eval (ea a).length :=
    Nat.mul_le_mul_left _ hout.steps_le_m
  omega

/-! ## Section 3: Universal `Subroutine` Embedding & Stack Loop Combinators -/

/-- Lift a `TM2.Stmt` into a host machine's statement type, redirecting `halt` to
`haltTarget` with state `haltVar`. -/
def liftStmt {K₁ K₂ : Type*} {Γ₁ : K₁ → Type*} {Γ₂ : K₂ → Type*} {Λ₁ Λ₂ σ₁ σ₂ : Type*}
    (kMap : K₁ → K₂) (eΓ : ∀ k, Γ₁ k ≃ Γ₂ (kMap k))
    (lMap : Λ₁ → Λ₂) (getVar : σ₂ → σ₁) (putVar : σ₁ → σ₂)
    (haltTarget : Λ₂) (haltVar : σ₂) :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt Γ₂ Λ₂ σ₂
  | .push k f q =>
      .push (kMap k) (fun v => eΓ k (f (getVar v)))
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q)
  | .peek k f q =>
      .peek (kMap k) (fun v o => putVar (f (getVar v) (o.map (eΓ k).symm)))
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q)
  | .pop k f q =>
      .pop (kMap k) (fun v o => putVar (f (getVar v) (o.map (eΓ k).symm)))
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q)
  | .load f q =>
      .load (fun v => putVar (f (getVar v)))
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (getVar v))
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q₁)
        (liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar q₂)
  | .goto f =>
      .goto (fun v => lMap (f (getVar v)))
  | .halt =>
      .load (fun _ => haltVar) (.goto (fun _ => haltTarget))

@[simp] lemma list_map_equiv_refl {α : Type*} (l : List α) :
    List.map (⇑(Equiv.refl α)) l = l := by
  simp

@[simp] lemma list_map_equiv_refl_symm {α : Type*} (l : List α) :
    List.map (⇑(Equiv.refl α).symm) l = l := by
  simp

@[simp] lemma equiv_refl_comp {α β : Type*} (f : α → β) :
    (⇑(Equiv.refl β) ∘ f) = f := rfl

/-- A specification embedding a `FinTM2` subroutine `M` inside a host `FinTM2` `H`. -/
structure Subroutine (M H : FinTM2) where
  kMap : M.K → H.K
  kMap_inj : Function.Injective kMap
  eΓ : ∀ k, M.Γ k ≃ H.Γ (kMap k)
  lMap : M.Λ → H.Λ
  getVar : H.σ → M.σ
  putVar : M.σ → H.σ
  get_put : ∀ s, getVar (putVar s) = s
  haltTarget : H.Λ
  haltVar : H.σ
  m_eq : ∀ l, H.m (lMap l) = liftStmt kMap eΓ lMap getVar putVar haltTarget haltVar (M.m l)

lemma stepAux_liftStmt {M H : FinTM2} (sub : Subroutine M H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (s : M.σ)
    (S_M : ∀ k, List (M.Γ k)) (S_H : ∀ k, List (H.Γ k))
    (hS : ∀ k, S_H (sub.kMap k) = (S_M k).map (sub.eΓ k)) :
    let cM := @TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq q s S_M
    let cH := @TM2.stepAux H.K H.Γ H.Λ H.σ H.kDecidableEq
      (liftStmt sub.kMap sub.eΓ sub.lMap sub.getVar sub.putVar sub.haltTarget sub.haltVar q)
      (sub.putVar s) S_H
    cH.l = (match cM.l with | some l => some (sub.lMap l) | none => some sub.haltTarget) ∧
    cH.var = (match cM.l with | some _ => sub.putVar cM.var | none => sub.haltVar) ∧
    (∀ k, cH.stk (sub.kMap k) = (cM.stk k).map (sub.eΓ k)) ∧
    (∀ k', (∀ k, k' ≠ sub.kMap k) → cH.stk k' = S_H k') := by
  letI : DecidableEq M.K := M.kDecidableEq
  letI : DecidableEq H.K := H.kDecidableEq
  induction q generalizing s S_M S_H with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, sub.get_put]
    have hS' : ∀ j, Function.update S_H (sub.kMap k) (sub.eΓ k (f s) :: S_H (sub.kMap k))
        (sub.kMap j) = (Function.update S_M k (f s :: S_M k) j).map (sub.eΓ j) := by
      intro j
      by_cases hj : j = k
      · subst hj; simp [hS]
      · have hne : sub.kMap j ≠ sub.kMap k := fun heq => hj (sub.kMap_inj heq)
        simp [hj, hne, hS]
    obtain ⟨hl, hv, hstk, hout⟩ := ih s _ _ hS'
    refine ⟨hl, hv, hstk, fun k' hk' => ?_⟩
    rw [hout k' hk', Function.update_of_ne (hk' k)]
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, sub.get_put]
    have hhead : (S_H (sub.kMap k)).head?.map (sub.eΓ k).symm = (S_M k).head? := by
      rw [hS k, List.head?_map, Option.map_map]
      simp [Function.comp_def]
    rw [hhead]
    exact ih (f s (S_M k).head?) S_M S_H hS
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, sub.get_put]
    have hhead : (S_H (sub.kMap k)).head?.map (sub.eΓ k).symm = (S_M k).head? := by
      rw [hS k, List.head?_map, Option.map_map]
      simp [Function.comp_def]
    rw [hhead]
    have hS' : ∀ j, Function.update S_H (sub.kMap k) (S_H (sub.kMap k)).tail (sub.kMap j) =
        (Function.update S_M k (S_M k).tail j).map (sub.eΓ j) := by
      intro j
      by_cases hj : j = k
      · subst hj; simp [hS, List.map_tail]
      · have hne : sub.kMap j ≠ sub.kMap k := fun heq => hj (sub.kMap_inj heq)
        simp [hj, hne, hS]
    obtain ⟨hl, hv, hstk, hout⟩ := ih (f s (S_M k).head?) _ _ hS'
    refine ⟨hl, hv, hstk, fun k' hk' => ?_⟩
    rw [hout k' hk', Function.update_of_ne (hk' k)]
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux, sub.get_put]
    exact ih (f s) S_M S_H hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, sub.get_put]
    cases f s
    · simp only [Bool.cond_false]; exact ih₂ s S_M S_H hS
    · simp only [Bool.cond_true]; exact ih₁ s S_M S_H hS
  | goto f =>
    simp [liftStmt, TM2.stepAux, sub.get_put, hS]
  | halt =>
    simp [liftStmt, TM2.stepAux, hS]

theorem Subroutine.run {M H : FinTM2} (sub : Subroutine M H) :
    ∀ (t : ℕ) (l₀ : M.Λ) (v₀ : M.σ) (S_M : ∀ k, List (M.Γ k)) (c_halt : M.Cfg)
      (S_H : ∀ k, List (H.Γ k)),
      c_halt.l = none →
      (flip bind M.step)^[t] (some ⟨some l₀, v₀, S_M⟩) = some c_halt →
      (∀ k, S_H (sub.kMap k) = (S_M k).map (sub.eΓ k)) →
      ∃ S_H' : ∀ k, List (H.Γ k),
        (flip bind H.step)^[t] (some ⟨some (sub.lMap l₀), sub.putVar v₀, S_H⟩) =
          some ⟨some sub.haltTarget, sub.haltVar, S_H'⟩ ∧
        (∀ k, S_H' (sub.kMap k) = (c_halt.stk k).map (sub.eΓ k)) ∧
        (∀ k', (∀ k, k' ≠ sub.kMap k) → S_H' k' = S_H k')
  | 0, l₀, v₀, S_M, c_halt, S_H, hnone, heval, _ => by
    simp only [Function.iterate_zero, id_eq] at heval
    injection heval with heval
    subst heval
    simp at hnone
  | t + 1, l₀, v₀, S_M, c_halt, S_H, hnone, heval, hS => by
    rw [Function.iterate_succ_apply] at heval
    set cM₁ : M.Cfg := @TM2.stepAux M.K M.Γ M.Λ M.σ M.kDecidableEq (M.m l₀) v₀ S_M
    change (flip bind M.step)^[t] (some cM₁) = some c_halt at heval
    set cH₁ : H.Cfg := @TM2.stepAux H.K H.Γ H.Λ H.σ H.kDecidableEq
      (liftStmt sub.kMap sub.eΓ sub.lMap sub.getVar sub.putVar sub.haltTarget sub.haltVar (M.m l₀))
      (sub.putVar v₀) S_H
    have haux := stepAux_liftStmt sub (M.m l₀) v₀ S_M S_H hS
    obtain ⟨hl₁, hv₁, hstk₁, hout₁⟩ := haux
    change cH₁.l = (match cM₁.l with | some l => some (sub.lMap l) | none => some sub.haltTarget) at hl₁
    change cH₁.var = (match cM₁.l with | some _ => sub.putVar cM₁.var | none => sub.haltVar) at hv₁
    change ∀ k, cH₁.stk (sub.kMap k) = (cM₁.stk k).map (sub.eΓ k) at hstk₁
    change ∀ k', (∀ k, k' ≠ sub.kMap k) → cH₁.stk k' = S_H k' at hout₁
    have hstepH : H.step ⟨some (sub.lMap l₀), sub.putVar v₀, S_H⟩ = some cH₁ := by
      simp [FinTM2.step, TM2.step, sub.m_eq l₀, cH₁]
      rfl
    rcases hcM₁_mk : cM₁ with ⟨lM₁, vM₁, SM₁⟩
    rw [hcM₁_mk] at heval hl₁ hv₁ hstk₁
    rcases hcH₁_mk : cH₁ with ⟨lH₁, vH₁, SH₁⟩
    rw [hcH₁_mk] at hl₁ hv₁ hstk₁ hout₁ hstepH
    cases lM₁ with
    | none =>
      cases t with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at heval
        injection heval with heval
        subst heval
        refine ⟨SH₁, ?_, hstk₁, hout₁⟩
        rw [Function.iterate_one]
        change H.step ⟨some (sub.lMap l₀), sub.putVar v₀, S_H⟩ =
          some ⟨some sub.haltTarget, sub.haltVar, SH₁⟩
        rw [hstepH]
        congr 1
        exact congrArg₂ (fun a b => TM2.Cfg.mk a b SH₁) hl₁ hv₁
      | succ t' =>
        rw [Function.iterate_succ_apply] at heval
        change (flip bind M.step)^[t'] (M.step ⟨none, vM₁, SM₁⟩) = some c_halt at heval
        have hnoneStep : M.step ⟨none, vM₁, SM₁⟩ = none := rfl
        rw [hnoneStep, iterate_flip_bind_none] at heval
        cases heval
    | some l₁ =>
      obtain ⟨S_H', hrun', hstk', hout'⟩ :=
        sub.run t l₁ vM₁ SM₁ c_halt SH₁ hnone heval hstk₁
      refine ⟨S_H', ?_, hstk', fun k' hk' => (hout' k' hk').trans (hout₁ k' hk')⟩
      rw [Function.iterate_succ_apply]
      change (flip bind H.step)^[t] (H.step ⟨some (sub.lMap l₀), sub.putVar v₀, S_H⟩) =
        some ⟨some sub.haltTarget, sub.haltVar, S_H'⟩
      rw [hstepH]
      have hcH₁_eq : (⟨lH₁, vH₁, SH₁⟩ : H.Cfg) = ⟨some (sub.lMap l₁), sub.putVar vM₁, SH₁⟩ :=
        congrArg₂ (fun a b => TM2.Cfg.mk a b SH₁) hl₁ hv₁
      rw [hcH₁_eq]
      exact hrun'

/-- Run a `Subroutine` corresponding to a `TM2OutputsInTime` witness inside a host `FinTM2`. -/
theorem Subroutine.run_outputsInTime {M H : FinTM2} (sub : Subroutine M H)
    {inp : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {m : ℕ}
    (h : TM2OutputsInTime M inp (some out) m)
    (S_H : ∀ k, List (H.Γ k))
    (hS : ∀ k, S_H (sub.kMap k) = ((initList M inp).stk k).map (sub.eΓ k)) :
    ∃ S_H' : ∀ k, List (H.Γ k),
      Nonempty (EvalsToInTime H.step
        ⟨some (sub.lMap M.main), sub.putVar M.initialState, S_H⟩
        (some ⟨some sub.haltTarget, sub.haltVar, S_H'⟩) m) ∧
      (∀ k, S_H' (sub.kMap k) = ((haltList M out).stk k).map (sub.eΓ k)) ∧
      (∀ k', (∀ k, k' ≠ sub.kMap k) → S_H' k' = S_H k') := by
  obtain ⟨S_H', heval, hstk, hout⟩ :=
    sub.run h.steps M.main M.initialState (initList M inp).stk (haltList M out) S_H rfl
      h.evals_in_steps hS
  exact ⟨S_H', ⟨⟨⟨h.steps, heval⟩, h.steps_le_m⟩⟩, hstk, hout⟩

/-! ### Reusable Stack-Loop Statements and Lemmas -/

/-- Pop all elements from `src`, apply `ofBool ∘ toBool`, and push them onto `dst` (reversing order). -/
def moveRevStmt {H : FinTM2} (src dst : H.K)
    (toBool : H.Γ src → Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB (o.map toBool))
    (.branch (fun v => (getB v).isSome)
      (.push dst (fun v => ofBool ((getB v).getD false))
        (.goto (fun _ => lLoop)))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_moveRev {H : FinTM2} (src dst : H.K) (hne : src ≠ dst)
    (toBool : H.Γ src → Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = moveRevStmt src dst toBool ofBool getB putB lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst = (xs.map (ofBool ∘ toBool)).reverse ++ S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, moveRevStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update (Function.update S src t) dst (ofBool (toBool x) :: S dst)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB (some (toBool x)), S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, moveRevStmt, TM2.stepAux, hsrc, List.head?_cons,
        Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      simp only [S₁, Function.update_of_ne hne.symm]
    have hS₁src : S₁ src = t := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih (putB (some (toBool x))) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.map_cons, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- Pop all elements from `src`, pushing copies onto both `dst₁` and `dst₂` (in reverse order). -/
def copyRevStmt {H : FinTM2} (src dst₁ dst₂ : H.K)
    (toBool : H.Γ src → Bool) (ofBool₁ : Bool → H.Γ dst₁) (ofBool₂ : Bool → H.Γ dst₂)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB (o.map toBool))
    (.branch (fun v => (getB v).isSome)
      (.push dst₁ (fun v => ofBool₁ ((getB v).getD false))
        (.push dst₂ (fun v => ofBool₂ ((getB v).getD false))
          (.goto (fun _ => lLoop))))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_copyRev {H : FinTM2} (src dst₁ dst₂ : H.K)
    (hne1 : src ≠ dst₁) (hne2 : src ≠ dst₂) (hne12 : dst₁ ≠ dst₂)
    (toBool : H.Γ src → Bool) (ofBool₁ : Bool → H.Γ dst₁) (ofBool₂ : Bool → H.Γ dst₂)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = copyRevStmt src dst₁ dst₂ toBool ofBool₁ ofBool₂ getB putB lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst₁ = (xs.map (ofBool₁ ∘ toBool)).reverse ++ S dst₁ ∧
        S' dst₂ = (xs.map (ofBool₂ ∘ toBool)).reverse ++ S dst₂ ∧
        (∀ k, k ≠ src → k ≠ dst₁ → k ≠ dst₂ → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, by simp, fun _ _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, copyRevStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update
      (Function.update (Function.update S src t) dst₁ (ofBool₁ (toBool x) :: S dst₁))
      dst₂ (ofBool₂ (toBool x) :: S dst₂)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB (some (toBool x)), S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, copyRevStmt, TM2.stepAux, hsrc, List.head?_cons,
        Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      simp only [S₁, Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
        Function.update_of_ne hne12.symm]
    have hS₁src : S₁ src = t := by
      simp [S₁, Function.update_of_ne hne2, Function.update_of_ne hne1]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst1', hdst2', hoth'⟩ := ih (putB (some (toBool x))) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_, ?_⟩
    · rw [hdst1']
      simp [S₁, Function.update_of_ne hne12, List.map_cons, List.reverse_cons, List.append_assoc]
    · rw [hdst2']
      simp [S₁, List.map_cons, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk2 hk3
      rw [hoth' k hk1 hk2 hk3]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]

/-- Pop and discard all elements from `src`. -/
def clearStkStmt {H : FinTM2} (src : H.K)
    (getB : H.σ → Bool) (putB : Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB o.isSome)
    (.branch getB
      (.goto (fun _ => lLoop))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_clearStk {H : FinTM2} (src : H.K)
    (getB : H.σ → Bool) (putB : Bool → H.σ)
    (hgp : ∀ b, getB (putB b) = b)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = clearStkStmt src getB putB lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        (∀ k, k ≠ src → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, fun _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, clearStkStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.isSome_none, hgp, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update S src t
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB true, S₁⟩ := by
      simp [FinTM2.step, TM2.step, hm, clearStkStmt, TM2.stepAux, hsrc, hgp, S₁]
      rfl
    have hS₁src : S₁ src = t := by simp [S₁]
    obtain ⟨S', ⟨heval⟩, hsrc', hoth'⟩ := ih (putB true) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_⟩
    intro k hk
    rw [hoth' k hk]
    simp [S₁, Function.update_of_ne hk]

/-! ## Section 4: Basic Operations on `List Bool` -/

lemma PolyTM.id {α : Type} (ea : α → List Bool) : PolyTM ea ea id :=
  ⟨Turing.idComputableInPolyTime ea⟩

lemma PolyTM.of_eq {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} (hfg : ∀ a, f a = g a) (hf : PolyTM ea eb f) : PolyTM ea eb g := by
  obtain ⟨m⟩ := hf
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
  rw [← hfg a]
  exact m.outputsFun a

lemma PolyTM.of_enc_eq {α β : Type} {ea ea' : α → List Bool} {eb eb' : β → List Bool}
    {f : α → β} (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b)
    (hf : PolyTM ea eb f) : PolyTM ea' eb' f := by
  obtain ⟨m⟩ := hf
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
  rw [← ha a, ← hb (f a)]
  exact m.outputsFun a

lemma PolyTM.reindex {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (h : ∀ a, ea a = eb (f a)) : PolyTM ea eb f := by
  obtain ⟨m⟩ := PolyTM.id ea
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun a => ?_⟩⟩
  rw [← h a]
  exact m.outputsFun a

/-- Helper to push a fixed list `l : List Bool` onto stack `k` in exact order in a single `TM2.Stmt`. -/
def pushListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (ofBool : Bool → Γ k)
    (q : TM2.Stmt Γ Λ σ) : List Bool → TM2.Stmt Γ Λ σ
  | [] => q
  | b :: t => pushListStmt k ofBool (.push k (fun _ => ofBool b) q) t

lemma stepAux_pushListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (ofBool : Bool → Γ k) :
    ∀ (l : List Bool) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)),
      TM2.stepAux (pushListStmt k ofBool q l) v S =
        TM2.stepAux q v (Function.update S k (l.map ofBool ++ S k))
  | [], q, v, S => by
    simp [pushListStmt]
  | b :: t, q, v, S => by
    simp only [pushListStmt]
    rw [stepAux_pushListStmt k ofBool t (.push k (fun _ => ofBool b) q) v S]
    simp only [TM2.stepAux, Function.update_idem, Function.update_self, List.map_cons,
      List.cons_append]

/-- Constant function `fun _ => b` is `PolyTM`. -/
lemma PolyTM.const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    PolyTM ea eb (fun _ => b) := by
  let tm' : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Bool
    initialState := false
    m := fun
      | false =>
        .pop () (fun _ o => o.isSome)
          (.branch _root_.id (.goto fun _ => false) (.load (fun _ => false) (.goto fun _ => true)))
      | true => pushListStmt () _root_.id .halt (eb b)
  }
  refine PolyTM.mk_bool tm' rfl rfl (Polynomial.X + Polynomial.C 2) (fun a => ?_)
  have hm : tm'.m false = clearStkStmt (H := tm') () _root_.id _root_.id false true false := rfl
  obtain ⟨S', ⟨h1⟩, hsrc', _⟩ :=
    run_clearStk (H := tm') () _root_.id _root_.id (fun _ => rfl) false true false hm
      (ea a) false (initList tm' (ea a)).stk (by simp [initList, tm'])
  have hstep2 : tm'.step ⟨some true, false, S'⟩ = some (haltList tm' (eb b)) := by
    simp only [FinTM2.step, TM2.step, tm']
    rw [stepAux_pushListStmt () _root_.id (eb b) .halt false S']
    simp only [TM2.stepAux, hsrc', List.map_id, List.append_nil, haltList]
    congr 2
  have htot := evalsToInTime_trans h1 (evalsToInTime_of_step hstep2)
  exact ⟨evalsToInTime_mono htot (by simp [Polynomial.eval_add, Polynomial.eval_X])⟩

/-- Prepending a constant bit `b : Bool` is `PolyTM`. -/
lemma PolyTM.cons (b : Bool) : PolyTM _root_.id _root_.id (fun l : List Bool => b :: l) := by
  let tm' : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Unit
    initialState := ()
    m := fun _ => .push () (fun _ => b) .halt
  }
  refine PolyTM.mk_bool tm' rfl rfl (Polynomial.C 1) (fun l => ?_)
  refine ⟨evalsToInTime_mono (evalsToInTime_of_step ?_) (by simp)⟩
  simp only [FinTM2.step, TM2.step, initList, haltList, tm', TM2.stepAux]
  congr 2

/-- `List.tail` on `List Bool` is `PolyTM`. -/
lemma PolyTM.tail : PolyTM _root_.id _root_.id (List.tail : List Bool → List Bool) := by
  let tm' : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Unit
    initialState := ()
    m := fun _ => .pop () (fun _ _ => ()) .halt
  }
  refine PolyTM.mk_bool tm' rfl rfl (Polynomial.C 1) (fun l => ?_)
  refine ⟨evalsToInTime_mono (evalsToInTime_of_step ?_) (by simp)⟩
  simp only [FinTM2.step, TM2.step, initList, haltList, tm', TM2.stepAux]
  congr 2

/-- `List.isEmpty` on `List Bool` is `PolyTM`. -/
lemma PolyTM.isNil : PolyTM _root_.id encBool (fun l : List Bool => l.isEmpty) := by
  let tm2 : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Fin 3
    main := 0
    σ := Bool
    initialState := false
    m := fun
      | 0 =>
        .peek false (fun _ o => o.isNone)
          (.push true _root_.id (.load (fun _ => false) (.goto fun _ => 1)))
      | 1 =>
        .pop false (fun _ o => o.isSome)
          (.branch _root_.id (.goto fun _ => 1) (.load (fun _ => false) (.goto fun _ => 2)))
      | 2 => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.X + Polynomial.C 3) (fun l => ?_)
  set S₁ := Function.update (initList tm2 l).stk true [l.isEmpty]
  have hstep1 : tm2.step (initList tm2 l) = some ⟨some 1, false, S₁⟩ := by
    simp only [FinTM2.step, TM2.step, initList, tm2, TM2.stepAux]
    congr 2
    funext k; cases k <;> cases l <;> simp [S₁, initList, tm2]
  have hm1 : tm2.m 1 = clearStkStmt (H := tm2) false _root_.id _root_.id 1 2 false := rfl
  have hS₁0 : S₁ false = l := by simp [S₁, initList, tm2]
  obtain ⟨S₂, ⟨h2⟩, hS₂0, hS₂oth⟩ :=
    run_clearStk (H := tm2) false _root_.id _root_.id (fun _ => rfl) 1 2 false hm1 l false S₁ hS₁0
  have hstep3 : tm2.step ⟨some 2, false, S₂⟩ = some (haltList tm2 (encBool l.isEmpty)) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList, encBool]
    congr 2
    funext k
    cases k
    · simp [hS₂0]
    · have htf : (true : tm2.K) ≠ false := by decide
      simp [hS₂oth true htf, S₁]
  have htot := evalsToInTime_step_trans hstep1
    (evalsToInTime_trans h2 (evalsToInTime_of_step hstep3))
  exact ⟨evalsToInTime_mono htot (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)⟩

/-- `List.headD d` on `List Bool` is `PolyTM`. -/
lemma PolyTM.headD (d : Bool) : PolyTM _root_.id encBool (fun l : List Bool => l.headD d) := by
  let tm2 : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Fin 3
    main := 0
    σ := Bool
    initialState := false
    m := fun
      | 0 =>
        .peek false (fun _ o => o.getD d)
          (.push true _root_.id (.load (fun _ => false) (.goto fun _ => 1)))
      | 1 =>
        .pop false (fun _ o => o.isSome)
          (.branch _root_.id (.goto fun _ => 1) (.load (fun _ => false) (.goto fun _ => 2)))
      | 2 => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.X + Polynomial.C 3) (fun l => ?_)
  set S₁ := Function.update (initList tm2 l).stk true [l.headD d]
  have hstep1 : tm2.step (initList tm2 l) = some ⟨some 1, false, S₁⟩ := by
    simp only [FinTM2.step, TM2.step, initList, tm2, TM2.stepAux]
    congr 2
    funext k; cases k <;> cases l <;> simp [S₁, initList, tm2]
  have hm1 : tm2.m 1 = clearStkStmt (H := tm2) false _root_.id _root_.id 1 2 false := rfl
  have hS₁0 : S₁ false = l := by simp [S₁, initList, tm2]
  obtain ⟨S₂, ⟨h2⟩, hS₂0, hS₂oth⟩ :=
    run_clearStk (H := tm2) false _root_.id _root_.id (fun _ => rfl) 1 2 false hm1 l false S₁ hS₁0
  have hstep3 : tm2.step ⟨some 2, false, S₂⟩ = some (haltList tm2 (encBool (l.headD d))) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList, encBool]
    congr 2
    funext k
    cases k
    · simp [hS₂0]
    · have htf : (true : tm2.K) ≠ false := by decide
      simp [hS₂oth true htf, S₁]
  have htot := evalsToInTime_step_trans hstep1
    (evalsToInTime_trans h2 (evalsToInTime_of_step hstep3))
  exact ⟨evalsToInTime_mono htot (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)⟩

/-- `List.reverse` on `List Bool` is `PolyTM`. -/
lemma PolyTM.reverse : PolyTM _root_.id _root_.id (List.reverse : List Bool → List Bool) := by
  let tm2 : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    m := fun
      | false =>
        .pop false (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push true (fun v => v.getD false) (.goto fun _ => false))
            (.load (fun _ => none) (.goto fun _ => true)))
      | true => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.X + Polynomial.C 2) (fun l => ?_)
  have hm : tm2.m false =
      moveRevStmt (H := tm2) false true _root_.id _root_.id _root_.id _root_.id false true none := rfl
  obtain ⟨S', ⟨h1⟩, h0, h1s, _⟩ :=
    run_moveRev (H := tm2) false true (by decide) _root_.id _root_.id _root_.id _root_.id
      (fun _ => rfl) false true none hm l none (initList tm2 l).stk (by simp [initList, tm2])
  have hstep2 : tm2.step ⟨some true, none, S'⟩ = some (haltList tm2 l.reverse) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList]
    congr 2
    funext k
    cases k
    · simp [h0]
    · simp [h1s, initList, tm2]
  have htot := evalsToInTime_trans h1 (evalsToInTime_of_step hstep2)
  exact ⟨evalsToInTime_mono htot (by simp [Polynomial.eval_add, Polynomial.eval_X])⟩

/-! ## Section 5: Sequential Composition (`PolyTM.comp`) -/

/-- Sequential composition of polynomial-time `TM2` computable functions. -/
theorem PolyTM.comp {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : PolyTM ea eb f) (hg : PolyTM eb ec g) :
    PolyTM ea ec (g ∘ f) := by
  obtain ⟨h₁⟩ := hf
  obtain ⟨h₂⟩ := hg
  let M₁ := h₁.tm
  let M₂ := h₂.tm
  letI : DecidableEq M₁.K := M₁.kDecidableEq
  letI : DecidableEq M₂.K := M₂.kDecidableEq
  letI : Fintype M₁.K := M₁.kFin
  letI : Fintype M₂.K := M₂.kFin
  letI : Fintype M₁.Λ := M₁.ΛFin
  letI : Fintype M₂.Λ := M₂.ΛFin
  letI : Fintype M₁.σ := M₁.σFin
  letI : Fintype M₂.σ := M₂.σFin
  letI : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  let K' := M₁.K ⊕ M₂.K ⊕ Unit
  let Γ' : K' → Type := Sum.elim M₁.Γ (Sum.elim M₂.Γ (fun _ => Bool))
  let Λ' := M₁.Λ ⊕ M₂.Λ ⊕ Fin 3
  let σ' := M₁.σ ⊕ M₂.σ ⊕ Option Bool
  let get₁ : σ' → M₁.σ := fun | Sum.inl s => s | _ => M₁.initialState
  let get₂ : σ' → M₂.σ := fun | Sum.inr (Sum.inl s) => s | _ => M₂.initialState
  let getB : σ' → Option Bool := fun | Sum.inr (Sum.inr o) => o | _ => none
  let putB : Option Bool → σ' := fun o => Sum.inr (Sum.inr o)
  let kTmp : K' := Sum.inr (Sum.inr ())
  let l0 : Λ' := Sum.inr (Sum.inr 0)
  let l1 : Λ' := Sum.inr (Sum.inr 1)
  let l2 : Λ' := Sum.inr (Sum.inr 2)
  let H : FinTM2 := {
    K := K'
    k₀ := Sum.inl M₁.k₀
    k₁ := Sum.inr (Sum.inl M₂.k₁)
    Γ := Γ'
    Λ := Λ'
    main := Sum.inl M₁.main
    σ := σ'
    initialState := Sum.inl M₁.initialState
    Γk₀Fin := M₁.Γk₀Fin
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl get₁ Sum.inl l0 (putB none)
          (M₁.m l)
      | Sum.inr (Sum.inl l) =>
        liftStmt (Γ₂ := Γ') (fun k => Sum.inr (Sum.inl k)) (fun _ => Equiv.refl _)
          (fun l => Sum.inr (Sum.inl l)) get₂ (fun s => Sum.inr (Sum.inl s))
          l2 (Sum.inl M₁.initialState) (M₂.m l)
      | Sum.inr (Sum.inr 0) =>
        .pop (Sum.inl M₁.k₁) (fun _ o => putB (o.map h₁.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => l0))
            (.load (fun _ => putB none) (.goto fun _ => l1)))
      | Sum.inr (Sum.inr 1) =>
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inr (Sum.inl M₂.k₀)) (fun v => h₂.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => l1))
            (.load (fun _ => Sum.inr (Sum.inl M₂.initialState))
              (.goto fun _ => Sum.inr (Sum.inl M₂.main))))
      | Sum.inr (Sum.inr 2) => .halt
  }
  let sub₁ : Subroutine M₁ H := {
    kMap := Sum.inl
    kMap_inj := Sum.inl_injective
    eΓ := fun _ => Equiv.refl _
    lMap := Sum.inl
    getVar := get₁
    putVar := Sum.inl
    get_put := fun _ => rfl
    haltTarget := l0
    haltVar := putB none
    m_eq := fun _ => rfl
  }
  let sub₂ : Subroutine M₂ H := {
    kMap := fun k => Sum.inr (Sum.inl k)
    kMap_inj := fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
    eΓ := fun _ => Equiv.refl _
    lMap := fun l => Sum.inr (Sum.inl l)
    getVar := get₂
    putVar := fun s => Sum.inr (Sum.inl s)
    get_put := fun _ => rfl
    haltTarget := l2
    haltVar := Sum.inl M₁.initialState
    m_eq := fun _ => rfl
  }
  let q₁ := outputLengthPoly h₁
  let timePoly := h₁.time + Polynomial.C 2 * q₁ + h₂.time.comp q₁ + Polynomial.C 3
  refine PolyTM.mk_of_nonempty H h₁.inputAlphabet h₂.outputAlphabet timePoly (fun a => ?_)
  -- Phase 1: run M₁
  have hS0 : ∀ k, (initList H (List.map h₁.inputAlphabet.invFun (ea a))).stk (sub₁.kMap k) =
      ((initList M₁ (List.map h₁.inputAlphabet.invFun (ea a))).stk k).map (sub₁.eΓ k) := by
    intro k
    simp only [initList, sub₁, H]
    by_cases hk : k = M₁.k₀
    · subst hk; simp only [dite_true]; exact (list_map_equiv_refl _).symm
    · have hne : (Sum.inl k : K') ≠ Sum.inl M₁.k₀ := fun h => hk (Sum.inl_injective h)
      simp [hk, hne]
  obtain ⟨S₁, ⟨hrun1⟩, hS₁_M1, hS₁_oth⟩ :=
    sub₁.run_outputsInTime (h₁.outputsFun a)
      (initList H (List.map h₁.inputAlphabet.invFun (ea a))).stk hS0
  -- Phase 2: moveRev M₁.k₁ → kTmp
  have hm0 : H.m l0 = moveRevStmt (H := H) (Sum.inl M₁.k₁) kTmp
      h₁.outputAlphabet _root_.id getB putB l0 l1 (putB none) := rfl
  have hS₁_k1 : S₁ (Sum.inl M₁.k₁) = List.map h₁.outputAlphabet.invFun (eb (f a)) := by
    have h := hS₁_M1 M₁.k₁
    simp only [sub₁, haltList, dite_true] at h
    exact h.trans (list_map_equiv_refl _)
  obtain ⟨S₂, ⟨hrun2⟩, hS₂_k1, hS₂_tmp, hS₂_oth⟩ :=
    run_moveRev (H := H) (Sum.inl M₁.k₁) kTmp (by simp [kTmp]) h₁.outputAlphabet _root_.id
      getB putB (fun _ => rfl) l0 l1 (putB none) hm0
      (List.map h₁.outputAlphabet.invFun (eb (f a))) (putB none) S₁ hS₁_k1
  have hS₂_tmp_eq : S₂ kTmp = (eb (f a)).reverse := by
    have htmp0 : S₁ kTmp = [] := by
      rw [hS₁_oth kTmp (fun k => by simp [sub₁, kTmp])]
      simp [initList, H, kTmp]
    rw [hS₂_tmp, htmp0, List.append_nil, List.map_map]
    have hcomp : (_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun = _root_.id := by
      funext x; simp
    change (List.map ((_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun) (eb (f a))).reverse = _
    rw [hcomp, List.map_id]
  -- Phase 3: moveRev kTmp → M₂.k₀
  have hm1 : H.m l1 = moveRevStmt (H := H) kTmp (Sum.inr (Sum.inl M₂.k₀))
      _root_.id h₂.inputAlphabet.symm getB putB l1 (Sum.inr (Sum.inl M₂.main))
      (Sum.inr (Sum.inl M₂.initialState)) := rfl
  obtain ⟨S₃, ⟨hrun3⟩, hS₃_tmp, hS₃_k0, hS₃_oth⟩ :=
    run_moveRev (H := H) kTmp (Sum.inr (Sum.inl M₂.k₀)) (by intro h; injection h with h; cases h)
      _root_.id h₂.inputAlphabet.symm getB putB (fun _ => rfl)
      l1 (Sum.inr (Sum.inl M₂.main)) (Sum.inr (Sum.inl M₂.initialState)) hm1
      (eb (f a)).reverse (putB none) S₂ hS₂_tmp_eq
  -- Phase 4: run M₂
  have hS₃_M2 : ∀ k, S₃ (sub₂.kMap k) =
      ((initList M₂ (List.map h₂.inputAlphabet.invFun (eb (f a)))).stk k).map (sub₂.eΓ k) := by
    intro k
    simp only [initList, sub₂]
    by_cases hk : k = M₂.k₀
    · subst hk
      simp only [dite_true]
      rw [hS₃_k0]
      have h0 : S₂ (Sum.inr (Sum.inl M₂.k₀)) = [] := by
        rw [hS₂_oth _ (by simp) (by intro h; injection h with h; cases h),
            hS₁_oth _ (fun _ => by simp [sub₁])]
        simp [initList, H]
      rw [h0, List.append_nil, ← List.map_reverse]
      change List.map (⇑h₂.inputAlphabet.symm ∘ _root_.id) (eb (f a)).reverse.reverse = _
      rw [List.reverse_reverse]
      exact (list_map_equiv_refl _).symm
    · simp only [hk, dite_false, List.map_nil]
      have hne1 : (Sum.inr (Sum.inl k) : K') ≠ kTmp := by intro h; injection h with h; cases h
      have hne2 : (Sum.inr (Sum.inl k) : K') ≠ Sum.inr (Sum.inl M₂.k₀) :=
        fun h => hk (Sum.inl_injective (Sum.inr_injective h))
      rw [hS₃_oth _ hne1 hne2, hS₂_oth _ (by simp) hne1,
          hS₁_oth _ (fun _ => by simp [sub₁])]
      simp [initList, H]
  obtain ⟨S₄, ⟨hrun4⟩, hS₄_M2, hS₄_oth⟩ :=
    sub₂.run_outputsInTime (h₂.outputsFun (f a)) S₃ hS₃_M2
  -- Phase 5: halt
  have hstep5 : H.step ⟨some l2, Sum.inl M₁.initialState, S₄⟩ =
      some (haltList H (List.map h₂.outputAlphabet.invFun (ec (g (f a))))) := by
    simp only [FinTM2.step, TM2.step, H, l2, TM2.stepAux, haltList]
    congr 2
    funext k
    rcases k with k₁ | (k₂ | ⟨⟩)
    · have hne : (Sum.inl k₁ : K') ≠ Sum.inr (Sum.inl M₂.k₁) := by simp
      simp only [hne, dite_false]
      rw [hS₄_oth _ (fun _ => by simp [sub₂]),
          hS₃_oth _ (by simp [kTmp]) (by simp)]
      by_cases hk : k₁ = M₁.k₁
      · subst hk; exact hS₂_k1
      · have hne1 : (Sum.inl k₁ : K') ≠ Sum.inl M₁.k₁ := fun h => hk (Sum.inl_injective h)
        rw [hS₂_oth _ hne1 (by simp [kTmp])]
        have h := hS₁_M1 k₁
        simp only [sub₁, haltList, hk, dite_false, List.map_nil] at h
        exact h
    · have hM2 := hS₄_M2 k₂
      simp only [sub₂, haltList] at hM2
      by_cases hk : k₂ = M₂.k₁
      · subst hk
        simp only [dite_true] at hM2 ⊢
        exact hM2.trans (list_map_equiv_refl _)
      · have hne : (Sum.inr (Sum.inl k₂) : K') ≠ Sum.inr (Sum.inl M₂.k₁) :=
          fun h => hk (Sum.inl_injective (Sum.inr_injective h))
        simp only [hk, hne, dite_false, List.map_nil] at hM2 ⊢
        exact hM2
    · have hne : (Sum.inr (Sum.inr ()) : K') ≠ Sum.inr (Sum.inl M₂.k₁) := by
        intro h; injection h with h; cases h
      simp only [hne, dite_false]
      rw [hS₄_oth _ (fun _ => by simp [sub₂]; intro h; cases h)]
      exact hS₃_tmp
  -- Combine all phases and bound time
  have htot := evalsToInTime_trans hrun1
    (evalsToInTime_trans hrun2
      (evalsToInTime_trans hrun3
        (evalsToInTime_trans hrun4 (evalsToInTime_of_step hstep5))))
  refine ⟨evalsToInTime_mono htot ?_⟩
  have hlen : (eb (f a)).length ≤ q₁.eval (ea a).length := output_length_le_poly h₁ a
  have h2mono : h₂.time.eval (eb (f a)).length ≤ (h₂.time.comp q₁).eval (ea a).length := by
    rw [Polynomial.eval_comp]
    exact poly_eval_mono h₂.time hlen
  change h₁.time.eval (ea a).length +
    ((List.map h₁.outputAlphabet.invFun (eb (f a))).length + 1 +
    ((eb (f a)).reverse.length + 1 + (h₂.time.eval (eb (f a)).length + 1))) ≤
    timePoly.eval (ea a).length
  simp only [List.length_map, List.length_reverse, timePoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-! ## Section 6: Self-Delimiting Pairing (`encPair`), Projections, `append_pair` & `concat` -/

/-- Self-delimiting binary pairing of two arbitrary `List Bool`s:
each bit `x` of `a` is tagged `[true, x]`, terminated by `[false]`, followed directly by `b`. -/
def encPair (a b : List Bool) : List Bool :=
  a.flatMap (fun x => [true, x]) ++ [false] ++ b

lemma encPair_length (a b : List Bool) :
    (encPair a b).length = 2 * a.length + 1 + b.length := by
  unfold encPair
  rw [List.length_append, List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

lemma left_le_encPair_length (a b : List Bool) : a.length ≤ (encPair a b).length := by
  rw [encPair_length]; omega

lemma right_le_encPair_length (a b : List Bool) : b.length ≤ (encPair a b).length := by
  rw [encPair_length]; omega

/-- Pop bits `x` from `src` and push `x` then `true` onto `dst`. When `src = a.reverse` and
`dst = false :: b`, the result on `dst` is `encPair a b`. -/
def encPairMoveStmt {H : FinTM2} (src dst : H.K)
    (toBool : H.Γ src → Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB (o.map toBool))
    (.branch (fun v => (getB v).isSome)
      (.push dst (fun v => ofBool ((getB v).getD false))
        (.push dst (fun _ => ofBool true)
          (.goto fun _ => lLoop)))
      (.load (fun _ => vNext) (.goto fun _ => lNext)))

lemma run_encPairMove {H : FinTM2} (src dst : H.K) (hne : src ≠ dst)
    (toBool : H.Γ src → Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = encPairMoveStmt src dst toBool ofBool getB putB lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst = ((xs.map toBool).reverse.flatMap fun x => [true, x]).map ofBool ++ S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, encPairMoveStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    funext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update (Function.update S src t) dst (ofBool true :: ofBool (toBool x) :: S dst)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB (some (toBool x)), S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, encPairMoveStmt, TM2.stepAux, hsrc, List.head?_cons,
        Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      simp only [S₁, Function.update_of_ne hne.symm, Function.update_self, Function.update_idem]
    have hS₁src : S₁ src = t := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih (putB (some (toBool x))) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.map_cons, List.reverse_cons, List.flatMap_append, List.map_append,
        List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- Unpack `encPair a b` on `Bool` stack `src`, pushing `a` (in reverse) onto `Bool` stack `dst`
and leaving `b` on `src`. -/
def unpackPairStmt {H : FinTM2} (src dst : H.K)
    (toBool : H.Γ src → Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB (o.map toBool))
    (.branch (fun v => getB v == some true)
      (.pop src (fun _ o => putB (o.map toBool))
        (.push dst (fun v => ofBool ((getB v).getD false))
          (.goto fun _ => lLoop)))
      (.load (fun _ => vNext) (.goto fun _ => lNext)))

lemma run_unpackPair {H : FinTM2} (src dst : H.K) (hne : src ≠ dst)
    (eSrc : H.Γ src ≃ Bool) (ofBool : Bool → H.Γ dst)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = unpackPairStmt src dst eSrc ofBool getB putB lLoop lNext vNext) :
    ∀ (a b : List Bool) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = (encPair a b).map eSrc.symm →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (a.length + 1)) ∧
        S' src = b.map eSrc.symm ∧
        S' dst = (a.map ofBool).reverse ++ S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro a
  induction a with
  | nil =>
    intro b v S hsrc
    set S₁ := Function.update S src (b.map eSrc.symm)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lNext, vNext, S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, unpackPairStmt, TM2.stepAux, hsrc, encPair,
        List.flatMap_nil, List.nil_append, List.singleton_append, List.map_cons,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, List.tail_cons, S₁]
      rfl
    refine ⟨S₁, ⟨evalsToInTime_of_step hstep⟩, by simp [S₁], ?_, ?_⟩
    · simp [S₁, Function.update_of_ne hne.symm]
    · intro k hk1 _; simp [S₁, Function.update_of_ne hk1]
  | cons x t ih =>
    intro b v S hsrc
    set S₁ := Function.update (Function.update S src ((encPair t b).map eSrc.symm)) dst
      (ofBool x :: S dst)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB (some x), S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, unpackPairStmt, TM2.stepAux, hsrc, encPair,
        List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, beq_self_eq_true,
        Bool.cond_true, List.tail_cons, Function.update_self, Function.update_idem,
        Option.getD_some]
      congr 2
      simp only [S₁, Function.update_of_ne hne.symm, encPair]
    have hS₁src : S₁ src = (encPair t b).map eSrc.symm := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih b (putB (some x)) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.map_cons, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- Discard the prefix `a` of `encPair a b` on `Bool` stack `src`, leaving `b`. -/
def unpackDiscardStmt {H : FinTM2} (src : H.K) (toBool : H.Γ src → Bool)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putB (o.map toBool))
    (.branch (fun v => getB v == some true)
      (.pop src (fun _ _ => putB none) (.goto fun _ => lLoop))
      (.load (fun _ => vNext) (.goto fun _ => lNext)))

lemma run_unpackDiscard {H : FinTM2} (src : H.K) (eSrc : H.Γ src ≃ Bool)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = unpackDiscardStmt src eSrc getB putB lLoop lNext vNext) :
    ∀ (a b : List Bool) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = (encPair a b).map eSrc.symm →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (a.length + 1)) ∧
        S' src = b.map eSrc.symm ∧
        (∀ k, k ≠ src → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro a
  induction a with
  | nil =>
    intro b v S hsrc
    set S₁ := Function.update S src (b.map eSrc.symm)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lNext, vNext, S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, unpackDiscardStmt, TM2.stepAux, hsrc, encPair,
        List.flatMap_nil, List.nil_append, List.singleton_append, List.map_cons,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, List.tail_cons, S₁]
      rfl
    refine ⟨S₁, ⟨evalsToInTime_of_step hstep⟩, by simp [S₁], fun k hk => by simp [S₁, Function.update_of_ne hk]⟩
  | cons x t ih =>
    intro b v S hsrc
    set S₁ := Function.update S src ((encPair t b).map eSrc.symm)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putB none, S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, unpackDiscardStmt, TM2.stepAux, hsrc, encPair,
        List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, beq_self_eq_true,
        Bool.cond_true, List.tail_cons, Function.update_self, Function.update_idem, S₁]
      rfl
    have hS₁src : S₁ src = (encPair t b).map eSrc.symm := by simp [S₁]
    obtain ⟨S', ⟨heval⟩, hsrc', hoth'⟩ := ih b (putB none) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', fun k hk => ?_⟩
    rw [hoth' k hk]
    simp [S₁, Function.update_of_ne hk]

/-- First projection from `encPair (eb p.1) (ec p.2)`. -/
lemma PolyTM.fst {β γ : Type} {eb : β → List Bool} {ec : γ → List Bool} :
    PolyTM (fun p : β × γ => encPair (eb p.1) (ec p.2)) eb Prod.fst := by
  let tm2 : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Fin 4
    main := 0
    σ := Option Bool
    initialState := none
    m := fun
      | 0 =>
        .pop false (fun _ o => o.map _root_.id)
          (.branch (fun v => v == some true)
            (.pop false (fun _ o => o.map _root_.id)
              (.push true (fun v => v.getD false) (.goto fun _ => 0)))
            (.load (fun _ => none) (.goto fun _ => 1)))
      | 1 =>
        .pop false (fun _ o => if o.isSome then some true else none)
          (.branch (fun v => v.isSome)
            (.goto fun _ => 1)
            (.load (fun _ => none) (.goto fun _ => 2)))
      | 2 =>
        .pop true (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push false (fun v => v.getD false) (.goto fun _ => 2))
            (.load (fun _ => none) (.goto fun _ => 3)))
      | 3 => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) (fun p => ?_)
  have hm0 : tm2.m 0 =
      unpackPairStmt (H := tm2) false true (Equiv.refl Bool) _root_.id _root_.id _root_.id 0 1 none := rfl
  obtain ⟨S₁, ⟨h1⟩, hS₁0, hS₁1, _⟩ :=
    run_unpackPair (H := tm2) false true (by decide) (Equiv.refl Bool) _root_.id _root_.id _root_.id
      (fun _ => rfl) 0 1 none hm0 (eb p.1) (ec p.2) none
      (initList tm2 (encPair (eb p.1) (ec p.2))).stk (by simp [initList, tm2])
  have hm1 : tm2.m 1 = clearStkStmt (H := tm2) false (fun v => v.isSome)
      (fun b => if b then some true else none) 1 2 none := rfl
  obtain ⟨S₂, ⟨h2⟩, hS₂0, hS₂oth⟩ :=
    run_clearStk (H := tm2) false (fun v => v.isSome) (fun b => if b then some true else none)
      (fun b => by cases b <;> rfl) 1 2 none hm1 (ec p.2) none S₁ (by simpa using hS₁0)
  have hS₂1 : S₂ true = (eb p.1).reverse := by
    have htf : (true : tm2.K) ≠ false := by decide
    rw [hS₂oth true htf, hS₁1]
    simp [initList, tm2]
  have hm2 : tm2.m 2 =
      moveRevStmt (H := tm2) true false _root_.id _root_.id _root_.id _root_.id 2 3 none := rfl
  obtain ⟨S₃, ⟨h3⟩, hS₃1, hS₃0, _⟩ :=
    run_moveRev (H := tm2) true false (by decide) _root_.id _root_.id _root_.id _root_.id
      (fun _ => rfl) 2 3 none hm2 (eb p.1).reverse none S₂ hS₂1
  have hstep4 : tm2.step ⟨some 3, none, S₃⟩ = some (haltList tm2 (eb p.1)) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList]
    congr 2
    funext k
    cases k
    · simp [hS₃0, hS₂0]
    · simp [hS₃1]
  have htot := evalsToInTime_trans h1
    (evalsToInTime_trans h2 (evalsToInTime_trans h3 (evalsToInTime_of_step hstep4)))
  refine ⟨evalsToInTime_mono htot ?_⟩
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, encPair_length]
  omega

/-- Second projection from `encPair (eb p.1) (ec p.2)`. -/
lemma PolyTM.snd {β γ : Type} {eb : β → List Bool} {ec : γ → List Bool} :
    PolyTM (fun p : β × γ => encPair (eb p.1) (ec p.2)) ec Prod.snd := by
  let tm2 : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Option Bool
    initialState := none
    m := fun
      | false =>
        .pop () (fun _ o => o.map _root_.id)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => false))
            (.load (fun _ => none) (.goto fun _ => true)))
      | true => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.X + Polynomial.C 2) (fun p => ?_)
  have hm0 : tm2.m false =
      unpackDiscardStmt (H := tm2) () (Equiv.refl Bool) _root_.id _root_.id false true none := rfl
  obtain ⟨S₁, ⟨h1⟩, hS₁0, _⟩ :=
    run_unpackDiscard (H := tm2) () (Equiv.refl Bool) _root_.id _root_.id (fun _ => rfl)
      false true none hm0 (eb p.1) (ec p.2) none
      (initList tm2 (encPair (eb p.1) (ec p.2))).stk (by simp [initList, tm2])
  have hstep2 : tm2.step ⟨some true, none, S₁⟩ = some (haltList tm2 (ec p.2)) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList]
    congr 2
    funext ⟨⟩
    simpa using hS₁0
  have htot := evalsToInTime_trans h1 (evalsToInTime_of_step hstep2)
  refine ⟨evalsToInTime_mono htot ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, encPair_length]
  omega

/-- Concatenating the two components of `encPair p.1 p.2` into `p.1 ++ p.2`. -/
lemma PolyTM.append_pair :
    PolyTM (fun p : List Bool × List Bool => encPair p.1 p.2) _root_.id (fun p => p.1 ++ p.2) := by
  let tm2 : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Fin 3
    main := 0
    σ := Option Bool
    initialState := none
    m := fun
      | 0 =>
        .pop false (fun _ o => o.map _root_.id)
          (.branch (fun v => v == some true)
            (.pop false (fun _ o => o.map _root_.id)
              (.push true (fun v => v.getD false) (.goto fun _ => 0)))
            (.load (fun _ => none) (.goto fun _ => 1)))
      | 1 =>
        .pop true (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push false (fun v => v.getD false) (.goto fun _ => 1))
            (.load (fun _ => none) (.goto fun _ => 2)))
      | 2 => .halt
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.X + Polynomial.C 3) (fun p => ?_)
  have hm0 : tm2.m 0 =
      unpackPairStmt (H := tm2) false true (Equiv.refl Bool) _root_.id _root_.id _root_.id 0 1 none := rfl
  obtain ⟨S₁, ⟨h1⟩, hS₁0, hS₁1, _⟩ :=
    run_unpackPair (H := tm2) false true (by decide) (Equiv.refl Bool) _root_.id _root_.id _root_.id
      (fun _ => rfl) 0 1 none hm0 p.1 p.2 none (initList tm2 (encPair p.1 p.2)).stk
      (by simp [initList, tm2])
  have hS₁1' : S₁ true = p.1.reverse := by
    rw [hS₁1]; simp [initList, tm2]
  have hm1 : tm2.m 1 =
      moveRevStmt (H := tm2) true false _root_.id _root_.id _root_.id _root_.id 1 2 none := rfl
  obtain ⟨S₂, ⟨h2⟩, hS₂1, hS₂0, _⟩ :=
    run_moveRev (H := tm2) true false (by decide) _root_.id _root_.id _root_.id _root_.id
      (fun _ => rfl) 1 2 none hm1 p.1.reverse none S₁ hS₁1'
  have hstep3 : tm2.step ⟨some 2, none, S₂⟩ = some (haltList tm2 (p.1 ++ p.2)) := by
    simp only [FinTM2.step, TM2.step, tm2, TM2.stepAux, haltList]
    congr 2
    funext k
    cases k
    · simp [hS₂0, hS₁0]
    · simp [hS₂1]
  have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 (evalsToInTime_of_step hstep3))
  refine ⟨evalsToInTime_mono htot ?_⟩
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    encPair_length]
  omega

/-- Self-delimiting pairing of two `PolyTM` functions `f : α → β` and `g : α → γ`. -/
theorem PolyTM.pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (hf : PolyTM ea eb f) (hg : PolyTM ea ec g) :
    PolyTM ea (fun p : β × γ => encPair (eb p.1) (ec p.2)) (fun a => (f a, g a)) := by
  obtain ⟨h₁⟩ := hf
  obtain ⟨h₂⟩ := hg
  let M₁ := h₁.tm
  let M₂ := h₂.tm
  letI : DecidableEq M₁.K := M₁.kDecidableEq
  letI : DecidableEq M₂.K := M₂.kDecidableEq
  letI : Fintype M₁.K := M₁.kFin
  letI : Fintype M₂.K := M₂.kFin
  letI : Fintype M₁.Λ := M₁.ΛFin
  letI : Fintype M₂.Λ := M₂.ΛFin
  letI : Fintype M₁.σ := M₁.σFin
  letI : Fintype M₂.σ := M₂.σFin
  let K' := M₁.K ⊕ M₂.K ⊕ Fin 3
  let Γ' : K' → Type := Sum.elim M₁.Γ (Sum.elim M₂.Γ (fun _ => Bool))
  let Λ' := M₁.Λ ⊕ M₂.Λ ⊕ Fin 9
  let σ' := M₁.σ ⊕ M₂.σ ⊕ Option Bool
  let get₁ : σ' → M₁.σ := fun | Sum.inl s => s | _ => M₁.initialState
  let get₂ : σ' → M₂.σ := fun | Sum.inr (Sum.inl s) => s | _ => M₂.initialState
  let getB : σ' → Option Bool := fun | Sum.inr (Sum.inr o) => o | _ => none
  let putB : Option Bool → σ' := fun o => Sum.inr (Sum.inr o)
  let k0 : K' := Sum.inr (Sum.inr 0)
  let k1 : K' := Sum.inr (Sum.inr 1)
  let k2 : K' := Sum.inr (Sum.inr 2)
  let lk (i : Fin 9) : Λ' := Sum.inr (Sum.inr i)
  let H : FinTM2 := {
    K := K'
    k₀ := k0
    k₁ := k0
    Γ := Γ'
    Λ := Λ'
    main := lk 0
    σ := σ'
    initialState := putB none
    Γk₀Fin := Bool.fintype
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl get₁ Sum.inl (lk 2) (putB none)
          (M₁.m l)
      | Sum.inr (Sum.inl l) =>
        liftStmt (Γ₂ := Γ') (fun k => Sum.inr (Sum.inl k)) (fun _ => Equiv.refl _)
          (fun l => Sum.inr (Sum.inl l)) get₂ (fun s => Sum.inr (Sum.inl s)) (lk 4) (putB none)
          (M₂.m l)
      | Sum.inr (Sum.inr 0) =>
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false)
              (.push k2 (fun v => (getB v).getD false) (.goto fun _ => lk 0)))
            (.load (fun _ => putB none) (.goto fun _ => lk 1)))
      | Sum.inr (Sum.inr 1) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inl M₁.k₀) (fun v => h₁.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => lk 1))
            (.load (fun _ => Sum.inl M₁.initialState) (.goto fun _ => Sum.inl M₁.main)))
      | Sum.inr (Sum.inr 2) =>
        .pop (Sum.inl M₁.k₁) (fun _ o => putB (o.map h₁.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false) (.goto fun _ => lk 2))
            (.load (fun _ => putB none) (.goto fun _ => lk 3)))
      | Sum.inr (Sum.inr 3) =>
        .pop k2 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inr (Sum.inl M₂.k₀)) (fun v => h₂.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => lk 3))
            (.load (fun _ => Sum.inr (Sum.inl M₂.initialState))
              (.goto fun _ => Sum.inr (Sum.inl M₂.main))))
      | Sum.inr (Sum.inr 4) =>
        .pop (Sum.inr (Sum.inl M₂.k₁)) (fun _ o => putB (o.map h₂.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push k2 (fun v => (getB v).getD false) (.goto fun _ => lk 4))
            (.load (fun _ => putB none) (.goto fun _ => lk 5)))
      | Sum.inr (Sum.inr 5) =>
        .pop k2 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k0 (fun v => (getB v).getD false) (.goto fun _ => lk 5))
            (.load (fun _ => putB none) (.goto fun _ => lk 6)))
      | Sum.inr (Sum.inr 6) =>
        .push k0 (fun _ => false) (.goto fun _ => lk 7)
      | Sum.inr (Sum.inr 7) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k0 (fun v => (getB v).getD false)
              (.push k0 (fun _ => true) (.goto fun _ => lk 7)))
            (.load (fun _ => putB none) (.goto fun _ => lk 8)))
      | Sum.inr (Sum.inr 8) => .halt
  }
  let sub₁ : Subroutine M₁ H := {
    kMap := Sum.inl, kMap_inj := Sum.inl_injective, eΓ := fun _ => Equiv.refl _,
    lMap := Sum.inl, getVar := get₁, putVar := Sum.inl, get_put := fun _ => rfl,
    haltTarget := lk 2, haltVar := putB none, m_eq := fun _ => rfl
  }
  let sub₂ : Subroutine M₂ H := {
    kMap := fun k => Sum.inr (Sum.inl k),
    kMap_inj := fun _ _ h => Sum.inl_injective (Sum.inr_injective h),
    eΓ := fun _ => Equiv.refl _, lMap := fun l => Sum.inr (Sum.inl l),
    getVar := get₂, putVar := fun s => Sum.inr (Sum.inl s), get_put := fun _ => rfl,
    haltTarget := lk 4, haltVar := putB none, m_eq := fun _ => rfl
  }
  let q₁ := outputLengthPoly h₁
  let q₂ := outputLengthPoly h₂
  let timePoly := Polynomial.C 3 * Polynomial.X + h₁.time + h₂.time +
    Polynomial.C 2 * q₁ + Polynomial.C 2 * q₂ + Polynomial.C 9
  refine PolyTM.mk_bool H rfl rfl timePoly (fun a => ?_)
  have hne01 : k0 ≠ k1 := by intro h; injection h with h; injection h with h; exact absurd h (by decide)
  have hne02 : k0 ≠ k2 := by intro h; injection h with h; injection h with h; exact absurd h (by decide)
  have hne12 : k1 ≠ k2 := by intro h; injection h with h; injection h with h; exact absurd h (by decide)
  -- Step 0: copyRev k0 → k1, k2
  have hm0 : H.m (lk 0) = copyRevStmt (H := H) k0 k1 k2 _root_.id _root_.id _root_.id
      getB putB (lk 0) (lk 1) (putB none) := rfl
  obtain ⟨S₁, ⟨h0⟩, hS₁_0, hS₁_1, hS₁_2, hS₁_oth⟩ :=
    run_copyRev (H := H) k0 k1 k2 hne01 hne02 hne12
      _root_.id _root_.id _root_.id getB putB (fun _ => rfl) (lk 0) (lk 1) (putB none) hm0
      (ea a) (putB none) (initList H (ea a)).stk (by simp [initList, H, k0])
  have hS₁_1eq : S₁ k1 = (ea a).reverse := by
    rw [hS₁_1]
    have hinit1 : (initList H (ea a)).stk k1 = [] := by simp [initList, H, hne01.symm]
    rw [hinit1]
    change (List.map _root_.id (ea a)).reverse ++ ([] : List Bool) = (ea a).reverse
    simp
  have hS₁_2eq : S₁ k2 = (ea a).reverse := by
    rw [hS₁_2]
    have hinit2 : (initList H (ea a)).stk k2 = [] := by simp [initList, H, hne02.symm]
    rw [hinit2]
    change (List.map _root_.id (ea a)).reverse ++ ([] : List Bool) = (ea a).reverse
    simp
  -- Step 1: moveRev k1 → M₁.k₀
  have hm1 : H.m (lk 1) = moveRevStmt (H := H) k1 (Sum.inl M₁.k₀)
      _root_.id h₁.inputAlphabet.symm getB putB (lk 1) (Sum.inl M₁.main)
      (Sum.inl M₁.initialState) := rfl
  obtain ⟨S₂, ⟨h1r⟩, hS₂_1, hS₂_M1k0, hS₂_oth⟩ :=
    run_moveRev (H := H) k1 (Sum.inl M₁.k₀) (by simp [k1]) _root_.id h₁.inputAlphabet.symm
      getB putB (fun _ => rfl) (lk 1) (Sum.inl M₁.main) (Sum.inl M₁.initialState) hm1
      (ea a).reverse (putB none) S₁ hS₁_1eq
  -- Step 2: run M₁
  have hS₂_M1 : ∀ k, S₂ (sub₁.kMap k) =
      ((initList M₁ (List.map h₁.inputAlphabet.invFun (ea a))).stk k).map (sub₁.eΓ k) := by
    intro k
    simp only [initList, sub₁]
    by_cases hk : k = M₁.k₀
    · subst hk
      simp only [dite_true]
      rw [hS₂_M1k0, hS₁_oth _ (by simp [k0]) (by simp [k1]) (by simp [k2])]
      simp only [initList, H, k0]
      have hne : (Sum.inl M₁.k₀ : K') ≠ Sum.inr (Sum.inr 0) := by simp
      simp only [hne, dite_false, List.append_nil, ← List.map_reverse]
      change List.map (⇑h₁.inputAlphabet.symm ∘ _root_.id) (ea a).reverse.reverse = _
      rw [List.reverse_reverse]
      exact (list_map_equiv_refl _).symm
    · simp only [hk, dite_false, List.map_nil]
      have hne : (Sum.inl k : K') ≠ Sum.inl M₁.k₀ := fun h => hk (Sum.inl_injective h)
      rw [hS₂_oth _ (by simp [k1]) hne,
          hS₁_oth _ (by simp [k0]) (by simp [k1]) (by simp [k2])]
      simp [initList, H, k0]
  obtain ⟨S₃, ⟨h2r⟩, hS₃_M1, hS₃_oth⟩ :=
    sub₁.run_outputsInTime (h₁.outputsFun a) S₂ hS₂_M1
  -- Step 3: moveRev M₁.k₁ → k1
  have hm2 : H.m (lk 2) = moveRevStmt (H := H) (Sum.inl M₁.k₁) k1
      h₁.outputAlphabet _root_.id getB putB (lk 2) (lk 3) (putB none) := rfl
  have hS₃_M1k1 : S₃ (Sum.inl M₁.k₁) = List.map h₁.outputAlphabet.invFun (eb (f a)) := by
    have h := hS₃_M1 M₁.k₁
    simp only [sub₁, haltList, dite_true] at h
    exact h.trans (list_map_equiv_refl _)
  obtain ⟨S₄, ⟨h3r⟩, hS₄_M1k1, hS₄_1, hS₄_oth⟩ :=
    run_moveRev (H := H) (Sum.inl M₁.k₁) k1 (by simp [k1]) h₁.outputAlphabet _root_.id
      getB putB (fun _ => rfl) (lk 2) (lk 3) (putB none) hm2
      (List.map h₁.outputAlphabet.invFun (eb (f a))) (putB none) S₃ hS₃_M1k1
  have hS₄_1eq : S₄ k1 = (eb (f a)).reverse := by
    rw [hS₄_1, hS₃_oth k1 (fun _ => by simp [sub₁, k1]), hS₂_1, List.append_nil, List.map_map]
    have hcomp : (_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun = _root_.id := by
      funext x; simp
    change (List.map ((_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun) (eb (f a))).reverse = _
    rw [hcomp, List.map_id]
  have hS₄_2eq : S₄ k2 = (ea a).reverse := by
    rw [hS₄_oth k2 (by simp [k2]) hne12.symm,
        hS₃_oth k2 (fun _ => by simp [sub₁, k2]),
        hS₂_oth k2 hne12.symm (by simp [k2]), hS₁_2eq]
  -- Step 4: moveRev k2 → M₂.k₀
  have hm3 : H.m (lk 3) = moveRevStmt (H := H) k2 (Sum.inr (Sum.inl M₂.k₀))
      _root_.id h₂.inputAlphabet.symm getB putB (lk 3) (Sum.inr (Sum.inl M₂.main))
      (Sum.inr (Sum.inl M₂.initialState)) := rfl
  obtain ⟨S₅, ⟨h4r⟩, hS₅_2, hS₅_M2k0, hS₅_oth⟩ :=
    run_moveRev (H := H) k2 (Sum.inr (Sum.inl M₂.k₀)) (by intro h; injection h with h; cases h)
      _root_.id h₂.inputAlphabet.symm getB putB (fun _ => rfl)
      (lk 3) (Sum.inr (Sum.inl M₂.main)) (Sum.inr (Sum.inl M₂.initialState)) hm3
      (ea a).reverse (putB none) S₄ hS₄_2eq
  -- Step 5: run M₂
  have hS₅_M2 : ∀ k, S₅ (sub₂.kMap k) =
      ((initList M₂ (List.map h₂.inputAlphabet.invFun (ea a))).stk k).map (sub₂.eΓ k) := by
    intro k
    simp only [initList, sub₂]
    by_cases hk : k = M₂.k₀
    · subst hk
      simp only [dite_true]
      rw [hS₅_M2k0, hS₄_oth _ (by simp) (by intro h; injection h with h; cases h),
          hS₃_oth _ (fun _ => by simp [sub₁]),
          hS₂_oth _ (by intro h; injection h with h; cases h) (by simp),
          hS₁_oth _ (by intro h; injection h with h; cases h)
            (by intro h; injection h with h; cases h)
            (by intro h; injection h with h; cases h)]
      simp only [initList, H, k0]
      have hne : (Sum.inr (Sum.inl M₂.k₀) : K') ≠ Sum.inr (Sum.inr 0) := by
        intro h; injection h with h; cases h
      simp only [hne, dite_false, List.append_nil, ← List.map_reverse]
      change List.map (⇑h₂.inputAlphabet.symm ∘ _root_.id) (ea a).reverse.reverse = _
      rw [List.reverse_reverse]
      exact (list_map_equiv_refl _).symm
    · simp only [hk, dite_false, List.map_nil]
      have hne : (Sum.inr (Sum.inl k) : K') ≠ Sum.inr (Sum.inl M₂.k₀) :=
        fun h => hk (Sum.inl_injective (Sum.inr_injective h))
      rw [hS₅_oth _ (by intro h; injection h with h; cases h) hne,
          hS₄_oth _ (by simp) (by intro h; injection h with h; cases h),
          hS₃_oth _ (fun _ => by simp [sub₁]),
          hS₂_oth _ (by intro h; injection h with h; cases h) (by simp),
          hS₁_oth _ (by intro h; injection h with h; cases h)
            (by intro h; injection h with h; cases h)
            (by intro h; injection h with h; cases h)]
      simp only [initList, H, k0]
      have hne0 : (Sum.inr (Sum.inl k) : K') ≠ Sum.inr (Sum.inr 0) := by
        intro h; injection h with h; cases h
      simp [hne0]
  obtain ⟨S₆, ⟨h5r⟩, hS₆_M2, hS₆_oth⟩ :=
    sub₂.run_outputsInTime (h₂.outputsFun a) S₅ hS₅_M2
  -- Step 6: moveRev M₂.k₁ → k2
  have hm4 : H.m (lk 4) = moveRevStmt (H := H) (Sum.inr (Sum.inl M₂.k₁)) k2
      h₂.outputAlphabet _root_.id getB putB (lk 4) (lk 5) (putB none) := rfl
  have hS₆_M2k1 : S₆ (Sum.inr (Sum.inl M₂.k₁)) = List.map h₂.outputAlphabet.invFun (ec (g a)) := by
    have h := hS₆_M2 M₂.k₁
    simp only [sub₂, haltList, dite_true] at h
    exact h.trans (list_map_equiv_refl _)
  obtain ⟨S₇, ⟨h6r⟩, hS₇_M2k1, hS₇_2, hS₇_oth⟩ :=
    run_moveRev (H := H) (Sum.inr (Sum.inl M₂.k₁)) k2 (by intro h; injection h with h; cases h)
      h₂.outputAlphabet _root_.id getB putB (fun _ => rfl) (lk 4) (lk 5) (putB none) hm4
      (List.map h₂.outputAlphabet.invFun (ec (g a))) (putB none) S₆ hS₆_M2k1
  have hS₇_2eq : S₇ k2 = (ec (g a)).reverse := by
    rw [hS₇_2, hS₆_oth k2 (fun _ => by intro h; injection h with h; cases h), hS₅_2,
      List.append_nil, List.map_map]
    have hcomp : (_root_.id ∘ ⇑h₂.outputAlphabet) ∘ h₂.outputAlphabet.invFun = _root_.id := by
      funext x; simp
    change (List.map ((_root_.id ∘ ⇑h₂.outputAlphabet) ∘ h₂.outputAlphabet.invFun) (ec (g a))).reverse = _
    rw [hcomp, List.map_id]
  -- Step 7: moveRev k2 → k0
  have hm5 : H.m (lk 5) = moveRevStmt (H := H) k2 k0
      _root_.id _root_.id getB putB (lk 5) (lk 6) (putB none) := rfl
  obtain ⟨S₈, ⟨h7r⟩, hS₈_2, hS₈_0, hS₈_oth⟩ :=
    run_moveRev (H := H) k2 k0 hne02.symm _root_.id _root_.id getB putB (fun _ => rfl)
      (lk 5) (lk 6) (putB none) hm5 (ec (g a)).reverse (putB none) S₇ hS₇_2eq
  have hS₈_0eq : S₈ k0 = ec (g a) := by
    rw [hS₈_0, hS₇_oth k0 (by intro h; injection h with h; cases h) hne02,
        hS₆_oth k0 (fun _ => by intro h; injection h with h; cases h),
        hS₅_oth k0 hne02 (by intro h; injection h with h; cases h),
        hS₄_oth k0 (by simp [k0]) hne01,
        hS₃_oth k0 (fun _ => by simp [sub₁, k0]),
        hS₂_oth k0 hne01 (by simp [k0]), hS₁_0]
    change (List.map _root_.id (ec (g a)).reverse).reverse ++ ([] : List Bool) = ec (g a)
    simp
  -- Step 8: push false onto k0
  set S₉ := Function.update S₈ k0 (false :: S₈ k0)
  have hstep8 : H.step ⟨some (lk 6), putB none, S₈⟩ = some ⟨some (lk 7), putB none, S₉⟩ := by
    simp [FinTM2.step, TM2.step, H, lk, TM2.stepAux, S₉]
    rfl
  -- Step 9: encPairMove k1 → k0
  have hS₉_1eq : S₉ k1 = (eb (f a)).reverse := by
    simp only [S₉, Function.update_of_ne hne01.symm]
    rw [hS₈_oth k1 hne12 hne01.symm,
        hS₇_oth k1 (by intro h; injection h with h; cases h) hne12,
        hS₆_oth k1 (fun _ => by intro h; injection h with h; cases h),
        hS₅_oth k1 hne12 (by intro h; injection h with h; cases h), hS₄_1eq]
  have hm7 : H.m (lk 7) = encPairMoveStmt (H := H) k1 k0
      _root_.id _root_.id getB putB (lk 7) (lk 8) (putB none) := rfl
  obtain ⟨S₁₀, ⟨h9r⟩, hS₁₀_1, hS₁₀_0, hS₁₀_oth⟩ :=
    run_encPairMove (H := H) k1 k0 hne01.symm _root_.id _root_.id getB putB (fun _ => rfl)
      (lk 7) (lk 8) (putB none) hm7 (eb (f a)).reverse (putB none) S₉ hS₉_1eq
  -- Step 10: halt
  have hstep10 : H.step ⟨some (lk 8), putB none, S₁₀⟩ =
      some (haltList H (encPair (eb (f a)) (ec (g a)))) := by
    simp only [FinTM2.step, TM2.step, H, lk, TM2.stepAux, haltList]
    congr 2
    funext k
    rcases k with km1 | (km2 | i)
    · have hne : (Sum.inl km1 : K') ≠ k0 := by simp [k0]
      simp only [hne, dite_false]
      rw [hS₁₀_oth _ (by simp [k1]) hne]
      simp only [S₉, Function.update_of_ne hne]
      rw [hS₈_oth _ (by simp [k2]) hne,
          hS₇_oth _ (by simp) (by simp [k2]),
          hS₆_oth _ (fun _ => by simp [sub₂]),
          hS₅_oth _ (by simp [k2]) (by simp)]
      by_cases hk : km1 = M₁.k₁
      · subst hk; exact hS₄_M1k1
      · have hne1 : (Sum.inl km1 : K') ≠ Sum.inl M₁.k₁ := fun h => hk (Sum.inl_injective h)
        rw [hS₄_oth _ hne1 (by simp [k1])]
        simpa [sub₁, haltList, hk] using hS₃_M1 km1
    · have hne : (Sum.inr (Sum.inl km2) : K') ≠ k0 := by intro h; injection h with h; cases h
      simp only [hne, dite_false]
      rw [hS₁₀_oth _ (by intro h; injection h with h; cases h) hne]
      simp only [S₉, Function.update_of_ne hne]
      rw [hS₈_oth _ (by intro h; injection h with h; cases h) hne]
      by_cases hk : km2 = M₂.k₁
      · subst hk; exact hS₇_M2k1
      · have hne2 : (Sum.inr (Sum.inl km2) : K') ≠ Sum.inr (Sum.inl M₂.k₁) :=
          fun h => hk (Sum.inl_injective (Sum.inr_injective h))
        rw [hS₇_oth _ hne2 (by intro h; injection h with h; cases h)]
        simpa [sub₂, haltList, hk] using hS₆_M2 km2
    · match i with
      | 0 =>
        simp only [k0, dite_true]
        have hS₉_0 : S₉ k0 = false :: ec (g a) := by simp [S₉, hS₈_0eq]; rfl
        rw [hS₁₀_0, hS₉_0]
        change List.map _root_.id
            ((List.map _root_.id (eb (f a)).reverse).reverse.flatMap fun x => [true, x]) ++
            (false :: ec (g a)) = encPair (eb (f a)) (ec (g a))
        simp [encPair]
      | 1 =>
        change S₁₀ k1 = if h : k1 = k0 then _ else []
        simp only [hne01.symm, dite_false]
        exact hS₁₀_1
      | 2 =>
        change S₁₀ k2 = if h : k2 = k0 then _ else []
        simp only [hne02.symm, dite_false]
        rw [hS₁₀_oth _ hne12.symm hne02.symm]
        simp only [S₉, Function.update_of_ne hne02.symm]
        exact hS₈_2
  -- Combine all phases and bound time
  have htot := evalsToInTime_trans h0
    (evalsToInTime_trans h1r
      (evalsToInTime_trans h2r
        (evalsToInTime_trans h3r
          (evalsToInTime_trans h4r
            (evalsToInTime_trans h5r
              (evalsToInTime_trans h6r
                (evalsToInTime_trans h7r
                  (evalsToInTime_step_trans hstep8
                    (evalsToInTime_trans h9r (evalsToInTime_of_step hstep10))))))))))
  refine ⟨evalsToInTime_mono htot ?_⟩
  have hlen1 : (eb (f a)).length ≤ q₁.eval (ea a).length := output_length_le_poly h₁ a
  have hlen2 : (ec (g a)).length ≤ q₂.eval (ea a).length := output_length_le_poly h₂ a
  change ((ea a).length + 1) + ((ea a).reverse.length + 1 + (h₁.time.eval (ea a).length +
    ((List.map h₁.outputAlphabet.invFun (eb (f a))).length + 1 + ((ea a).reverse.length + 1 +
    (h₂.time.eval (ea a).length + ((List.map h₂.outputAlphabet.invFun (ec (g a))).length + 1 +
    ((ec (g a)).reverse.length + 1 + ((eb (f a)).reverse.length + 1 + 1 + 1)))))))) ≤
    timePoly.eval (ea a).length
  simp only [List.length_map, List.length_reverse, timePoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Concatenating the encodings of two `PolyTM` functions `f` and `g`. -/
lemma PolyTM.concat {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (hf : PolyTM ea eb f) (hg : PolyTM ea ec g) :
    PolyTM ea (fun p : β × γ => eb p.1 ++ ec p.2) (fun a => (f a, g a)) := by
  have h1 : PolyTM ea (fun p : List Bool × List Bool => encPair p.1 p.2) (fun a => (eb (f a), ec (g a))) := by
    have hp := PolyTM.pair hf hg
    obtain ⟨m⟩ := hp
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  have h2 := PolyTM.comp h1 PolyTM.append_pair
  obtain ⟨m⟩ := h2
  exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩

/-! ## Section 7: Conditional (`PolyTM.ite_subtype` & `PolyTM.ite`) -/

/-- Conditional branching `if c a then f a else g a` where `f` only needs to be computable on
`{a // c a = true}` and `g` only needs to be computable on `{a // c a = false}`. -/
theorem PolyTM.ite_subtype {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : PolyTM ea encBool c)
    (hf : PolyTM (fun x : {a : α // c a = true} => ea x.1) eb (fun x => f x.1))
    (hg : PolyTM (fun x : {a : α // c a = false} => ea x.1) eb (fun x => g x.1)) :
    PolyTM ea eb (fun a => if c a then f a else g a) := by
  obtain ⟨h₁⟩ := hf
  obtain ⟨h₂⟩ := hg
  let M₁ := h₁.tm
  let M₂ := h₂.tm
  letI : DecidableEq M₁.K := M₁.kDecidableEq
  letI : DecidableEq M₂.K := M₂.kDecidableEq
  letI : Fintype M₁.K := M₁.kFin
  letI : Fintype M₂.K := M₂.kFin
  letI : Fintype M₁.Λ := M₁.ΛFin
  letI : Fintype M₂.Λ := M₂.ΛFin
  letI : Fintype M₁.σ := M₁.σFin
  letI : Fintype M₂.σ := M₂.σFin
  let K' := M₁.K ⊕ M₂.K ⊕ Fin 2
  let Γ' : K' → Type := Sum.elim M₁.Γ (Sum.elim M₂.Γ (fun _ => Bool))
  let Λ' := M₁.Λ ⊕ M₂.Λ ⊕ Fin 10
  let σ' := M₁.σ ⊕ M₂.σ ⊕ Option Bool
  let get₁ : σ' → M₁.σ := fun | Sum.inl s => s | _ => M₁.initialState
  let get₂ : σ' → M₂.σ := fun | Sum.inr (Sum.inl s) => s | _ => M₂.initialState
  let getB : σ' → Option Bool := fun | Sum.inr (Sum.inr o) => o | _ => none
  let putB : Option Bool → σ' := fun o => Sum.inr (Sum.inr o)
  let k0 : K' := Sum.inr (Sum.inr 0)
  let k1 : K' := Sum.inr (Sum.inr 1)
  let lk (i : Fin 10) : Λ' := Sum.inr (Sum.inr i)
  let H : FinTM2 := {
    K := K'
    k₀ := k0
    k₁ := k0
    Γ := Γ'
    Λ := Λ'
    main := lk 0
    σ := σ'
    initialState := putB none
    Γk₀Fin := Bool.fintype
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl get₁ Sum.inl (lk 3) (putB none)
          (M₁.m l)
      | Sum.inr (Sum.inl l) =>
        liftStmt (Γ₂ := Γ') (fun k => Sum.inr (Sum.inl k)) (fun _ => Equiv.refl _)
          (fun l => Sum.inr (Sum.inl l)) get₂ (fun s => Sum.inr (Sum.inl s)) (lk 7) (putB none)
          (M₂.m l)
      | Sum.inr (Sum.inr 0) =>
        .pop k0 (fun _ _ => putB none)
          (.pop k0 (fun _ o => putB o)
            (.pop k0 (fun v _ => v)
              (.branch (fun v => (getB v).getD false)
                (.load (fun _ => putB none) (.goto fun _ => lk 1))
                (.load (fun _ => putB none) (.goto fun _ => lk 5)))))
      | Sum.inr (Sum.inr 1) =>
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false) (.goto fun _ => lk 1))
            (.load (fun _ => putB none) (.goto fun _ => lk 2)))
      | Sum.inr (Sum.inr 2) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inl M₁.k₀) (fun v => h₁.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => lk 2))
            (.load (fun _ => Sum.inl M₁.initialState) (.goto fun _ => Sum.inl M₁.main)))
      | Sum.inr (Sum.inr 3) =>
        .pop (Sum.inl M₁.k₁) (fun _ o => putB (o.map h₁.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false) (.goto fun _ => lk 3))
            (.load (fun _ => putB none) (.goto fun _ => lk 4)))
      | Sum.inr (Sum.inr 4) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k0 (fun v => (getB v).getD false) (.goto fun _ => lk 4))
            (.load (fun _ => putB none) (.goto fun _ => lk 9)))
      | Sum.inr (Sum.inr 5) =>
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false) (.goto fun _ => lk 5))
            (.load (fun _ => putB none) (.goto fun _ => lk 6)))
      | Sum.inr (Sum.inr 6) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inr (Sum.inl M₂.k₀)) (fun v => h₂.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => lk 6))
            (.load (fun _ => Sum.inr (Sum.inl M₂.initialState))
              (.goto fun _ => Sum.inr (Sum.inl M₂.main))))
      | Sum.inr (Sum.inr 7) =>
        .pop (Sum.inr (Sum.inl M₂.k₁)) (fun _ o => putB (o.map h₂.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push k1 (fun v => (getB v).getD false) (.goto fun _ => lk 7))
            (.load (fun _ => putB none) (.goto fun _ => lk 8)))
      | Sum.inr (Sum.inr 8) =>
        .pop k1 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k0 (fun v => (getB v).getD false) (.goto fun _ => lk 8))
            (.load (fun _ => putB none) (.goto fun _ => lk 9)))
      | Sum.inr (Sum.inr 9) => .halt
  }
  let sub₁ : Subroutine M₁ H := {
    kMap := Sum.inl, kMap_inj := Sum.inl_injective, eΓ := fun _ => Equiv.refl _,
    lMap := Sum.inl, getVar := get₁, putVar := Sum.inl, get_put := fun _ => rfl,
    haltTarget := lk 3, haltVar := putB none, m_eq := fun _ => rfl
  }
  let sub₂ : Subroutine M₂ H := {
    kMap := fun k => Sum.inr (Sum.inl k),
    kMap_inj := fun _ _ h => Sum.inl_injective (Sum.inr_injective h),
    eΓ := fun _ => Equiv.refl _, lMap := fun l => Sum.inr (Sum.inl l),
    getVar := get₂, putVar := fun s => Sum.inr (Sum.inl s), get_put := fun _ => rfl,
    haltTarget := lk 7, haltVar := putB none, m_eq := fun _ => rfl
  }
  let q₁ := outputLengthPoly h₁
  let q₂ := outputLengthPoly h₂
  let timePoly := Polynomial.C 2 * Polynomial.X + h₁.time + h₂.time +
    Polynomial.C 2 * q₁ + Polynomial.C 2 * q₂ + Polynomial.C 7
  have hAux : PolyTM (fun a : α => encPair (encBool (c a)) (ea a)) eb
      (fun a => if c a then f a else g a) := by
    refine PolyTM.mk_bool H rfl rfl timePoly (fun a => ?_)
    have hne01 : k0 ≠ k1 := by intro h; injection h with h; injection h with h; exact absurd h (by decide)
    set S₀ := Function.update (initList H (encPair (encBool (c a)) (ea a))).stk k0 (ea a)
    have hS₀_0 : S₀ k0 = ea a := by simp [S₀]
    have hS₀_oth : ∀ k, k ≠ k0 → S₀ k = [] := by
      intro k hk; simp [S₀, initList, H, hk]
    have hlen_le : (ea a).length ≤ (encPair (encBool (c a)) (ea a)).length :=
      right_le_encPair_length (encBool (c a)) (ea a)
    cases hca : c a with
    | true =>
      have hstep0 : H.step (initList H (encPair (encBool (c a)) (ea a))) =
          some ⟨some (lk 1), putB none, S₀⟩ := by
        simp only [FinTM2.step, TM2.step, initList, H, lk, TM2.stepAux, hca, encPair, encBool,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, dite_true, Function.update_self, Function.update_idem, getB, putB, S₀]
        rfl
      have hm1 : H.m (lk 1) = moveRevStmt (H := H) k0 k1 _root_.id _root_.id
          getB putB (lk 1) (lk 2) (putB none) := rfl
      obtain ⟨S₁, ⟨h1r⟩, hS₁_0, hS₁_1, hS₁_oth⟩ :=
        run_moveRev (H := H) k0 k1 hne01 _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 1) (lk 2) (putB none) hm1 (ea a) (putB none) S₀ hS₀_0
      have hS₁_1eq : S₁ k1 = (ea a).reverse := by
        rw [hS₁_1, hS₀_oth k1 hne01.symm]
        change (List.map _root_.id (ea a)).reverse ++ ([] : List Bool) = (ea a).reverse
        simp
      have hm2 : H.m (lk 2) = moveRevStmt (H := H) k1 (Sum.inl M₁.k₀)
          _root_.id h₁.inputAlphabet.symm getB putB (lk 2) (Sum.inl M₁.main)
          (Sum.inl M₁.initialState) := rfl
      obtain ⟨S₂, ⟨h2r⟩, hS₂_1, hS₂_M1k0, hS₂_oth⟩ :=
        run_moveRev (H := H) k1 (Sum.inl M₁.k₀) (by simp [k1]) _root_.id h₁.inputAlphabet.symm
          getB putB (fun _ => rfl) (lk 2) (Sum.inl M₁.main) (Sum.inl M₁.initialState) hm2
          (ea a).reverse (putB none) S₁ hS₁_1eq
      have hS₂_M1 : ∀ k, S₂ (sub₁.kMap k) =
          ((initList M₁ (List.map h₁.inputAlphabet.invFun (ea a))).stk k).map (sub₁.eΓ k) := by
        intro k
        simp only [initList, sub₁]
        by_cases hk : k = M₁.k₀
        · subst hk
          simp only [dite_true]
          rw [hS₂_M1k0, hS₁_oth _ (by simp [k0]) (by simp [k1]), hS₀_oth _ (by simp [k0]),
            List.append_nil, ← List.map_reverse]
          change List.map (⇑h₁.inputAlphabet.symm ∘ _root_.id) (ea a).reverse.reverse = _
          rw [List.reverse_reverse]
          exact (list_map_equiv_refl _).symm
        · simp only [hk, dite_false, List.map_nil]
          have hne : (Sum.inl k : K') ≠ Sum.inl M₁.k₀ := fun h => hk (Sum.inl_injective h)
          rw [hS₂_oth _ (by simp [k1]) hne, hS₁_oth _ (by simp [k0]) (by simp [k1]),
            hS₀_oth _ (by simp [k0])]
      obtain ⟨S₃, ⟨h3r⟩, hS₃_M1, hS₃_oth⟩ :=
        sub₁.run_outputsInTime (h₁.outputsFun ⟨a, hca⟩) S₂ hS₂_M1
      have hm3 : H.m (lk 3) = moveRevStmt (H := H) (Sum.inl M₁.k₁) k1
          h₁.outputAlphabet _root_.id getB putB (lk 3) (lk 4) (putB none) := rfl
      have hS₃_M1k1 : S₃ (Sum.inl M₁.k₁) = List.map h₁.outputAlphabet.invFun (eb (f a)) := by
        have h := hS₃_M1 M₁.k₁
        simp only [sub₁, haltList, dite_true] at h
        exact h.trans (list_map_equiv_refl _)
      obtain ⟨S₄, ⟨h4r⟩, hS₄_M1k1, hS₄_1, hS₄_oth⟩ :=
        run_moveRev (H := H) (Sum.inl M₁.k₁) k1 (by simp [k1]) h₁.outputAlphabet _root_.id
          getB putB (fun _ => rfl) (lk 3) (lk 4) (putB none) hm3
          (List.map h₁.outputAlphabet.invFun (eb (f a))) (putB none) S₃ hS₃_M1k1
      have hS₄_1eq : S₄ k1 = (eb (f a)).reverse := by
        rw [hS₄_1, hS₃_oth k1 (fun _ => by simp [sub₁, k1]), hS₂_1, List.append_nil, List.map_map]
        have hcomp : (_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun = _root_.id := by
          funext x; simp
        change (List.map ((_root_.id ∘ ⇑h₁.outputAlphabet) ∘ h₁.outputAlphabet.invFun) (eb (f a))).reverse = _
        rw [hcomp, List.map_id]
      have hm4 : H.m (lk 4) = moveRevStmt (H := H) k1 k0 _root_.id _root_.id
          getB putB (lk 4) (lk 9) (putB none) := rfl
      obtain ⟨S₅, ⟨h5r⟩, hS₅_1, hS₅_0, hS₅_oth⟩ :=
        run_moveRev (H := H) k1 k0 hne01.symm _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 4) (lk 9) (putB none) hm4 (eb (f a)).reverse (putB none) S₄ hS₄_1eq
      have hstep6 : H.step ⟨some (lk 9), putB none, S₅⟩ = some (haltList H (eb (f a))) := by
        simp only [FinTM2.step, TM2.step, H, lk, TM2.stepAux, haltList]
        congr 2
        funext k
        rcases k with km1 | (km2 | i)
        · have hne : (Sum.inl km1 : K') ≠ k0 := by simp [k0]
          simp only [hne, dite_false]
          rw [hS₅_oth _ (by simp [k1]) hne]
          by_cases hk : km1 = M₁.k₁
          · subst hk; exact hS₄_M1k1
          · have hne1 : (Sum.inl km1 : K') ≠ Sum.inl M₁.k₁ := fun h => hk (Sum.inl_injective h)
            rw [hS₄_oth _ hne1 (by simp [k1])]
            have h := hS₃_M1 km1
            simp only [sub₁, haltList, hk, dite_false, List.map_nil] at h
            exact h
        · have hne : (Sum.inr (Sum.inl km2) : K') ≠ k0 := by intro h; injection h with h; cases h
          simp only [hne, dite_false]
          rw [hS₅_oth _ (by intro h; injection h with h; cases h) hne,
              hS₄_oth _ (by simp) (by intro h; injection h with h; cases h),
              hS₃_oth _ (fun _ => by simp [sub₁]),
              hS₂_oth _ (by intro h; injection h with h; cases h) (by simp),
              hS₁_oth _ hne (by intro h; injection h with h; cases h),
              hS₀_oth _ hne]
        · match i with
          | 0 =>
            simp only [k0, dite_true]
            rw [hS₅_0, hS₄_oth k0 (by simp [k0]) hne01,
                hS₃_oth k0 (fun _ => by simp [sub₁, k0]),
                hS₂_oth k0 hne01 (by simp [k0]), hS₁_0]
            change (List.map _root_.id (eb (f a)).reverse).reverse ++ ([] : List Bool) = eb (f a)
            simp
          | 1 =>
            change S₅ k1 = if h : k1 = k0 then _ else []
            simp only [hne01.symm, dite_false]
            exact hS₅_1
      have htot := evalsToInTime_step_trans hstep0
        (evalsToInTime_trans h1r
          (evalsToInTime_trans h2r
            (evalsToInTime_trans h3r
              (evalsToInTime_trans h4r
                (evalsToInTime_trans h5r (evalsToInTime_of_step hstep6))))))
      refine ⟨evalsToInTime_mono (by simpa [hca] using htot) ?_⟩
      have hlen1 : (eb (f a)).length ≤ q₁.eval (ea a).length := output_length_le_poly h₁ ⟨a, hca⟩
      have hq1m : q₁.eval (ea a).length ≤ q₁.eval (encPair (encBool true) (ea a)).length :=
        poly_eval_mono q₁ (by simpa [hca] using hlen_le)
      have ht1m : h₁.time.eval (ea a).length ≤ h₁.time.eval (encPair (encBool true) (ea a)).length :=
        poly_eval_mono h₁.time (by simpa [hca] using hlen_le)
      change ((ea a).length + 1 + ((ea a).reverse.length + 1 + (h₁.time.eval (ea a).length +
        ((eb (f a)).length + 1 + ((eb (f a)).reverse.length + 1 + 1))))) + 1 ≤
        timePoly.eval (encPair (encBool true) (ea a)).length
      simp only [List.length_reverse, timePoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hle_t : (ea a).length ≤ (encPair (encBool true) (ea a)).length := by
        simpa [hca] using hlen_le
      omega
    | false =>
      have hstep0 : H.step (initList H (encPair (encBool (c a)) (ea a))) =
          some ⟨some (lk 5), putB none, S₀⟩ := by
        simp only [FinTM2.step, TM2.step, initList, H, lk, TM2.stepAux, hca, encPair, encBool,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, dite_true, Function.update_self, Function.update_idem, getB, putB, S₀]
        rfl
      have hm5 : H.m (lk 5) = moveRevStmt (H := H) k0 k1 _root_.id _root_.id
          getB putB (lk 5) (lk 6) (putB none) := rfl
      obtain ⟨S₁, ⟨h1r⟩, hS₁_0, hS₁_1, hS₁_oth⟩ :=
        run_moveRev (H := H) k0 k1 hne01 _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 5) (lk 6) (putB none) hm5 (ea a) (putB none) S₀ hS₀_0
      have hS₁_1eq : S₁ k1 = (ea a).reverse := by
        rw [hS₁_1, hS₀_oth k1 hne01.symm]
        change (List.map _root_.id (ea a)).reverse ++ ([] : List Bool) = (ea a).reverse
        simp
      have hm6 : H.m (lk 6) = moveRevStmt (H := H) k1 (Sum.inr (Sum.inl M₂.k₀))
          _root_.id h₂.inputAlphabet.symm getB putB (lk 6) (Sum.inr (Sum.inl M₂.main))
          (Sum.inr (Sum.inl M₂.initialState)) := rfl
      obtain ⟨S₂, ⟨h2r⟩, hS₂_1, hS₂_M2k0, hS₂_oth⟩ :=
        run_moveRev (H := H) k1 (Sum.inr (Sum.inl M₂.k₀)) (by intro h; injection h with h; cases h)
          _root_.id h₂.inputAlphabet.symm getB putB (fun _ => rfl) (lk 6)
          (Sum.inr (Sum.inl M₂.main)) (Sum.inr (Sum.inl M₂.initialState)) hm6
          (ea a).reverse (putB none) S₁ hS₁_1eq
      have hS₂_M2 : ∀ k, S₂ (sub₂.kMap k) =
          ((initList M₂ (List.map h₂.inputAlphabet.invFun (ea a))).stk k).map (sub₂.eΓ k) := by
        intro k
        simp only [initList, sub₂]
        by_cases hk : k = M₂.k₀
        · subst hk
          simp only [dite_true]
          rw [hS₂_M2k0,
              hS₁_oth _ (by intro h; injection h with h; cases h) (by intro h; injection h with h; cases h),
              hS₀_oth _ (by intro h; injection h with h; cases h),
              List.append_nil, ← List.map_reverse]
          change List.map (⇑h₂.inputAlphabet.symm ∘ _root_.id) (ea a).reverse.reverse = _
          rw [List.reverse_reverse]
          exact (list_map_equiv_refl _).symm
        · simp only [hk, dite_false, List.map_nil]
          have hne : (Sum.inr (Sum.inl k) : K') ≠ Sum.inr (Sum.inl M₂.k₀) :=
            fun h => hk (Sum.inl_injective (Sum.inr_injective h))
          rw [hS₂_oth _ (by intro h; injection h with h; cases h) hne,
              hS₁_oth _ (by intro h; injection h with h; cases h) (by intro h; injection h with h; cases h),
              hS₀_oth _ (by intro h; injection h with h; cases h)]
      obtain ⟨S₃, ⟨h3r⟩, hS₃_M2, hS₃_oth⟩ :=
        sub₂.run_outputsInTime (h₂.outputsFun ⟨a, hca⟩) S₂ hS₂_M2
      have hm7 : H.m (lk 7) = moveRevStmt (H := H) (Sum.inr (Sum.inl M₂.k₁)) k1
          h₂.outputAlphabet _root_.id getB putB (lk 7) (lk 8) (putB none) := rfl
      have hS₃_M2k1 : S₃ (Sum.inr (Sum.inl M₂.k₁)) = List.map h₂.outputAlphabet.invFun (eb (g a)) := by
        have h := hS₃_M2 M₂.k₁
        simp only [sub₂, haltList, dite_true] at h
        exact h.trans (list_map_equiv_refl _)
      obtain ⟨S₄, ⟨h4r⟩, hS₄_M2k1, hS₄_1, hS₄_oth⟩ :=
        run_moveRev (H := H) (Sum.inr (Sum.inl M₂.k₁)) k1 (by intro h; injection h with h; cases h)
          h₂.outputAlphabet _root_.id getB putB (fun _ => rfl) (lk 7) (lk 8) (putB none) hm7
          (List.map h₂.outputAlphabet.invFun (eb (g a))) (putB none) S₃ hS₃_M2k1
      have hS₄_1eq : S₄ k1 = (eb (g a)).reverse := by
        rw [hS₄_1, hS₃_oth k1 (fun _ => by intro h; injection h with h; cases h), hS₂_1,
            List.append_nil, List.map_map]
        have hcomp : (_root_.id ∘ ⇑h₂.outputAlphabet) ∘ h₂.outputAlphabet.invFun = _root_.id := by
          funext x; simp
        change (List.map ((_root_.id ∘ ⇑h₂.outputAlphabet) ∘ h₂.outputAlphabet.invFun) (eb (g a))).reverse = _
        rw [hcomp, List.map_id]
      have hm8 : H.m (lk 8) = moveRevStmt (H := H) k1 k0 _root_.id _root_.id
          getB putB (lk 8) (lk 9) (putB none) := rfl
      obtain ⟨S₅, ⟨h5r⟩, hS₅_1, hS₅_0, hS₅_oth⟩ :=
        run_moveRev (H := H) k1 k0 hne01.symm _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 8) (lk 9) (putB none) hm8 (eb (g a)).reverse (putB none) S₄ hS₄_1eq
      have hstep6 : H.step ⟨some (lk 9), putB none, S₅⟩ = some (haltList H (eb (g a))) := by
        simp only [FinTM2.step, TM2.step, H, lk, TM2.stepAux, haltList]
        congr 2
        funext k
        rcases k with km1 | (km2 | i)
        · have hne : (Sum.inl km1 : K') ≠ k0 := by simp [k0]
          simp only [hne, dite_false]
          rw [hS₅_oth _ (by simp [k1]) hne,
              hS₄_oth _ (by simp) (by simp [k1]),
              hS₃_oth _ (fun _ => by simp [sub₂]),
              hS₂_oth _ (by simp [k1]) (by simp),
              hS₁_oth _ hne (by simp [k1]),
              hS₀_oth _ hne]
        · have hne : (Sum.inr (Sum.inl km2) : K') ≠ k0 := by intro h; injection h with h; cases h
          simp only [hne, dite_false]
          rw [hS₅_oth _ (by intro h; injection h with h; cases h) hne]
          by_cases hk : km2 = M₂.k₁
          · subst hk; exact hS₄_M2k1
          · have hne2 : (Sum.inr (Sum.inl km2) : K') ≠ Sum.inr (Sum.inl M₂.k₁) :=
              fun h => hk (Sum.inl_injective (Sum.inr_injective h))
            rw [hS₄_oth _ hne2 (by intro h; injection h with h; cases h)]
            have h := hS₃_M2 km2
            simp only [sub₂, haltList, hk, dite_false, List.map_nil] at h
            exact h
        · match i with
          | 0 =>
            simp only [k0, dite_true]
            rw [hS₅_0, hS₄_oth k0 (by intro h; injection h with h; cases h) hne01,
                hS₃_oth k0 (fun _ => by intro h; injection h with h; cases h),
                hS₂_oth k0 hne01 (by intro h; injection h with h; cases h), hS₁_0]
            change (List.map _root_.id (eb (g a)).reverse).reverse ++ ([] : List Bool) = eb (g a)
            simp
          | 1 =>
            change S₅ k1 = if h : k1 = k0 then _ else []
            simp only [hne01.symm, dite_false]
            exact hS₅_1
      have htot := evalsToInTime_step_trans hstep0
        (evalsToInTime_trans h1r
          (evalsToInTime_trans h2r
            (evalsToInTime_trans h3r
              (evalsToInTime_trans h4r
                (evalsToInTime_trans h5r (evalsToInTime_of_step hstep6))))))
      refine ⟨evalsToInTime_mono (by simpa [hca] using htot) ?_⟩
      have hlen2 : (eb (g a)).length ≤ q₂.eval (ea a).length := output_length_le_poly h₂ ⟨a, hca⟩
      have hq2m : q₂.eval (ea a).length ≤ q₂.eval (encPair (encBool false) (ea a)).length :=
        poly_eval_mono q₂ (by simpa [hca] using hlen_le)
      have ht2m : h₂.time.eval (ea a).length ≤ h₂.time.eval (encPair (encBool false) (ea a)).length :=
        poly_eval_mono h₂.time (by simpa [hca] using hlen_le)
      change ((ea a).length + 1 + ((ea a).reverse.length + 1 + (h₂.time.eval (ea a).length +
        ((eb (g a)).length + 1 + ((eb (g a)).reverse.length + 1 + 1))))) + 1 ≤
        timePoly.eval (encPair (encBool false) (ea a)).length
      simp only [List.length_reverse, timePoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hle_f : (ea a).length ≤ (encPair (encBool false) (ea a)).length := by
        simpa [hca] using hlen_le
      omega
  have hprep : PolyTM ea (fun a => encPair (encBool (c a)) (ea a)) _root_.id := by
    have hp := PolyTM.pair hc (PolyTM.id ea)
    obtain ⟨m⟩ := hp
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  exact PolyTM.comp hprep hAux

/-- Conditional branching `if c a then f a else g a` is `PolyTM`. -/
theorem PolyTM.ite {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : PolyTM ea encBool c) (hf : PolyTM ea eb f) (hg : PolyTM ea eb g) :
    PolyTM ea eb (fun a => if c a then f a else g a) := by
  refine PolyTM.ite_subtype hc ?_ ?_
  · obtain ⟨m⟩ := hf; exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => m.outputsFun x.1⟩⟩
  · obtain ⟨m⟩ := hg; exact ⟨⟨m.toTM2ComputableAux, m.time, fun x => m.outputsFun x.1⟩⟩

/-! ## Section 8: Bounded Iteration (`PolyTM.iter`) -/

/-- Natural number value of a least-significant-bit-first binary list. -/
def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * lsbVal t

lemma lsbVal_natBitsLSB (n : ℕ) : lsbVal (natBitsLSB n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natBitsLSB, lsbVal]
    | succ m =>
      rw [natBitsLSB, lsbVal]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      rw [ih _ hdiv]
      cases h : (m + 1) % 2 with
      | zero => simp; omega
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp; omega

lemma lsbVal_replicate_true_append_false (r : ℕ) (rest : List Bool) :
    lsbVal (List.replicate r true ++ false :: rest) + 1 = 2 ^ r * (1 + 2 * lsbVal rest) := by
  induction r with
  | zero => simp [lsbVal]; omega
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, lsbVal]
    simp only [ite_true]
    rw [pow_succ]
    linarith

/-- Decrement an LSB-first binary counter on stack `cnt` using scratch stack `tmp`.
If the counter is 0, jumps to `lClear` (to clear `tmp`). Otherwise flips the lowest `true` bit
to `false` and jumps to `lRestore` (to move `true`s from `tmp` back to `cnt`). -/
def decLSBStmt {H : FinTM2} (cnt tmp : H.K)
    (eCnt : H.Γ cnt ≃ Bool) (ofBoolTmp : Bool → H.Γ tmp)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lDec lRestore lClear : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop cnt (fun _ o => putB (o.map eCnt))
    (.branch (fun v => (getB v).isSome)
      (.branch (fun v => (getB v).getD false)
        (.push cnt (fun _ => eCnt.symm false)
          (.load (fun _ => vNext) (.goto fun _ => lRestore)))
        (.push tmp (fun _ => ofBoolTmp true)
          (.goto fun _ => lDec)))
      (.load (fun _ => vNext) (.goto fun _ => lClear)))

lemma run_decLSB_zero {H : FinTM2} (cnt tmp : H.K) (hne : cnt ≠ tmp)
    (eCnt : H.Γ cnt ≃ Bool) (ofBoolTmp : Bool → H.Γ tmp)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lDec lRestore lClear : H.Λ) (vNext : H.σ)
    (hm : H.m lDec = decLSBStmt cnt tmp eCnt ofBoolTmp getB putB lDec lRestore lClear vNext) :
    ∀ (bs : List Bool) (r : ℕ) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      lsbVal bs = 0 →
      S cnt = bs.map eCnt.symm →
      S tmp = (List.replicate r true).map ofBoolTmp →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lDec, v, S⟩ (some ⟨some lClear, vNext, S'⟩)
          (bs.length + 1)) ∧
        S' cnt = [] ∧
        S' tmp = (List.replicate (bs.length + r) true).map ofBoolTmp ∧
        (∀ k, k ≠ cnt → k ≠ tmp → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro bs
  induction bs with
  | nil =>
    intro r v S _ hcnt htmp
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, by simpa using hcnt, by simpa using htmp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, decLSBStmt, TM2.stepAux, hcnt, List.map_nil,
      List.head?_nil, Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    funext k
    by_cases hk : k = cnt
    · subst hk; simp [hcnt]
    · simp [Function.update_of_ne hk]
  | cons b t ih =>
    intro r v S hval hcnt htmp
    cases b with
    | true => simp [lsbVal] at hval
    | false =>
      have htval : lsbVal t = 0 := by simp [lsbVal] at hval; omega
      set S₁ := Function.update (Function.update S cnt (t.map eCnt.symm)) tmp
        (ofBoolTmp true :: S tmp)
      have hstep : H.step ⟨some lDec, v, S⟩ = some ⟨some lDec, putB (some false), S₁⟩ := by
        simp only [FinTM2.step, TM2.step, hm, decLSBStmt, TM2.stepAux, hcnt, List.map_cons,
          List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, Option.isSome_some,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
        congr 2
        simp only [S₁, Function.update_of_ne hne.symm]
      have hS₁cnt : S₁ cnt = t.map eCnt.symm := by simp [S₁, Function.update_of_ne hne]
      have hS₁tmp : S₁ tmp = (List.replicate (r + 1) true).map ofBoolTmp := by
        simp [S₁, htmp, List.replicate_succ]
      obtain ⟨S', ⟨heval⟩, hcnt', htmp', hoth'⟩ :=
        ih (r + 1) (putB (some false)) S₁ htval hS₁cnt hS₁tmp
      refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hcnt', ?_, ?_⟩
      · rw [htmp']; congr 2; simp; omega
      · intro k hk1 hk2
        rw [hoth' k hk1 hk2]
        simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

lemma run_decLSB_pos {H : FinTM2} (cnt tmp : H.K) (hne : cnt ≠ tmp)
    (eCnt : H.Γ cnt ≃ Bool) (ofBoolTmp : Bool → H.Γ tmp)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lDec lRestore lClear : H.Λ) (vNext : H.σ)
    (hm : H.m lDec = decLSBStmt cnt tmp eCnt ofBoolTmp getB putB lDec lRestore lClear vNext) :
    ∀ (bs : List Bool) (r : ℕ) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      0 < lsbVal bs →
      S cnt = bs.map eCnt.symm →
      S tmp = (List.replicate r true).map ofBoolTmp →
      ∃ (r' : ℕ) (rest : List Bool) (S' : ∀ k, List (H.Γ k)),
        Nonempty (EvalsToInTime H.step ⟨some lDec, v, S⟩ (some ⟨some lRestore, vNext, S'⟩)
          (bs.length + 1)) ∧
        r' + 1 + rest.length = r + bs.length ∧
        2 ^ r' * (1 + 2 * lsbVal rest) = 2 ^ r * lsbVal bs ∧
        S' cnt = (false :: rest).map eCnt.symm ∧
        S' tmp = (List.replicate r' true).map ofBoolTmp ∧
        (∀ k, k ≠ cnt → k ≠ tmp → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro bs
  induction bs with
  | nil => intro r v S hpos; simp [lsbVal] at hpos
  | cons b t ih =>
    intro r v S hpos hcnt htmp
    cases b with
    | true =>
      set S₁ := Function.update S cnt ((false :: t).map eCnt.symm)
      have hstep : H.step ⟨some lDec, v, S⟩ = some ⟨some lRestore, vNext, S₁⟩ := by
        simp only [FinTM2.step, TM2.step, hm, decLSBStmt, TM2.stepAux, hcnt, List.map_cons,
          List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, Option.isSome_some,
          Bool.cond_true, Option.getD_some, List.tail_cons, Function.update_self,
          Function.update_idem, S₁]
        rfl
      refine ⟨r, t, S₁, ⟨evalsToInTime_mono (evalsToInTime_of_step hstep) (by simp)⟩,
        by simp; omega, by simp [lsbVal], by simp [S₁],
        by simp [S₁, Function.update_of_ne hne.symm, htmp],
        fun k hk1 _ => by simp [S₁, Function.update_of_ne hk1]⟩
    | false =>
      have htpos : 0 < lsbVal t := by simp [lsbVal] at hpos; omega
      set S₁ := Function.update (Function.update S cnt (t.map eCnt.symm)) tmp
        (ofBoolTmp true :: S tmp)
      have hstep : H.step ⟨some lDec, v, S⟩ = some ⟨some lDec, putB (some false), S₁⟩ := by
        simp only [FinTM2.step, TM2.step, hm, decLSBStmt, TM2.stepAux, hcnt, List.map_cons,
          List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp, Option.isSome_some,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
        congr 2
        simp only [S₁, Function.update_of_ne hne.symm]
      have hS₁cnt : S₁ cnt = t.map eCnt.symm := by simp [S₁, Function.update_of_ne hne]
      have hS₁tmp : S₁ tmp = (List.replicate (r + 1) true).map ofBoolTmp := by
        simp [S₁, htmp, List.replicate_succ]
      obtain ⟨r', rest, S', ⟨heval⟩, hlen', hval', hcnt', htmp', hoth'⟩ :=
        ih (r + 1) (putB (some false)) S₁ htpos hS₁cnt hS₁tmp
      refine ⟨r', rest, S', ⟨evalsToInTime_step_trans hstep heval⟩, by simp; omega, ?_,
        hcnt', htmp', fun k hk1 hk2 => by
          rw [hoth' k hk1 hk2]; simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]⟩
      rw [hval']
      simp [lsbVal, pow_succ]
      ring

/-- Bounded polynomial-time iteration: given `PolyTM` `init`, `step`, `bound`, a polynomial bound `P`
on `bound a`, and a polynomial bound `B` on intermediate encoding lengths, `step^[bound a] (init a)`
is `PolyTM`. -/
theorem PolyTM.iter {α σ : Type} {ea : α → List Bool} {es : σ → List Bool}
    {init : α → σ} {step : σ → σ} {bound : α → ℕ}
    (hinit : PolyTM ea es init) (hstep : PolyTM es es step) (hbound : PolyTM ea encNat bound)
    (P B : Polynomial ℕ)
    (hP : ∀ a, bound a ≤ P.eval (ea a).length)
    (hB : ∀ a k, k ≤ bound a → (es (step^[k] (init a))).length ≤ B.eval (ea a).length) :
    PolyTM ea es (fun a => step^[bound a] (init a)) := by
  obtain ⟨hs⟩ := hstep
  let M := hs.tm
  letI : DecidableEq M.K := M.kDecidableEq
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  let K' := M.K ⊕ Fin 3
  let Γ' : K' → Type := Sum.elim M.Γ (fun _ => Bool)
  let Λ' := M.Λ ⊕ Fin 13
  let σ' := M.σ ⊕ Option Bool
  let getM : σ' → M.σ := fun | Sum.inl s => s | _ => M.initialState
  let getB : σ' → Option Bool := fun | Sum.inr o => o | _ => none
  let putB : Option Bool → σ' := Sum.inr
  let k0 : K' := Sum.inr 0
  let kCnt : K' := Sum.inr 1
  let kTmp : K' := Sum.inr 2
  let lk (i : Fin 13) : Λ' := Sum.inr i
  let H : FinTM2 := {
    K := K'
    k₀ := k0
    k₁ := k0
    Γ := Γ'
    Λ := Λ'
    main := lk 0
    σ := σ'
    initialState := putB none
    Γk₀Fin := Bool.fintype
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl getM Sum.inl (lk 10) (putB none)
          (M.m l)
      | Sum.inr 0 =>
        -- Discard `ea a` from `encPair (ea a) (encPair (encNat (bound a)) (es (init a)))`
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => getB v == some true)
            (.pop k0 (fun _ _ => putB none) (.goto fun _ => lk 0))
            (.load (fun _ => putB none) (.goto fun _ => lk 1)))
      | Sum.inr 1 =>
        -- Unpack `encNat (bound a)` from `encPair (encNat (bound a)) (es (init a))` into `kTmp`
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => getB v == some true)
            (.pop k0 (fun _ o => putB (o.map _root_.id))
              (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => lk 1)))
            (.load (fun _ => putB none) (.goto fun _ => lk 2)))
      | Sum.inr 2 =>
        -- moveRev kTmp → kCnt (so `kCnt = encNat (bound a) = encPair (natBitsLSB (bound a)) []`)
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push kCnt (fun v => (getB v).getD false) (.goto fun _ => lk 2))
            (.load (fun _ => putB none) (.goto fun _ => lk 3)))
      | Sum.inr 3 =>
        -- Unpack `natBitsLSB (bound a)` from `kCnt` into `kTmp`
        .pop kCnt (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => getB v == some true)
            (.pop kCnt (fun _ o => putB (o.map _root_.id))
              (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => lk 3)))
            (.load (fun _ => putB none) (.goto fun _ => lk 4)))
      | Sum.inr 4 =>
        -- moveRev kTmp → kCnt (so `kCnt = natBitsLSB (bound a)`)
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push kCnt (fun v => (getB v).getD false) (.goto fun _ => lk 4))
            (.load (fun _ => putB none) (.goto fun _ => lk 5)))
      | Sum.inr 5 =>
        -- Main loop: decLSB on (kCnt, kTmp)
        .pop kCnt (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.branch (fun v => (getB v).getD false)
              (.push kCnt (fun _ => false) (.load (fun _ => putB none) (.goto fun _ => lk 6)))
              (.push kTmp (fun _ => true) (.goto fun _ => lk 5)))
            (.load (fun _ => putB none) (.goto fun _ => lk 7)))
      | Sum.inr 6 =>
        -- Restore borrowed `true`s: moveRev kTmp → kCnt, then run step body (lk 8)
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push kCnt (fun v => (getB v).getD false) (.goto fun _ => lk 6))
            (.load (fun _ => putB none) (.goto fun _ => lk 8)))
      | Sum.inr 7 =>
        -- Counter reached 0: clear kTmp, then halt (lk 12)
        .pop kTmp (fun _ o => if o.isSome then putB (some true) else putB none)
          (.branch (fun v => (getB v).isSome)
            (.goto fun _ => lk 7)
            (.load (fun _ => putB none) (.goto fun _ => lk 12)))
      | Sum.inr 8 =>
        -- moveRev k0 → kTmp
        .pop k0 (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => lk 8))
            (.load (fun _ => putB none) (.goto fun _ => lk 9)))
      | Sum.inr 9 =>
        -- moveRev kTmp → M.k₀, then run M
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inl M.k₀) (fun v => hs.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => lk 9))
            (.load (fun _ => Sum.inl M.initialState) (.goto fun _ => Sum.inl M.main)))
      | Sum.inr 10 =>
        -- moveRev M.k₁ → kTmp
        .pop (Sum.inl M.k₁) (fun _ o => putB (o.map hs.outputAlphabet))
          (.branch (fun v => (getB v).isSome)
            (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => lk 10))
            (.load (fun _ => putB none) (.goto fun _ => lk 11)))
      | Sum.inr 11 =>
        -- moveRev kTmp → k0, then loop back to lk 5
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push k0 (fun v => (getB v).getD false) (.goto fun _ => lk 11))
            (.load (fun _ => putB none) (.goto fun _ => lk 5)))
      | Sum.inr 12 => .halt
  }
  let subM : Subroutine M H := {
    kMap := Sum.inl, kMap_inj := Sum.inl_injective, eΓ := fun _ => Equiv.refl _,
    lMap := Sum.inl, getVar := getM, putVar := Sum.inl, get_put := fun _ => rfl,
    haltTarget := lk 10, haltVar := putB none, m_eq := fun _ => rfl
  }
  have hne01 : k0 ≠ kCnt := by intro h; injection h with h; exact absurd h (by decide)
  have hne02 : k0 ≠ kTmp := by intro h; injection h with h; exact absurd h (by decide)
  have hne12 : kCnt ≠ kTmp := by intro h; injection h with h; exact absurd h (by decide)
  -- Loop lemma: from `lk 5` with `j` remaining steps (`j ≤ bound a`), reaches `haltList`
  have hLoop : ∀ (a : α) (j : ℕ) (bs : List Bool) (S : ∀ k, List (H.Γ k)),
      j ≤ bound a →
      lsbVal bs = j →
      bs.length = (natBitsLSB (bound a)).length →
      S k0 = es (step^[bound a - j] (init a)) →
      S kCnt = bs →
      S kTmp = [] →
      (∀ k : M.K, S (Sum.inl k) = []) →
      Nonempty (EvalsToInTime H.step ⟨some (lk 5), putB none, S⟩
        (some (haltList H (es (step^[bound a] (init a)))))
        (j * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) +
          (2 * (natBitsLSB (bound a)).length + 3))) := by
    intro a j
    induction j with
    | zero =>
      intro bs S _ hval hlen hS0 hSCnt hSTmp hSM
      have hm5 : H.m (lk 5) = decLSBStmt (H := H) kCnt kTmp (Equiv.refl Bool) _root_.id
          getB putB (lk 5) (lk 6) (lk 7) (putB none) := rfl
      obtain ⟨S₁, ⟨h1⟩, hS₁cnt, hS₁tmp, hS₁oth⟩ :=
        run_decLSB_zero (H := H) kCnt kTmp hne12 (Equiv.refl Bool) _root_.id getB putB
          (fun _ => rfl) (lk 5) (lk 6) (lk 7) (putB none) hm5 bs 0 (putB none) S hval
          (hSCnt.trans (list_map_equiv_refl_symm _).symm) (by simpa using hSTmp)
      have hm7 : H.m (lk 7) = clearStkStmt (H := H) kTmp (fun v => (getB v).isSome)
          (fun b => if b then putB (some true) else putB none) (lk 7) (lk 12) (putB none) := rfl
      obtain ⟨S₂, ⟨h2⟩, hS₂tmp, hS₂oth⟩ :=
        run_clearStk (H := H) kTmp (fun v => (getB v).isSome)
          (fun b => if b then putB (some true) else putB none)
          (fun b => by cases b <;> rfl) (lk 7) (lk 12) (putB none) hm7
          (List.replicate (bs.length + 0) true) (putB none) S₁ (by simpa using hS₁tmp)
      have hstep3 : H.step ⟨some (lk 12), putB none, S₂⟩ =
          some (haltList H (es (step^[bound a] (init a)))) := by
        simp only [FinTM2.step, TM2.step, H, lk, TM2.stepAux, haltList]
        congr 2
        funext k
        rcases k with km | i
        · have hne : (Sum.inl km : K') ≠ k0 := by simp [k0]
          simp only [hne, dite_false]
          rw [hS₂oth _ (by simp [kTmp]), hS₁oth _ (by simp [kCnt]) (by simp [kTmp]), hSM km]
        · match i with
          | 0 =>
            simp only [k0, dite_true]
            rw [hS₂oth k0 hne02, hS₁oth k0 hne01 hne02, hS0]
            simp
          | 1 =>
            change S₂ kCnt = if h : kCnt = k0 then _ else []
            simp only [hne01.symm, dite_false]
            rw [hS₂oth kCnt hne12, hS₁cnt]
          | 2 =>
            change S₂ kTmp = if h : kTmp = k0 then _ else []
            simp only [hne02.symm, dite_false]
            exact hS₂tmp
      have htot := evalsToInTime_trans h1 (evalsToInTime_trans h2 (evalsToInTime_of_step hstep3))
      refine ⟨evalsToInTime_mono htot ?_⟩
      change (bs.length + 1) + ((List.replicate (bs.length + 0) true).length + 1 + 1) ≤ _
      simp only [List.length_replicate, Nat.add_zero, hlen]
      omega
    | succ j' ih =>
      intro bs S hjle hval hlen hS0 hSCnt hSTmp hSM
      have hm5 : H.m (lk 5) = decLSBStmt (H := H) kCnt kTmp (Equiv.refl Bool) _root_.id
          getB putB (lk 5) (lk 6) (lk 7) (putB none) := rfl
      obtain ⟨r', rest, S₁, ⟨h1⟩, hlen', hval', hS₁cnt, hS₁tmp, hS₁oth⟩ :=
        run_decLSB_pos (H := H) kCnt kTmp hne12 (Equiv.refl Bool) _root_.id getB putB
          (fun _ => rfl) (lk 5) (lk 6) (lk 7) (putB none) hm5 bs 0 (putB none) S
          (by omega) (hSCnt.trans (list_map_equiv_refl_symm _).symm) (by simpa using hSTmp)
      have hm6 : H.m (lk 6) = moveRevStmt (H := H) kTmp kCnt _root_.id _root_.id
          getB putB (lk 6) (lk 8) (putB none) := rfl
      obtain ⟨S₂, ⟨h2⟩, hS₂tmp, hS₂cnt, hS₂oth⟩ :=
        run_moveRev (H := H) kTmp kCnt hne12.symm _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 6) (lk 8) (putB none) hm6 (List.replicate r' true) (putB none) S₁
          (by simpa using hS₁tmp)
      set bs' : List Bool := List.replicate r' true ++ false :: rest
      have hS₂cnt_eq : S₂ kCnt = bs' := by
        rw [hS₂cnt, hS₁cnt]
        change (List.map _root_.id (List.replicate r' true)).reverse ++
          List.map (⇑(Equiv.refl Bool).symm) (false :: rest) = bs'
        simp [bs']
      have hbs'_val : lsbVal bs' = j' := by
        have hv1 := lsbVal_replicate_true_append_false r' rest
        simp only [pow_zero, one_mul] at hval'
        change lsbVal (List.replicate r' true ++ false :: rest) = j'
        omega
      have hbs'_len : bs'.length = (natBitsLSB (bound a)).length := by
        simp [bs']; omega
      -- Now run M on S₂ k0 = es (step^[bound a - (j' + 1)] (init a))
      set cur := step^[bound a - (j' + 1)] (init a)
      have hS₂_0 : S₂ k0 = es cur := by
        rw [hS₂oth k0 hne02 hne01, hS₁oth k0 hne01 hne02, hS0]
      have hm8 : H.m (lk 8) = moveRevStmt (H := H) k0 kTmp _root_.id _root_.id
          getB putB (lk 8) (lk 9) (putB none) := rfl
      obtain ⟨S₃, ⟨h3⟩, hS₃_0, hS₃_tmp, hS₃_oth⟩ :=
        run_moveRev (H := H) k0 kTmp hne02 _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 8) (lk 9) (putB none) hm8 (es cur) (putB none) S₂ hS₂_0
      have hS₃_tmp_eq : S₃ kTmp = (es cur).reverse := by
        rw [hS₃_tmp, hS₂tmp]
        change (List.map _root_.id (es cur)).reverse ++ ([] : List Bool) = (es cur).reverse
        simp
      have hm9 : H.m (lk 9) = moveRevStmt (H := H) kTmp (Sum.inl M.k₀)
          _root_.id hs.inputAlphabet.symm getB putB (lk 9) (Sum.inl M.main)
          (Sum.inl M.initialState) := rfl
      obtain ⟨S₄, ⟨h4⟩, hS₄_tmp, hS₄_Mk0, hS₄_oth⟩ :=
        run_moveRev (H := H) kTmp (Sum.inl M.k₀) (by simp [kTmp]) _root_.id hs.inputAlphabet.symm
          getB putB (fun _ => rfl) (lk 9) (Sum.inl M.main) (Sum.inl M.initialState) hm9
          (es cur).reverse (putB none) S₃ hS₃_tmp_eq
      have hS₄_M : ∀ k, S₄ (subM.kMap k) =
          ((initList M (List.map hs.inputAlphabet.invFun (es cur))).stk k).map (subM.eΓ k) := by
        intro k
        simp only [initList, subM]
        by_cases hk : k = M.k₀
        · subst hk
          simp only [dite_true]
          rw [hS₄_Mk0, hS₃_oth _ (by simp [k0]) (by simp [kTmp]),
              hS₂oth _ (by simp [kTmp]) (by simp [kCnt]),
              hS₁oth _ (by simp [kCnt]) (by simp [kTmp]), hSM M.k₀,
              List.append_nil, ← List.map_reverse]
          change List.map (⇑hs.inputAlphabet.symm ∘ _root_.id) (es cur).reverse.reverse = _
          rw [List.reverse_reverse]
          exact (list_map_equiv_refl _).symm
        · simp only [hk, dite_false, List.map_nil]
          have hne : (Sum.inl k : K') ≠ Sum.inl M.k₀ := fun h => hk (Sum.inl_injective h)
          rw [hS₄_oth _ (by simp [kTmp]) hne, hS₃_oth _ (by simp [k0]) (by simp [kTmp]),
              hS₂oth _ (by simp [kTmp]) (by simp [kCnt]),
              hS₁oth _ (by simp [kCnt]) (by simp [kTmp]), hSM k]
      obtain ⟨S₅, ⟨h5⟩, hS₅_M, hS₅_oth⟩ :=
        subM.run_outputsInTime (hs.outputsFun cur) S₄ hS₄_M
      have hm10 : H.m (lk 10) = moveRevStmt (H := H) (Sum.inl M.k₁) kTmp
          hs.outputAlphabet _root_.id getB putB (lk 10) (lk 11) (putB none) := rfl
      have hS₅_Mk1 : S₅ (Sum.inl M.k₁) = List.map hs.outputAlphabet.invFun (es (step cur)) := by
        have h := hS₅_M M.k₁
        simp only [subM, haltList, dite_true] at h
        exact h.trans (list_map_equiv_refl _)
      obtain ⟨S₆, ⟨h6⟩, hS₆_Mk1, hS₆_tmp, hS₆_oth⟩ :=
        run_moveRev (H := H) (Sum.inl M.k₁) kTmp (by simp [kTmp]) hs.outputAlphabet _root_.id
          getB putB (fun _ => rfl) (lk 10) (lk 11) (putB none) hm10
          (List.map hs.outputAlphabet.invFun (es (step cur))) (putB none) S₅ hS₅_Mk1
      have hS₆_tmp_eq : S₆ kTmp = (es (step cur)).reverse := by
        rw [hS₆_tmp, hS₅_oth kTmp (fun _ => by simp [subM, kTmp]), hS₄_tmp, List.append_nil, List.map_map]
        have hcomp : (_root_.id ∘ ⇑hs.outputAlphabet) ∘ hs.outputAlphabet.invFun = _root_.id := by
          funext x; simp
        change (List.map ((_root_.id ∘ ⇑hs.outputAlphabet) ∘ hs.outputAlphabet.invFun) (es (step cur))).reverse = _
        rw [hcomp, List.map_id]
      have hm11 : H.m (lk 11) = moveRevStmt (H := H) kTmp k0 _root_.id _root_.id
          getB putB (lk 11) (lk 5) (putB none) := rfl
      obtain ⟨S₇, ⟨h7⟩, hS₇_tmp, hS₇_0, hS₇_oth⟩ :=
        run_moveRev (H := H) kTmp k0 hne02.symm _root_.id _root_.id getB putB (fun _ => rfl)
          (lk 11) (lk 5) (putB none) hm11 (es (step cur)).reverse (putB none) S₆ hS₆_tmp_eq
      -- Verify loop invariant for j' on S₇
      have hstep_eq : step cur = step^[bound a - j'] (init a) := by
        have hsub : bound a - j' = (bound a - (j' + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
      have hS₇_0eq : S₇ k0 = es (step^[bound a - j'] (init a)) := by
        rw [hS₇_0, hS₆_oth k0 (by simp [k0]) hne02,
            hS₅_oth k0 (fun _ => by simp [subM, k0]),
            hS₄_oth k0 hne02 (by simp [k0]), hS₃_0, hstep_eq]
        change (List.map _root_.id (es (step^[bound a - j'] (init a))).reverse).reverse ++
          ([] : List Bool) = es (step^[bound a - j'] (init a))
        simp
      have hS₇_cnt : S₇ kCnt = bs' := by
        rw [hS₇_oth kCnt hne12 hne01.symm, hS₆_oth kCnt (by simp [kCnt]) hne12,
            hS₅_oth kCnt (fun _ => by simp [subM, kCnt]),
            hS₄_oth kCnt hne12 (by simp [kCnt]),
            hS₃_oth kCnt hne01.symm hne12, hS₂cnt_eq]
      have hS₇_M : ∀ k : M.K, S₇ (Sum.inl k) = [] := by
        intro k
        rw [hS₇_oth _ (by simp [kTmp]) (by simp [k0])]
        by_cases hk : k = M.k₁
        · subst hk; exact hS₆_Mk1
        · have hne : (Sum.inl k : K') ≠ Sum.inl M.k₁ := fun h => hk (Sum.inl_injective h)
          rw [hS₆_oth _ hne (by simp [kTmp])]
          have h := hS₅_M k
          simp only [subM, haltList, hk, dite_false, List.map_nil] at h
          exact h
      obtain ⟨hrec⟩ := ih bs' S₇ (by omega) hbs'_val hbs'_len hS₇_0eq hS₇_cnt hS₇_tmp hS₇_M
      have htot := evalsToInTime_trans h1
        (evalsToInTime_trans h2
          (evalsToInTime_trans h3
            (evalsToInTime_trans h4
              (evalsToInTime_trans h5
                (evalsToInTime_trans h6
                  (evalsToInTime_trans h7 hrec))))))
      refine ⟨evalsToInTime_mono htot ?_⟩
      have hBcur : (es cur).length ≤ B.eval (ea a).length := hB a (bound a - (j' + 1)) (by omega)
      have hBnext : (es (step cur)).length ≤ B.eval (ea a).length := by
        rw [hstep_eq]; exact hB a (bound a - j') (by omega)
      have hts : hs.time.eval (es cur).length ≤ hs.time.eval (B.eval (ea a).length) :=
        poly_eval_mono hs.time hBcur
      have hr'le : r' ≤ (natBitsLSB (bound a)).length := by omega
      change (bs.length + 1) + ((List.replicate r' true).length + 1 + ((es cur).length + 1 +
        ((es cur).reverse.length + 1 + (hs.time.eval (es cur).length +
        ((List.map hs.outputAlphabet.invFun (es (step cur))).length + 1 +
        ((es (step cur)).reverse.length + 1 +
        (j' * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) +
          (2 * (natBitsLSB (bound a)).length + 3)))))))) ≤
        (j' + 1) * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) +
          (2 * (natBitsLSB (bound a)).length + 3)
      simp only [List.length_replicate, List.length_map, List.length_reverse, hlen]
      have hmul : (j' + 1) * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) =
          j' * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) +
          (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
          hs.time.eval (B.eval (ea a).length) + 6) := by ring
      omega
  -- Now prove `iterAux` on `ea' a := encPair (ea a) (encPair (encNat (bound a)) (es (init a)))`
  let ea' : α → List Bool := fun a => encPair (ea a) (encPair (encNat (bound a)) (es (init a)))
  let timePoly : Polynomial ℕ :=
    Polynomial.C 7 * Polynomial.X + Polynomial.C 8 +
    P * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * B + hs.time.comp B + Polynomial.C 6)
  have hAux : PolyTM ea' es (fun a => step^[bound a] (init a)) := by
    refine PolyTM.mk_bool H rfl rfl timePoly (fun a => ?_)
    -- Setup 0: unpackDiscard ea a from k0
    have hm0 : H.m (lk 0) = unpackDiscardStmt (H := H) k0 (Equiv.refl Bool)
        getB putB (lk 0) (lk 1) (putB none) := rfl
    obtain ⟨S₁, ⟨h0⟩, hS₁_0, hS₁_oth⟩ :=
      run_unpackDiscard (H := H) k0 (Equiv.refl Bool) getB putB (fun _ => rfl)
        (lk 0) (lk 1) (putB none) hm0 (ea a) (encPair (encNat (bound a)) (es (init a)))
        (putB none) (initList H (ea' a)).stk
        (by simp only [initList, H, dite_true, ea']; exact (list_map_equiv_refl_symm _).symm)
    -- Setup 1: unpackPair encNat (bound a) from k0 → kTmp
    have hm1 : H.m (lk 1) = unpackPairStmt (H := H) k0 kTmp (Equiv.refl Bool) _root_.id
        getB putB (lk 1) (lk 2) (putB none) := rfl
    obtain ⟨S₂, ⟨h1⟩, hS₂_0, hS₂_tmp, hS₂_oth⟩ :=
      run_unpackPair (H := H) k0 kTmp hne02 (Equiv.refl Bool) _root_.id getB putB (fun _ => rfl)
        (lk 1) (lk 2) (putB none) hm1 (encNat (bound a)) (es (init a)) (putB none) S₁ hS₁_0
    have hS₂_tmp_eq : S₂ kTmp = (encNat (bound a)).reverse := by
      rw [hS₂_tmp, hS₁_oth kTmp hne02.symm]
      have hinit : (initList H (ea' a)).stk kTmp = [] := by simp [initList, H, hne02.symm]
      rw [hinit]
      change (List.map _root_.id (encNat (bound a))).reverse ++ ([] : List Bool) = (encNat (bound a)).reverse
      simp
    -- Setup 2: moveRev kTmp → kCnt
    have hm2 : H.m (lk 2) = moveRevStmt (H := H) kTmp kCnt _root_.id _root_.id
        getB putB (lk 2) (lk 3) (putB none) := rfl
    obtain ⟨S₃, ⟨h2⟩, hS₃_tmp, hS₃_cnt, hS₃_oth⟩ :=
      run_moveRev (H := H) kTmp kCnt hne12.symm _root_.id _root_.id getB putB (fun _ => rfl)
        (lk 2) (lk 3) (putB none) hm2 (encNat (bound a)).reverse (putB none) S₂ hS₂_tmp_eq
    have hS₃_cnt_eq : S₃ kCnt = encPair (natBitsLSB (bound a)) [] := by
      rw [hS₃_cnt, hS₂_oth kCnt hne01.symm hne12, hS₁_oth kCnt hne01.symm]
      have hinit : (initList H (ea' a)).stk kCnt = [] := by simp [initList, H, hne01.symm]
      rw [hinit]
      change (List.map _root_.id (encNat (bound a)).reverse).reverse ++ ([] : List Bool) =
        encPair (natBitsLSB (bound a)) []
      simp [encNat, encPair]
    -- Setup 3: unpackPair natBitsLSB (bound a) from kCnt → kTmp
    have hm3 : H.m (lk 3) = unpackPairStmt (H := H) kCnt kTmp (Equiv.refl Bool) _root_.id
        getB putB (lk 3) (lk 4) (putB none) := rfl
    obtain ⟨S₄, ⟨h3⟩, hS₄_cnt, hS₄_tmp, hS₄_oth⟩ :=
      run_unpackPair (H := H) kCnt kTmp hne12 (Equiv.refl Bool) _root_.id getB putB (fun _ => rfl)
        (lk 3) (lk 4) (putB none) hm3 (natBitsLSB (bound a)) [] (putB none) S₃
        (hS₃_cnt_eq.trans (list_map_equiv_refl_symm _).symm)
    have hS₄_tmp_eq : S₄ kTmp = (natBitsLSB (bound a)).reverse := by
      rw [hS₄_tmp, hS₃_tmp]
      change (List.map _root_.id (natBitsLSB (bound a))).reverse ++ ([] : List Bool) =
        (natBitsLSB (bound a)).reverse
      simp
    -- Setup 4: moveRev kTmp → kCnt
    have hm4 : H.m (lk 4) = moveRevStmt (H := H) kTmp kCnt _root_.id _root_.id
        getB putB (lk 4) (lk 5) (putB none) := rfl
    obtain ⟨S₅, ⟨h4⟩, hS₅_tmp, hS₅_cnt, hS₅_oth⟩ :=
      run_moveRev (H := H) kTmp kCnt hne12.symm _root_.id _root_.id getB putB (fun _ => rfl)
        (lk 4) (lk 5) (putB none) hm4 (natBitsLSB (bound a)).reverse (putB none) S₄ hS₄_tmp_eq
    have hS₅_0 : S₅ k0 = es (step^[bound a - bound a] (init a)) := by
      rw [hS₅_oth k0 hne02 hne01, hS₄_oth k0 hne01 hne02, hS₃_oth k0 hne02 hne01, Nat.sub_self,
          Function.iterate_zero_apply]
      exact hS₂_0.trans (list_map_equiv_refl_symm _)
    have hS₅_cnt_eq : S₅ kCnt = natBitsLSB (bound a) := by
      rw [hS₅_cnt, hS₄_cnt]
      change (List.map _root_.id (natBitsLSB (bound a)).reverse).reverse ++
        List.map (⇑(Equiv.refl Bool).symm) [] = natBitsLSB (bound a)
      simp
    have hS₅_M : ∀ k : M.K, S₅ (Sum.inl k) = [] := by
      intro k
      rw [hS₅_oth _ (by simp [kTmp]) (by simp [kCnt]),
          hS₄_oth _ (by simp [kCnt]) (by simp [kTmp]),
          hS₃_oth _ (by simp [kTmp]) (by simp [kCnt]),
          hS₂_oth _ (by simp [k0]) (by simp [kTmp]),
          hS₁_oth _ (by simp [k0])]
      simp [initList, H, k0]
    obtain ⟨hloop⟩ := hLoop a (bound a) (natBitsLSB (bound a)) S₅ le_rfl
      (lsbVal_natBitsLSB (bound a)) rfl hS₅_0 hS₅_cnt_eq hS₅_tmp hS₅_M
    have htot := evalsToInTime_trans h0
      (evalsToInTime_trans h1
        (evalsToInTime_trans h2
          (evalsToInTime_trans h3
            (evalsToInTime_trans h4 hloop))))
    refine ⟨evalsToInTime_mono htot ?_⟩
    have hlen_ea : (ea a).length ≤ (ea' a).length := left_le_encPair_length _ _
    have hlen_encN : (encNat (bound a)).length ≤ (ea' a).length := by
      have h1 := left_le_encPair_length (encNat (bound a)) (es (init a))
      have h2 : (encPair (encNat (bound a)) (es (init a))).length ≤ (ea' a).length :=
        right_le_encPair_length (ea a) (encPair (encNat (bound a)) (es (init a)))
      omega
    have hlen_bits : (natBitsLSB (bound a)).length ≤ (ea' a).length := by
      have h1 : (natBitsLSB (bound a)).length ≤ (encNat (bound a)).length := by
        unfold encNat
        rw [List.length_append, List.length_flatMap]
        simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
          smul_eq_mul]
        omega
      omega
    have hPm : bound a ≤ P.eval (ea' a).length :=
      le_trans (hP a) (poly_eval_mono P hlen_ea)
    have hBm : B.eval (ea a).length ≤ B.eval (ea' a).length :=
      poly_eval_mono B hlen_ea
    have htm : hs.time.eval (B.eval (ea a).length) ≤ (hs.time.comp B).eval (ea' a).length := by
      rw [Polynomial.eval_comp]
      exact poly_eval_mono hs.time hBm
    have hprod : bound a * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
        hs.time.eval (B.eval (ea a).length) + 6) ≤
        P.eval (ea' a).length * (2 * (ea' a).length + 4 * B.eval (ea' a).length +
          (hs.time.comp B).eval (ea' a).length + 6) :=
      Nat.mul_le_mul hPm (by omega)
    change ((ea a).length + 1) + ((encNat (bound a)).length + 1 +
      ((encNat (bound a)).reverse.length + 1 + ((natBitsLSB (bound a)).length + 1 +
      ((natBitsLSB (bound a)).reverse.length + 1 +
      (bound a * (2 * (natBitsLSB (bound a)).length + 4 * B.eval (ea a).length +
        hs.time.eval (B.eval (ea a).length) + 6) +
        (2 * (natBitsLSB (bound a)).length + 3)))))) ≤
      timePoly.eval (ea' a).length
    simp only [List.length_reverse, timePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  -- Compose `pair (id ea) (pair hbound hinit)` with `hAux`
  have hprep : PolyTM ea ea' _root_.id := by
    have hp := PolyTM.pair (PolyTM.id ea) (PolyTM.pair hbound hinit)
    obtain ⟨m⟩ := hp
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  exact PolyTM.comp hprep hAux

/-! ## Section 9: Binary Length & Prefix-Free Decoders / Splitters -/

lemma natBitsLSB_succ_even (k : ℕ) :
    natBitsLSB (2 * k + 2) = false :: natBitsLSB (k + 1) := by
  conv_lhs => rw [natBitsLSB]
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [hmod, hdiv]

lemma natBitsLSB_succ_odd (k : ℕ) :
    natBitsLSB (2 * k + 1) = true :: natBitsLSB k := by
  conv_lhs => rw [natBitsLSB]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]

lemma natBitsLSB_length_le_self (n : ℕ) : (natBitsLSB n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natBitsLSB]
    | succ m =>
      rw [natBitsLSB, List.length_cons]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hrec := ih _ hdiv
      omega

/-- Increment an LSB-first binary number `natBitsLSB n` on stack `cnt` using scratch `tmp`. -/
def incLSBStmt {H : FinTM2} (cnt tmp : H.K)
    (eCnt : H.Γ cnt ≃ Bool) (ofBoolTmp : Bool → H.Γ tmp)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (lInc lRestore : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop cnt (fun _ o => putB (o.map eCnt))
    (.branch (fun v => getB v == some true)
      (.push tmp (fun _ => ofBoolTmp false) (.goto fun _ => lInc))
      (.push cnt (fun _ => eCnt.symm true)
        (.load (fun _ => vNext) (.goto fun _ => lRestore))))

lemma run_incLSB {H : FinTM2} (cnt tmp : H.K) (hne : cnt ≠ tmp)
    (eCnt : H.Γ cnt ≃ Bool) (ofBoolTmp : Bool → H.Γ tmp)
    (getB : H.σ → Option Bool) (putB : Option Bool → H.σ)
    (hgp : ∀ o, getB (putB o) = o)
    (lInc lRestore : H.Λ) (vNext : H.σ)
    (hm : H.m lInc = incLSBStmt cnt tmp eCnt ofBoolTmp getB putB lInc lRestore vNext) :
    ∀ (n r : ℕ) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S cnt = (natBitsLSB n).map eCnt.symm →
      S tmp = (List.replicate r false).map ofBoolTmp →
      ∃ (r' : ℕ) (rest : List Bool) (S' : ∀ k, List (H.Γ k)),
        Nonempty (EvalsToInTime H.step ⟨some lInc, v, S⟩ (some ⟨some lRestore, vNext, S'⟩)
          ((natBitsLSB n).length + 1)) ∧
        r' ≤ r + (natBitsLSB n).length ∧
        List.replicate r' false ++ rest = List.replicate r false ++ natBitsLSB (n + 1) ∧
        S' cnt = rest.map eCnt.symm ∧
        S' tmp = (List.replicate r' false).map ofBoolTmp ∧
        (∀ k, k ≠ cnt → k ≠ tmp → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r v S hcnt htmp
    cases n with
    | zero =>
      set S₁ := Function.update S cnt ([true].map eCnt.symm)
      have hstep : H.step ⟨some lInc, v, S⟩ = some ⟨some lRestore, vNext, S₁⟩ := by
        simp only [FinTM2.step, TM2.step, hm, incLSBStmt, TM2.stepAux, hcnt, natBitsLSB,
          List.map_nil, List.head?_nil, Option.map_none, hgp, List.tail_nil, Function.update_self,
          Function.update_idem, S₁]
        rfl
      refine ⟨r, [true], S₁, ⟨evalsToInTime_mono (evalsToInTime_of_step hstep) (by simp [natBitsLSB])⟩,
        by simp [natBitsLSB], ?_, by simp [S₁],
        by simp [S₁, Function.update_of_ne hne.symm, htmp],
        fun k hk1 _ => by simp [S₁, Function.update_of_ne hk1]⟩
      have h1 : natBitsLSB 1 = [true] := by
        simp [natBitsLSB]
      rw [h1]
    | succ m =>
      by_cases hodd : (m + 1) % 2 = 1
      · -- Odd: `m + 1 = 2 * k + 1`, head of `natBitsLSB (m + 1)` is `true`
        set k := (m + 1) / 2
        have hmk : m + 1 = 2 * k + 1 := by omega
        have hbits : natBitsLSB (m + 1) = true :: natBitsLSB k := by
          rw [hmk]; exact natBitsLSB_succ_odd k
        have hsucc : natBitsLSB (m + 1 + 1) = false :: natBitsLSB (k + 1) := by
          have : m + 1 + 1 = 2 * k + 2 := by omega
          rw [this]; exact natBitsLSB_succ_even k
        set S₁ := Function.update (Function.update S cnt ((natBitsLSB k).map eCnt.symm)) tmp
          (ofBoolTmp false :: S tmp)
        have hstep : H.step ⟨some lInc, v, S⟩ = some ⟨some lInc, putB (some true), S₁⟩ := by
          simp only [FinTM2.step, TM2.step, hm, incLSBStmt, TM2.stepAux, hcnt, hbits,
            List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp,
            beq_self_eq_true, Bool.cond_true, List.tail_cons]
          congr 2
          simp only [S₁, Function.update_of_ne hne.symm]
        have hS₁cnt : S₁ cnt = (natBitsLSB k).map eCnt.symm := by
          simp [S₁, Function.update_of_ne hne]
        have hS₁tmp : S₁ tmp = (List.replicate (r + 1) false).map ofBoolTmp := by
          simp [S₁, htmp, List.replicate_succ]
        have hklt : k < m + 1 := by omega
        obtain ⟨r', rest, S', ⟨heval⟩, hr'le, hreq, hcnt', htmp', hoth'⟩ :=
          ih k hklt (r + 1) (putB (some true)) S₁ hS₁cnt hS₁tmp
        refine ⟨r', rest, S', ⟨evalsToInTime_mono (evalsToInTime_step_trans hstep heval)
          (by rw [hbits, List.length_cons])⟩, by rw [hbits, List.length_cons]; omega, ?_,
          hcnt', htmp', fun j hj1 hj2 => by
            rw [hoth' j hj1 hj2]; simp [S₁, Function.update_of_ne hj1, Function.update_of_ne hj2]⟩
        rw [hreq, hsucc, List.replicate_succ', List.append_assoc, List.singleton_append]
      · -- Even: `m + 1 = 2 * (k + 1)`, head of `natBitsLSB (m + 1)` is `false`
        set k := (m + 1) / 2 - 1
        have hmk : m + 1 = 2 * k + 2 := by omega
        have hbits : natBitsLSB (m + 1) = false :: natBitsLSB (k + 1) := by
          rw [hmk]; exact natBitsLSB_succ_even k
        have hsucc : natBitsLSB (m + 1 + 1) = true :: natBitsLSB (k + 1) := by
          have : m + 1 + 1 = 2 * (k + 1) + 1 := by omega
          rw [this]; exact natBitsLSB_succ_odd (k + 1)
        set S₁ := Function.update S cnt ((true :: natBitsLSB (k + 1)).map eCnt.symm)
        have hstep : H.step ⟨some lInc, v, S⟩ = some ⟨some lRestore, vNext, S₁⟩ := by
          simp only [FinTM2.step, TM2.step, hm, incLSBStmt, TM2.stepAux, hcnt, hbits,
            List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply, hgp,
            List.tail_cons, Function.update_self, Function.update_idem, S₁]
          rfl
        refine ⟨r, true :: natBitsLSB (k + 1), S₁,
          ⟨evalsToInTime_mono (evalsToInTime_of_step hstep) (by simp)⟩,
          by omega, by rw [hsucc], by simp [S₁],
          by simp [S₁, Function.update_of_ne hne.symm, htmp],
          fun j hj1 _ => by simp [S₁, Function.update_of_ne hj1]⟩

/-- Computing the length of a `List Bool` in `encNat` is `PolyTM`. -/
theorem PolyTM.listLength : PolyTM _root_.id encNat (List.length : List Bool → ℕ) := by
  let k0 : Fin 3 := 0
  let kCnt : Fin 3 := 1
  let kTmp : Fin 3 := 2
  let H : FinTM2 := {
    K := Fin 3
    k₀ := k0
    k₁ := k0
    Γ := fun _ => Bool
    Λ := Fin 7
    main := 0
    σ := Option Bool
    initialState := none
    Γk₀Fin := Bool.fintype
    m := fun
      | 0 =>
        -- Loop: pop 1 bit from k0; if some, increment kCnt; else encode kCnt as encNat
        .pop k0 (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => 1))
            (.load (fun _ => none) (.goto fun _ => 3)))
      | 1 =>
        -- incLSB on (kCnt, kTmp) → goto 2
        .pop kCnt (fun _ o => o.map _root_.id)
          (.branch (fun v => v == some true)
            (.push kTmp (fun _ => false) (.goto fun _ => 1))
            (.push kCnt (fun _ => true) (.load (fun _ => none) (.goto fun _ => 2))))
      | 2 =>
        -- moveRev kTmp → kCnt → goto 0
        .pop kTmp (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push kCnt (fun v => v.getD false) (.goto fun _ => 2))
            (.load (fun _ => none) (.goto fun _ => 0)))
      | 3 =>
        -- moveRev kCnt → kTmp → goto 4
        .pop kCnt (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push kTmp (fun v => v.getD false) (.goto fun _ => 3))
            (.load (fun _ => none) (.goto fun _ => 4)))
      | 4 =>
        -- push false onto k0 → goto 5
        .push k0 (fun _ => false) (.goto fun _ => 5)
      | 5 =>
        -- encPairMove kTmp → k0 → goto 6
        .pop kTmp (fun _ o => o.map _root_.id)
          (.branch (fun v => v.isSome)
            (.push k0 (fun v => v.getD false) (.push k0 (fun _ => true) (.goto fun _ => 5)))
            (.load (fun _ => none) (.goto fun _ => 6)))
      | 6 => .halt
  }
  have hne01 : k0 ≠ kCnt := by decide
  have hne02 : k0 ≠ kTmp := by decide
  have hne12 : kCnt ≠ kTmp := by decide
  have hLoop : ∀ (xs : List Bool) (n : ℕ) (S : ∀ k, List (H.Γ k)),
      S k0 = xs → S kCnt = natBitsLSB n → S kTmp = [] →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some 0, none, S⟩ (some ⟨some 3, none, S'⟩)
          (xs.length * (2 * (n + xs.length) + 3) + 1)) ∧
        S' k0 = [] ∧ S' kCnt = natBitsLSB (n + xs.length) ∧ S' kTmp = [] := by
    intro xs
    induction xs with
    | nil =>
      intro n S hS0 hSCnt hSTmp
      refine ⟨S, ⟨evalsToInTime_mono (evalsToInTime_of_step ?_) (by simp)⟩, hS0, by simpa using hSCnt, hSTmp⟩
      simp only [FinTM2.step, TM2.step, H, TM2.stepAux, hS0, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2
      funext k
      by_cases hk : k = k0
      · subst hk; simp [hS0]
      · simp [Function.update_of_ne hk]
    | cons x t ih =>
      intro n S hS0 hSCnt hSTmp
      set S₁ := Function.update S k0 t
      have hstep1 : H.step ⟨some 0, none, S⟩ = some ⟨some 1, none, S₁⟩ := by
        simp [FinTM2.step, TM2.step, H, TM2.stepAux, hS0, S₁]
        rfl
      have hm1 : H.m 1 = incLSBStmt (H := H) kCnt kTmp (Equiv.refl Bool) _root_.id
          _root_.id _root_.id 1 2 none := rfl
      have hS₁cnt : S₁ kCnt = (natBitsLSB n).map (Equiv.refl Bool).symm := by
        simp [S₁, Function.update_of_ne hne01.symm, hSCnt]
      have hS₁tmp : S₁ kTmp = (List.replicate 0 false).map _root_.id := by
        simp [S₁, Function.update_of_ne hne02.symm, hSTmp]
      obtain ⟨r', rest, S₂, ⟨hinc⟩, hr'le, hreq, hS₂cnt, hS₂tmp, hS₂oth⟩ :=
        run_incLSB (H := H) kCnt kTmp hne12 (Equiv.refl Bool) _root_.id _root_.id _root_.id
          (fun _ => rfl) 1 2 none hm1 n 0 none S₁ hS₁cnt hS₁tmp
      have hm2 : H.m 2 = moveRevStmt (H := H) kTmp kCnt _root_.id _root_.id
          _root_.id _root_.id 2 0 none := rfl
      obtain ⟨S₃, ⟨hmov⟩, hS₃tmp, hS₃cnt, hS₃oth⟩ :=
        run_moveRev (H := H) kTmp kCnt hne12.symm _root_.id _root_.id _root_.id _root_.id
          (fun _ => rfl) 2 0 none hm2 (List.replicate r' false) none S₂ (by simpa using hS₂tmp)
      have hS₃_0 : S₃ k0 = t := by
        rw [hS₃oth k0 hne02 hne01, hS₂oth k0 hne01 hne02]; simp [S₁]
      have hS₃_cnt : S₃ kCnt = natBitsLSB (n + 1) := by
        rw [hS₃cnt, hS₂cnt]
        simp only [list_map_equiv_refl_symm]
        change (List.map _root_.id (List.replicate r' false)).reverse ++ rest = natBitsLSB (n + 1)
        simpa using hreq
      obtain ⟨S', ⟨hrec⟩, hS'0, hS'cnt, hS'tmp⟩ := ih (n + 1) S₃ hS₃_0 hS₃_cnt hS₃tmp
      have htot := evalsToInTime_step_trans hstep1
        (evalsToInTime_trans hinc (evalsToInTime_trans hmov hrec))
      refine ⟨S', ⟨evalsToInTime_mono htot ?_⟩, hS'0, by rw [hS'cnt]; congr 1; simp; omega, hS'tmp⟩
      have hlenn : (natBitsLSB n).length ≤ n := natBitsLSB_length_le_self n
      have hmul : t.length * (2 * (n + 1 + t.length) + 3) =
          t.length * (2 * (n + (t.length + 1)) + 3) := by ring
      have hmul2 : (t.length + 1) * (2 * (n + (t.length + 1)) + 3) =
          t.length * (2 * (n + (t.length + 1)) + 3) + (2 * (n + (t.length + 1)) + 3) := by ring
      simp only [List.length_cons, List.length_replicate] at hr'le ⊢
      omega
  refine PolyTM.mk_bool H rfl rfl
    (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 5 * Polynomial.X + Polynomial.C 5)
    (fun l => ?_)
  obtain ⟨S₁, ⟨h1⟩, hS₁_0, hS₁_cnt, hS₁_tmp⟩ :=
    hLoop l 0 (initList H l).stk (by simp [initList, H])
      (by simp [initList, H, hne01.symm, natBitsLSB])
      (by simp [initList, H, hne02.symm])
  have hS₁_cnt' : S₁ kCnt = natBitsLSB l.length := by simpa using hS₁_cnt
  have hm3 : H.m 3 = moveRevStmt (H := H) kCnt kTmp _root_.id _root_.id
      _root_.id _root_.id 3 4 none := rfl
  obtain ⟨S₂, ⟨h2⟩, hS₂_cnt, hS₂_tmp, hS₂_oth⟩ :=
    run_moveRev (H := H) kCnt kTmp hne12 _root_.id _root_.id _root_.id _root_.id
      (fun _ => rfl) 3 4 none hm3 (natBitsLSB l.length) none S₁ hS₁_cnt'
  have hS₂_tmp' : S₂ kTmp = (natBitsLSB l.length).reverse := by
    rw [hS₂_tmp, hS₁_tmp]; simp
  set S₃ := Function.update S₂ k0 (false :: S₂ k0)
  have hstep3 : H.step ⟨some 4, none, S₂⟩ = some ⟨some 5, none, S₃⟩ := by
    simp [FinTM2.step, TM2.step, H, TM2.stepAux, S₃]
    rfl
  have hm5 : H.m 5 = encPairMoveStmt (H := H) kTmp k0 _root_.id _root_.id
      _root_.id _root_.id 5 6 none := rfl
  have hS₃_tmp : S₃ kTmp = (natBitsLSB l.length).reverse := by
    simp [S₃, Function.update_of_ne hne02.symm, hS₂_tmp']
  obtain ⟨S₄, ⟨h4⟩, hS₄_tmp, hS₄_0, hS₄_oth⟩ :=
    run_encPairMove (H := H) kTmp k0 hne02.symm _root_.id _root_.id _root_.id _root_.id
      (fun _ => rfl) 5 6 none hm5 (natBitsLSB l.length).reverse none S₃ hS₃_tmp
  have hstep5 : H.step ⟨some 6, none, S₄⟩ = some (haltList H (encNat l.length)) := by
    simp only [FinTM2.step, TM2.step, H, TM2.stepAux, haltList]
    congr 2
    funext k
    match k with
    | 0 =>
      simp only [k0, dite_true]
      rw [hS₄_0]
      have hS₂_0 : S₂ k0 = [] := by rw [hS₂_oth k0 hne01 hne02, hS₁_0]
      simp [S₃, hS₂_0, encNat]
    | 1 =>
      change S₄ kCnt = if h : kCnt = k0 then _ else []
      simp only [hne01.symm, dite_false]
      rw [hS₄_oth kCnt hne12 hne01.symm]
      simp [S₃, Function.update_of_ne hne01.symm, hS₂_cnt]
    | 2 =>
      change S₄ kTmp = if h : kTmp = k0 then _ else []
      simp only [hne02.symm, dite_false]
      exact hS₄_tmp
  have htot := evalsToInTime_trans h1
    (evalsToInTime_trans h2
      (evalsToInTime_step_trans hstep3
        (evalsToInTime_trans h4 (evalsToInTime_of_step hstep5))))
  refine ⟨evalsToInTime_mono htot ?_⟩
  have hlenb : (natBitsLSB l.length).length ≤ l.length := natBitsLSB_length_le_self l.length
  simp only [Nat.zero_add, List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, id_eq]
  nlinarith

/-- A prefix-free encoding `e : α → List Bool` has a polynomial-time splitter if `e a ++ rest`
can be split into `encPair (e a) rest` in polynomial time. -/
def HasPolySplitter {α : Type} (e : α → List Bool) : Prop :=
  PolyTM (fun p : α × List Bool => e p.1 ++ p.2)
         (fun p : α × List Bool => encPair (e p.1) p.2) _root_.id

/-- Split `ea p.1 ++ eb p.2` into `encPair (ea p.1) (eb p.2)` whenever `ea` has a poly splitter. -/
lemma HasPolySplitter.split_concat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (h : HasPolySplitter ea) :
    PolyTM (fun p : α × β => ea p.1 ++ eb p.2)
           (fun p : α × β => encPair (ea p.1) (eb p.2)) _root_.id := by
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  exact m.outputsFun (p.1, eb p.2)

/-- Extract the first component from `ea p.1 ++ eb p.2` whenever `ea` has a poly splitter. -/
lemma HasPolySplitter.fst_concat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (h : HasPolySplitter ea) :
    PolyTM (fun p : α × β => ea p.1 ++ eb p.2) ea Prod.fst :=
  PolyTM.comp (h.split_concat (eb := eb)) PolyTM.fst

/-- Extract the second component from `ea p.1 ++ eb p.2` whenever `ea` has a poly splitter. -/
lemma HasPolySplitter.snd_concat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (h : HasPolySplitter ea) :
    PolyTM (fun p : α × β => ea p.1 ++ eb p.2) eb Prod.snd :=
  PolyTM.comp (h.split_concat (eb := eb)) PolyTM.snd

/-- `encBool` has a 1-step splitter. -/
lemma splitEncBool : HasPolySplitter encBool := by
  let tm2 : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Bool
    initialState := false
    m := fun _ =>
      .pop () (fun _ o => o.getD false)
        (.push () (fun _ => false)
          (.push () _root_.id
            (.push () (fun _ => true)
              (.load (fun _ => false) .halt))))
  }
  refine PolyTM.mk_bool tm2 rfl rfl (Polynomial.C 1) (fun p => ?_)
  refine ⟨evalsToInTime_mono (evalsToInTime_of_step ?_) (by simp)⟩
  simp only [FinTM2.step, TM2.step, initList, haltList, tm2, TM2.stepAux, encBool, encPair,
    Function.update_self, Function.update_idem, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]
  congr 2

/-- `encNat` has a poly-time splitter (since `encNat n ++ rest = encPair (natBitsLSB n) rest`). -/
lemma splitEncNat : HasPolySplitter encNat := by
  have h1 : PolyTM (fun p : ℕ × List Bool => encPair (natBitsLSB p.1) p.2)
      (fun p : ℕ × List Bool => encPair (encNat p.1) p.2) _root_.id := by
    have hfst : PolyTM (fun p : ℕ × List Bool => encPair (natBitsLSB p.1) p.2)
        natBitsLSB Prod.fst := PolyTM.fst (eb := natBitsLSB) (ec := _root_.id)
    have hnil : PolyTM (fun p : ℕ × List Bool => encPair (natBitsLSB p.1) p.2)
        (fun _ : Unit => ([] : List Bool)) (fun _ => ()) :=
      PolyTM.const _ _ ()
    have hencN : PolyTM (fun p : ℕ × List Bool => encPair (natBitsLSB p.1) p.2)
        encNat Prod.fst := by
      have hp := PolyTM.pair hfst hnil
      obtain ⟨m⟩ := hp
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
      simpa [encPair, encNat] using m.outputsFun p
    have hsnd : PolyTM (fun p : ℕ × List Bool => encPair (natBitsLSB p.1) p.2)
        _root_.id Prod.snd := PolyTM.snd (eb := natBitsLSB) (ec := _root_.id)
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair hencN hsnd)
  exact PolyTM.of_enc_eq (fun p => by simp [encNat, encPair, List.append_assoc])
    (fun _ => rfl) h1

/-- Concatenation of two prefix-free encodings with splitters has a splitter. -/
lemma HasPolySplitter.append {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : HasPolySplitter ea) (hb : HasPolySplitter eb) :
    HasPolySplitter (fun p : α × β => ea p.1 ++ eb p.2) := by
  -- Map `((a, b), rest)` encoded as `(ea a ++ eb b) ++ rest = ea a ++ (eb b ++ rest)`
  have h1 : PolyTM (fun p : (α × β) × List Bool => (ea p.1.1 ++ eb p.1.2) ++ p.2)
      (fun p : α × (β × List Bool) => encPair (ea p.1) (eb p.2.1 ++ p.2.2))
      (fun p => (p.1.1, (p.1.2, p.2))) := by
    obtain ⟨m⟩ := ha
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
    simpa [List.append_assoc] using m.outputsFun (p.1.1, eb p.1.2 ++ p.2)
  have h2 : PolyTM (fun p : α × (β × List Bool) => encPair (ea p.1) (eb p.2.1 ++ p.2.2))
      (fun p : α × (β × List Bool) => encPair (ea p.1) (encPair (eb p.2.1) p.2.2)) _root_.id :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.pair (PolyTM.fst (eb := ea) (ec := fun q : β × List Bool => eb q.1 ++ q.2))
        (PolyTM.comp (PolyTM.snd (eb := ea) (ec := fun q : β × List Bool => eb q.1 ++ q.2)) hb))
  have h3 : PolyTM (fun p : α × (β × List Bool) => encPair (ea p.1) (encPair (eb p.2.1) p.2.2))
      (fun p : (α × β) × List Bool => encPair (ea p.1.1 ++ eb p.1.2) p.2)
      (fun p => ((p.1, p.2.1), p.2.2)) := by
    have hfirst : PolyTM (fun p : α × (β × List Bool) => encPair (ea p.1) (encPair (eb p.2.1) p.2.2))
        (fun q : α × β => ea q.1 ++ eb q.2) (fun p => (p.1, p.2.1)) :=
      PolyTM.concat
        (PolyTM.fst (eb := ea) (ec := fun q : β × List Bool => encPair (eb q.1) q.2))
        (PolyTM.comp
          (PolyTM.snd (eb := ea) (ec := fun q : β × List Bool => encPair (eb q.1) q.2))
          (PolyTM.fst (eb := eb) (ec := _root_.id)))
    have hrest : PolyTM (fun p : α × (β × List Bool) => encPair (ea p.1) (encPair (eb p.2.1) p.2.2))
        _root_.id (fun p => p.2.2) :=
      PolyTM.comp
        (PolyTM.snd (eb := ea) (ec := fun q : β × List Bool => encPair (eb q.1) q.2))
        (PolyTM.snd (eb := eb) (ec := _root_.id))
    exact PolyTM.pair hfirst hrest
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.comp h1 h2) h3)

/-- Transport a splitter along a map preserving the encoding. -/
lemma HasPolySplitter.of_map {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (f : α → β) (hf : ∀ a, ea a = eb (f a)) (hb : HasPolySplitter eb) :
    HasPolySplitter ea := by
  obtain ⟨m⟩ := hb
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
  simpa [hf p.1] using m.outputsFun (f p.1, p.2)

lemma splitEncInt : HasPolySplitter encInt :=
  HasPolySplitter.of_map (fun z : ℤ => (decide (z < 0), z.natAbs))
    (fun z => by simp [encInt, encBool]) (splitEncBool.append splitEncNat)

lemma splitEncRat : HasPolySplitter encRat :=
  HasPolySplitter.of_map (fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (splitEncInt.append splitEncNat)

lemma splitEncGaussianInt : HasPolySplitter encGaussianInt :=
  HasPolySplitter.of_map (fun g : GaussianInt => (g.re, g.im))
    (fun _ => rfl) (splitEncInt.append splitEncInt)

lemma splitEncGaussianRat : HasPolySplitter encGaussianRat :=
  HasPolySplitter.of_map (fun g : GaussianRat => (g.re, g.im))
    (fun _ => rfl) (splitEncRat.append splitEncRat)

lemma splitEncIntVec2 : HasPolySplitter encIntVec2 :=
  HasPolySplitter.of_map (fun u : IntVec2 => (u.a, u.b))
    (fun _ => rfl) (splitEncInt.append splitEncInt)

/-- `encOption e` has a splitter whenever `e` does. -/
lemma splitEncOption {α : Type} {e : α → List Bool} (he : HasPolySplitter e) :
    HasPolySplitter (encOption e) := by
  let eIn : Option α × List Bool → List Bool := fun p => encOption e p.1 ++ p.2
  let eOut : Option α × List Bool → List Bool := fun p => encPair (encOption e p.1) p.2
  have hc : PolyTM eIn encBool (fun p => p.1.isSome) := by
    have hhead : PolyTM eIn encBool (fun p => (eIn p).headD false) :=
      PolyTM.comp (PolyTM.reindex (ea := eIn) (eb := _root_.id) (f := eIn) (fun _ => rfl))
        (PolyTM.headD false)
    refine PolyTM.of_eq (fun p => ?_) hhead
    rcases p with ⟨o, r⟩
    cases o <;> simp [eIn, encOption]
  have hsome : PolyTM (fun x : {p : Option α × List Bool // p.1.isSome = true} => eIn x.1)
      eOut (fun x => x.1) := by
    have htail : PolyTM (fun x : {p : Option α × List Bool // p.1.isSome = true} => eIn x.1)
        (fun q : α × List Bool => e q.1 ++ q.2)
        (fun x => (x.1.1.get x.2, x.1.2)) := by
      have ht : PolyTM (fun x : {p : Option α × List Bool // p.1.isSome = true} => eIn x.1)
          _root_.id (fun x => (eIn x.1).tail) :=
        PolyTM.comp
          (PolyTM.reindex (ea := fun x : {p : Option α × List Bool // p.1.isSome = true} => eIn x.1)
            (eb := _root_.id) (f := fun x => eIn x.1) (fun _ => rfl))
          PolyTM.tail
      obtain ⟨m⟩ := ht
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
      rcases x with ⟨⟨o, r⟩, ho⟩
      cases o with
      | none => simp at ho
      | some a => simpa [eIn, encOption] using m.outputsFun ⟨(some a, r), ho⟩
    have hsp := PolyTM.comp htail he
    have hfst : PolyTM (fun q : α × List Bool => encPair (e q.1) q.2) _root_.id
        (fun q => true :: e q.1) :=
      PolyTM.comp
        (PolyTM.comp (PolyTM.fst (eb := e) (ec := _root_.id))
          (PolyTM.reindex (ea := e) (eb := _root_.id) (f := e) (fun _ => rfl)))
        (PolyTM.cons true)
    have hwrap : PolyTM (fun q : α × List Bool => encPair (e q.1) q.2)
        (fun q : List Bool × List Bool => encPair q.1 q.2)
        (fun q => (true :: e q.1, q.2)) :=
      PolyTM.pair hfst (PolyTM.snd (eb := e) (ec := _root_.id))
    have hcomb := PolyTM.comp hsp hwrap
    obtain ⟨m⟩ := hcomb
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    rcases x with ⟨⟨o, r⟩, ho⟩
    cases o with
    | none => simp at ho
    | some a => simpa [eOut, encOption] using m.outputsFun ⟨(some a, r), ho⟩
  have hnone : PolyTM (fun x : {p : Option α × List Bool // p.1.isSome = false} => eIn x.1)
      eOut (fun x => x.1) := by
    have ht : PolyTM (fun x : {p : Option α × List Bool // p.1.isSome = false} => eIn x.1)
        _root_.id (fun x => (eIn x.1).tail) :=
      PolyTM.comp
        (PolyTM.reindex (ea := fun x : {p : Option α × List Bool // p.1.isSome = false} => eIn x.1)
          (eb := _root_.id) (f := fun x => eIn x.1) (fun _ => rfl))
        PolyTM.tail
    have hpair := PolyTM.pair
      (PolyTM.const (fun x : {p : Option α × List Bool // p.1.isSome = false} => eIn x.1)
        _root_.id [false]) ht
    obtain ⟨m⟩ := hpair
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    rcases x with ⟨⟨o, r⟩, ho⟩
    cases o with
    | some a => simp at ho
    | none => simpa [eIn, eOut, encOption] using m.outputsFun ⟨(none, r), ho⟩
  exact PolyTM.of_eq (fun p => by cases p.1 <;> rfl) (PolyTM.ite_subtype hc hsome hnone)

lemma encList_length_ge {α : Type} (e : α → List Bool) :
    ∀ l : List α, l.length + 1 ≤ (encList e l).length
  | [] => by simp [encList]
  | a :: t => by
    simp only [encList, List.length_cons, List.length_append]
    have ih := encList_length_ge e t
    omega

/-- `encList e` has a polynomial-time splitter whenever `e` does, built purely by combining
`PolyTM.iter`, `PolyTM.ite_subtype`, and `PolyTM.listLength`. -/
lemma splitEncList {α : Type} {e : α → List Bool} (he : HasPolySplitter e) :
    HasPolySplitter (encList e) := by
  let S := (Bool × List Bool) × (List α × List Bool)
  let es : S → List Bool := fun s =>
    encPair (encBool s.1.1) (encPair s.1.2 (if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2))
  let init : List α × List Bool → S := fun p => ((false, []), p)
  let step : S → S := fun s =>
    if s.1.1 then s
    else match s.2.1 with
      | [] => ((true, s.1.2 ++ [false]), ([], s.2.2))
      | a :: t => ((false, s.1.2 ++ (true :: e a)), (t, s.2.2))
  -- 1. `init` is `PolyTM`
  have hinit : PolyTM (fun p : List α × List Bool => encList e p.1 ++ p.2) es init := by
    have h1 : PolyTM (fun p : List α × List Bool => encList e p.1 ++ p.2)
        (fun p : List α × List Bool => encPair [] (encList e p.1 ++ p.2)) _root_.id := by
      have hp := PolyTM.pair (PolyTM.const (fun p : List α × List Bool => encList e p.1 ++ p.2)
          _root_.id ([] : List Bool))
        (PolyTM.id (fun p : List α × List Bool => encList e p.1 ++ p.2))
      obtain ⟨m⟩ := hp
      exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
    have h2 := PolyTM.pair (PolyTM.const (fun p : List α × List Bool => encList e p.1 ++ p.2)
      encBool false) h1
    obtain ⟨m⟩ := h2
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
    simpa [es, init] using m.outputsFun p
  -- 2. `step` is `PolyTM`
  have hstep : PolyTM es es step := by
    have hdone : PolyTM es encBool (fun s => s.1.1) := by
      have hf := PolyTM.fst (eb := encBool)
        (ec := fun q : List Bool × List Bool => encPair q.1 q.2)
      obtain ⟨m⟩ := hf
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun s => ?_⟩⟩
      exact m.outputsFun (s.1.1, (s.1.2, if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2))
    have htrue : PolyTM (fun x : {s : S // s.1.1 = true} => es x.1) es (fun x => x.1) :=
      PolyTM.reindex (fun _ => rfl)
    -- When `s.1.1 = false`, inspect head of `encList e s.2.1 ++ s.2.2`
    let Sfalse := {s : S // s.1.1 = false}
    let eSf : Sfalse → List Bool := fun x => es x.1
    have hrem : PolyTM eSf _root_.id (fun x => encList e x.1.2.1 ++ x.1.2.2) := by
      have hsnd1 : PolyTM eSf (fun x : Sfalse => encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
          _root_.id := by
        obtain ⟨m⟩ := PolyTM.snd (eb := encBool) (ec := _root_.id)
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
        simpa [eSf, es, x.2] using
          m.outputsFun (false, encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
      have hsnd2 : PolyTM (fun x : Sfalse => encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
          _root_.id (fun x => encList e x.1.2.1 ++ x.1.2.2) := by
        obtain ⟨m⟩ := PolyTM.snd (eb := _root_.id) (ec := _root_.id)
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
        exact m.outputsFun (x.1.1.2, encList e x.1.2.1 ++ x.1.2.2)
      exact PolyTM.comp hsnd1 hsnd2
    have hacc : PolyTM eSf _root_.id (fun x => x.1.1.2) := by
      have hsnd1 : PolyTM eSf (fun x : Sfalse => encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
          _root_.id := by
        obtain ⟨m⟩ := PolyTM.snd (eb := encBool) (ec := _root_.id)
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
        simpa [eSf, es, x.2] using
          m.outputsFun (false, encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
      have hfst2 : PolyTM (fun x : Sfalse => encPair x.1.1.2 (encList e x.1.2.1 ++ x.1.2.2))
          _root_.id (fun x => x.1.1.2) := by
        obtain ⟨m⟩ := PolyTM.fst (eb := _root_.id) (ec := _root_.id)
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
        exact m.outputsFun (x.1.1.2, encList e x.1.2.1 ++ x.1.2.2)
      exact PolyTM.comp (f := _root_.id) hsnd1 hfst2
    have hnonnil : PolyTM eSf encBool (fun x => !x.1.2.1.isEmpty) := by
      have hh := PolyTM.comp hrem (PolyTM.headD false)
      refine PolyTM.of_eq (fun x => ?_) hh
      rcases x with ⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩
      cases rem <;> simp [encList]
    -- Case `rem = a :: t` (`!x.1.2.1.isEmpty = true`)
    have hcons : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1) es
        (fun y => step y.1.1) := by
      have hrem' : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
          (fun p : α × List Bool => e p.1 ++ p.2)
          (fun y => match h : y.1.1.2.1 with
            | [] => False.elim (by have h2 := y.2; simp [h] at h2)
            | a :: t => (a, encList e t ++ y.1.1.2.2)) := by
        have ht : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
            _root_.id (fun y => (encList e y.1.1.2.1 ++ y.1.1.2.2).tail) := by
          obtain ⟨m⟩ := PolyTM.comp hrem PolyTM.tail
          exact ⟨⟨m.toTM2ComputableAux, m.time, fun y => m.outputsFun y.1⟩⟩
        obtain ⟨m⟩ := ht
        refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
        rcases y with ⟨⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩, hne⟩
        cases rem with
        | nil => simp at hne
        | cons a t => simpa [encList] using m.outputsFun ⟨⟨((d, acc), (a :: t, r)), hd⟩, hne⟩
      have hsp := PolyTM.comp hrem' he
      have hacc' : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
          _root_.id (fun y => y.1.1.1.2) := by
        obtain ⟨m⟩ := hacc
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun y => m.outputsFun y.1⟩⟩
      have helem : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
          _root_.id (fun y => match y.1.1.2.1 with | [] => [] | a :: _ => true :: e a) := by
        have hf := PolyTM.comp (PolyTM.comp hsp (PolyTM.fst (eb := e) (ec := _root_.id)))
          (PolyTM.comp (PolyTM.reindex (ea := e) (eb := _root_.id) (f := e) (fun _ => rfl))
            (PolyTM.cons true))
        refine PolyTM.of_eq (fun y => ?_) hf
        rcases y with ⟨⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩, hne⟩
        cases rem with
        | nil => simp at hne
        | cons a t => rfl
      have htail_rem : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
          _root_.id (fun y => match y.1.1.2.1 with | [] => [] | _ :: t => encList e t ++ y.1.1.2.2) := by
        have hs := PolyTM.comp hsp (PolyTM.snd (eb := e) (ec := _root_.id))
        refine PolyTM.of_eq (fun y => ?_) hs
        rcases y with ⟨⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩, hne⟩
        cases rem with
        | nil => simp at hne
        | cons a t => rfl
      have hnew_acc : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1)
          _root_.id (fun y => y.1.1.1.2 ++ match y.1.1.2.1 with | [] => [] | a :: _ => true :: e a) := by
        have hc := PolyTM.concat hacc' helem
        obtain ⟨m⟩ := hc
        exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
      have hres := PolyTM.pair
        (PolyTM.const (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = true} => eSf y.1) encBool false)
        (PolyTM.pair hnew_acc htail_rem)
      obtain ⟨m⟩ := hres
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩, hne⟩
      cases d with
      | true => simp at hd
      | false =>
        cases rem with
        | nil => simp at hne
        | cons a t =>
          simpa [es, step] using m.outputsFun ⟨⟨((false, acc), (a :: t, r)), hd⟩, hne⟩
    -- Case `rem = []` (`!x.1.2.1.isEmpty = false`)
    have hnil : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = false} => eSf y.1) es
        (fun y => step y.1.1) := by
      have hacc' : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = false} => eSf y.1)
          _root_.id (fun y => y.1.1.1.2) := by
        obtain ⟨m⟩ := hacc
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun y => m.outputsFun y.1⟩⟩
      have hnew_acc : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = false} => eSf y.1)
          _root_.id (fun y => y.1.1.1.2 ++ [false]) := by
        have hc := PolyTM.concat hacc' (PolyTM.const _ _root_.id [false])
        obtain ⟨m⟩ := hc
        exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
      have hrest : PolyTM (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = false} => eSf y.1)
          _root_.id (fun y => (encList e y.1.1.2.1 ++ y.1.1.2.2).tail) := by
        obtain ⟨m⟩ := PolyTM.comp hrem PolyTM.tail
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun y => m.outputsFun y.1⟩⟩
      have hres := PolyTM.pair
        (PolyTM.const (fun y : {x : Sfalse // (!x.1.2.1.isEmpty) = false} => eSf y.1) encBool true)
        (PolyTM.pair hnew_acc hrest)
      obtain ⟨m⟩ := hres
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨⟨d, acc⟩, ⟨rem, r⟩⟩, hd⟩, hne⟩
      cases d with
      | true => simp at hd
      | false =>
        cases rem with
        | cons a t => simp at hne
        | nil =>
          simpa [es, step, encList] using m.outputsFun ⟨⟨((false, acc), ([], r)), hd⟩, hne⟩
    have hfalse : PolyTM (fun x : {s : S // s.1.1 = false} => es x.1) es (fun x => step x.1) :=
      PolyTM.of_eq (fun x => by cases (!x.1.2.1.isEmpty) <;> rfl)
        (PolyTM.ite_subtype hnonnil hcons hnil)
    exact PolyTM.of_eq (fun s => by cases h : s.1.1 <;> simp [step, h])
      (PolyTM.ite_subtype (f := _root_.id) (g := step) hdone htrue hfalse)
  -- 3. `bound` is `(encList e p.1 ++ p.2).length` via `PolyTM.listLength`
  have hbound : PolyTM (fun p : List α × List Bool => encList e p.1 ++ p.2) encNat
      (fun p => (encList e p.1 ++ p.2).length) :=
    PolyTM.comp
      (PolyTM.reindex (ea := fun p : List α × List Bool => encList e p.1 ++ p.2)
        (eb := _root_.id) (f := fun p => encList e p.1 ++ p.2) (fun _ => rfl))
      PolyTM.listLength
  -- 4. Loop invariant for `step^[k] (init p)`
  have hInv : ∀ (k : ℕ) (p : List α × List Bool),
      let s := step^[k] (init p)
      (s.1.2 ++ (if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2) = encList e p.1 ++ p.2) ∧
      (k ≥ p.1.length + 1 → s = ((true, encList e p.1), ([], p.2))) := by
    have hGen : ∀ (k : ℕ) (acc : List Bool) (rem : List α) (r : List Bool),
        let s := step^[k] ((false, acc), (rem, r))
        (s.1.2 ++ (if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2) =
          acc ++ (encList e rem ++ r)) ∧
        (rem.length + 1 ≤ k → s = ((true, acc ++ encList e rem), ([], r))) := by
      intro k
      induction k with
      | zero =>
        intro acc rem r
        simp
      | succ k ih =>
        intro acc rem r
        rw [Function.iterate_succ_apply]
        cases rem with
        | nil =>
          have hstep0 : step ((false, acc), ([], r)) = ((true, acc ++ [false]), ([], r)) := rfl
          rw [hstep0]
          have hfix : ∀ m, step^[m] ((true, acc ++ [false]), ([], r)) =
              ((true, acc ++ [false]), ([], r)) := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              rw [Function.iterate_succ_apply]
              have hs1 : step ((true, acc ++ [false]), ([], r)) =
                  ((true, acc ++ [false]), ([], r)) := rfl
              rw [hs1, ihm]
          rw [hfix k]
          simp [encList]
        | cons a t =>
          have hstep0 : step ((false, acc), (a :: t, r)) =
              ((false, acc ++ (true :: e a)), (t, r)) := rfl
          rw [hstep0]
          obtain ⟨h1, h2⟩ := ih (acc ++ (true :: e a)) t r
          refine ⟨?_, ?_⟩
          · rw [h1]; simp [encList, List.append_assoc]
          · intro hk
            have ht := h2 (by simp at hk; omega)
            rw [ht]; simp [encList, List.append_assoc]
    intro k p
    simpa [init] using hGen k [] p.1 p.2
  -- 5. Apply `PolyTM.iter` and project with `PolyTM.snd`
  have hIter : PolyTM (fun p : List α × List Bool => encList e p.1 ++ p.2) es
      (fun p => step^[(encList e p.1 ++ p.2).length] (init p)) := by
    refine PolyTM.iter hinit hstep hbound Polynomial.X (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
      (fun p => by simp) (fun p k _ => ?_)
    have h1 := (hInv k p).1
    have hlen := congrArg List.length h1
    rw [List.length_append] at hlen
    simp only [es, encPair_length, encBool, List.length_cons, List.length_nil,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hFinal : PolyTM (fun p : List α × List Bool => encList e p.1 ++ p.2)
      (fun p : List α × List Bool => encPair (encList e p.1) p.2) _root_.id := by
    have hsnd : PolyTM es (fun p : List Bool × List Bool => encPair p.1 p.2)
        (fun s => (s.1.2, if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2)) := by
      obtain ⟨m⟩ := PolyTM.snd (eb := encBool)
        (ec := fun q : List Bool × List Bool => encPair q.1 q.2)
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun s => ?_⟩⟩
      exact m.outputsFun (s.1.1, (s.1.2, if s.1.1 then s.2.2 else encList e s.2.1 ++ s.2.2))
    have hc := PolyTM.comp hIter hsnd
    obtain ⟨m⟩ := hc
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
    have hdone_eq : step^[(encList e p.1 ++ p.2).length] (init p) =
        ((true, encList e p.1), ([], p.2)) := by
      apply (hInv (encList e p.1 ++ p.2).length p).2
      have hge := encList_length_ge e p.1
      rw [List.length_append]
      omega
    have hout := m.outputsFun p
    simp only [Function.comp_apply] at hout
    rw [hdone_eq] at hout
    simpa using hout
  exact hFinal

/-- `encUnary` has a polynomial-time splitter (as a special case of `splitEncList`). -/
lemma splitEncUnary : HasPolySplitter encUnary := by
  have hUnit : HasPolySplitter (fun _ : Unit => ([] : List Bool)) := by
    have hp := PolyTM.pair (PolyTM.const (fun p : Unit × List Bool => [] ++ p.2) _root_.id ([] : List Bool))
      (PolyTM.id (fun p : Unit × List Bool => [] ++ p.2))
    obtain ⟨m⟩ := hp
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  refine HasPolySplitter.of_map (fun k : ℕ => List.replicate k ()) (fun k => ?_) (splitEncList hUnit)
  induction k with
  | zero => simp [encUnary, encList]
  | succ k ih =>
    simp [encUnary, encList, List.replicate_succ, ← ih]

end ConnLean
