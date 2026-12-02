import ConnLean.TM2Core

/-!
# Reading a bit-string through a finite-state transducer

A finite-state transducer with states `Q` reads a bit-string from left to right; on each bit it
moves to a new state and emits at most one symbol of a finite alphabet `T` (`transduce`).

`polyTM_precomp_transduce` builds, from a polynomial-time machine `M` that reads the transduced
string `transduce δ out q₀ (ein a) : List T`, a polynomial-time machine that reads the bit-string
`ein a` itself: the host first runs the transducer (one stack pass), moves the result onto the
input stack of `M` (a second pass), then runs `M` as a subroutine.  The transduced string is no
longer than its input, so the running time stays polynomial in `(ein a).length`.

This is used in `ConnLean/Millennium/Reverse.lean`, where the transducer turns the input
`encPair (ea x) w` of a verifier of this repository into the pair string `x # y` of
`LeanMillenniumPrizeProblems`.
-/

open Turing StateTransition

namespace ConnLean.Millennium

/-- Run a finite-state transducer: on each bit, emit at most one symbol and change state. -/
def transduce {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T) :
    Q → List Bool → List T
  | _, [] => []
  | q, b :: bs => (out q b).toList ++ transduce δ out (δ q b) bs

@[simp] lemma transduce_nil {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T) (q : Q) :
    transduce δ out q [] = [] := rfl

@[simp] lemma transduce_cons {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T)
    (q : Q) (b : Bool) (bs : List Bool) :
    transduce δ out q (b :: bs) = (out q b).toList ++ transduce δ out (δ q b) bs := rfl

lemma transduce_length_le {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T) :
    ∀ (q : Q) (bs : List Bool), (transduce δ out q bs).length ≤ bs.length
  | _, [] => by simp
  | q, b :: bs => by
    have ih := transduce_length_le δ out (δ q b) bs
    have h1 : (out q b).toList.length ≤ 1 := by cases out q b <;> simp
    simp only [transduce_cons, List.length_append, List.length_cons]
    omega

lemma transduce_append {Q T : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T) :
    ∀ (q : Q) (bs cs : List Bool),
      transduce δ out q (bs ++ cs) =
        transduce δ out q bs ++ transduce δ out (bs.foldl δ q) cs
  | _, [], _ => rfl
  | q, b :: bs, cs => by
    simp [transduce_append δ out (δ q b) bs cs]

lemma transduce_map {Q T U : Type} (δ : Q → Bool → Q) (out : Q → Bool → Option T) (g : T → U) :
    ∀ (q : Q) (bs : List Bool),
      transduce δ (fun q b => (out q b).map g) q bs = (transduce δ out q bs).map g
  | _, [] => rfl
  | q, b :: bs => by
    cases h : out q b <;> simp [h, transduce_map δ out g (δ q b) bs]

/-- Pop every bit of `src`, run one transducer step on it, and push the emitted symbol (if any)
onto `dst`; the result on `dst` is reversed. -/
def transduceRevStmt {K : Type} {Γ : K → Type} {Λ σ Q T : Type} (src dst : K)
    (toB : Γ src → Bool) (ofT : T → Γ dst) (t₀ : T)
    (δ : Q → Bool → Q) (out : Q → Bool → Option T)
    (getQ : σ → Q) (getO : σ → Option Bool) (put : Q → Option Bool → σ)
    (lLoop lNext : Λ) (vNext : σ) : TM2.Stmt Γ Λ σ :=
  .pop src (fun v o => put (getQ v) (o.map toB))
    (.branch (fun v => (getO v).isSome)
      (.branch (fun v => (out (getQ v) ((getO v).getD false)).isSome)
        (.push dst (fun v => ofT ((out (getQ v) ((getO v).getD false)).getD t₀))
          (.load (fun v => put (δ (getQ v) ((getO v).getD false)) none)
            (.goto (fun _ => lLoop))))
        (.load (fun v => put (δ (getQ v) ((getO v).getD false)) none)
          (.goto (fun _ => lLoop))))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_transduceRev {H : FinTM2} {Q T : Type} (src dst : H.K) (hne : src ≠ dst)
    (toB : H.Γ src → Bool) (ofT : T → H.Γ dst) (t₀ : T)
    (δ : Q → Bool → Q) (out : Q → Bool → Option T)
    (getQ : H.σ → Q) (getO : H.σ → Option Bool) (put : Q → Option Bool → H.σ)
    (hgq : ∀ q o, getQ (put q o) = q) (hgo : ∀ q o, getO (put q o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = transduceRevStmt src dst toB ofT t₀ δ out getQ getO put lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (q : Q) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, put q none, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst = ((transduce δ out q (xs.map toB)).map ofT).reverse ++ S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro q S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, transduceRevStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgo, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro q S hsrc
    set S₁ := Function.update (Function.update S src t) dst
      ((((out q (toB x)).toList).map ofT).reverse ++ S dst)
    have hstep : H.step ⟨some lLoop, put q none, S⟩ =
        some ⟨some lLoop, put (δ q (toB x)) none, S₁⟩ := by
      cases hp : out q (toB x) with
      | none =>
        simp only [FinTM2.step, TM2.step, hm, transduceRevStmt, TM2.stepAux, hsrc,
          List.head?_cons, Option.map_some, hgq, hgo, Option.isSome_some, Bool.cond_true,
          List.tail_cons, Option.getD_some, hp, Option.isSome_none, Bool.cond_false]
        congr 2
        funext k
        by_cases hk : k = dst
        · subst hk; simp [S₁, hp, Function.update_of_ne hne.symm]
        · simp [S₁, Function.update_of_ne hk]
      | some y =>
        simp only [FinTM2.step, TM2.step, hm, transduceRevStmt, TM2.stepAux, hsrc,
          List.head?_cons, Option.map_some, hgq, hgo, Option.isSome_some, Bool.cond_true,
          List.tail_cons, Option.getD_some, hp]
        congr 2
        funext k
        by_cases hk : k = dst
        · subst hk
          simp [S₁, hp, Function.update_of_ne hne.symm]
        · simp [S₁, Function.update_of_ne hk]
    have hS₁src : S₁ src = t := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih (δ q (toB x)) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.map_append, List.reverse_append, List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- Pop every element of `src` and push its image onto `dst` (the result is reversed); the
element is carried through the state as an `Option X`. -/
def moveRevGenStmt {K : Type} {Γ : K → Type} {Λ σ X : Type} (src dst : K)
    (toX : Γ src → X) (ofX : X → Γ dst) (x₀ : X)
    (getX : σ → Option X) (putX : Option X → σ)
    (lLoop lNext : Λ) (vNext : σ) : TM2.Stmt Γ Λ σ :=
  .pop src (fun _ o => putX (o.map toX))
    (.branch (fun v => (getX v).isSome)
      (.push dst (fun v => ofX ((getX v).getD x₀))
        (.goto (fun _ => lLoop)))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_moveRevGen {H : FinTM2} {X : Type} (src dst : H.K) (hne : src ≠ dst)
    (toX : H.Γ src → X) (ofX : X → H.Γ dst) (x₀ : X)
    (getX : H.σ → Option X) (putX : Option X → H.σ)
    (hgp : ∀ o, getX (putX o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = moveRevGenStmt src dst toX ofX x₀ getX putX lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst = (xs.map (ofX ∘ toX)).reverse ++ S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, moveRevGenStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update (Function.update S src t) dst (ofX (toX x) :: S dst)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putX (some (toX x)), S₁⟩ := by
      simp only [FinTM2.step, TM2.step, hm, moveRevGenStmt, TM2.stepAux, hsrc, List.head?_cons,
        Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      simp only [S₁, Function.update_of_ne hne.symm]
    have hS₁src : S₁ src = t := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih (putX (some (toX x))) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.map_cons, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- A polynomial-time machine on the transduced string `transduce δ out q₀ (ein a)` yields a
polynomial-time machine on the bit-string `ein a`. -/
theorem polyTM_precomp_transduce {α β Q T : Type} [Fintype Q] [Fintype T]
    (ein : α → List Bool) (δ : Q → Bool → Q) (out : Q → Bool → Option T) (q₀ : Q) (t₀ : T)
    {eb : β → List Bool} {f : α → β}
    (hM : Nonempty (Turing.TM2ComputableInPolyTime (fun a => transduce δ out q₀ (ein a)) eb f)) :
    PolyTM ein eb f := by
  obtain ⟨h⟩ := hM
  let M := h.tm
  letI : DecidableEq M.K := M.kDecidableEq
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  let K' := M.K ⊕ Unit ⊕ Unit
  let Γ' : K' → Type := Sum.elim M.Γ (Sum.elim (fun _ => Bool) (fun _ => T))
  let Λ' := M.Λ ⊕ Fin 3
  let σ' := M.σ ⊕ (Q × Option Bool) ⊕ Option T
  let getM : σ' → M.σ := fun | Sum.inl s => s | _ => M.initialState
  let getQ : σ' → Q := fun | Sum.inr (Sum.inl p) => p.1 | _ => q₀
  let getO : σ' → Option Bool := fun | Sum.inr (Sum.inl p) => p.2 | _ => none
  let put : Q → Option Bool → σ' := fun q o => Sum.inr (Sum.inl (q, o))
  let getT : σ' → Option T := fun | Sum.inr (Sum.inr o) => o | _ => none
  let putT : Option T → σ' := fun o => Sum.inr (Sum.inr o)
  let kIn : K' := Sum.inr (Sum.inl ())
  let kTmp : K' := Sum.inr (Sum.inr ())
  let l0 : Λ' := Sum.inr 0
  let l1 : Λ' := Sum.inr 1
  let l2 : Λ' := Sum.inr 2
  let v₀ : σ' := put q₀ none
  let H : FinTM2 := {
    K := K'
    k₀ := kIn
    k₁ := Sum.inl M.k₁
    Γ := Γ'
    Λ := Λ'
    main := l0
    σ := σ'
    initialState := v₀
    Γk₀Fin := (inferInstance : Fintype Bool)
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl getM Sum.inl l2 v₀ (M.m l)
      | Sum.inr 0 =>
        transduceRevStmt (Γ := Γ') kIn kTmp _root_.id _root_.id t₀ δ out getQ getO put
          l0 l1 (putT none)
      | Sum.inr 1 =>
        moveRevGenStmt (Γ := Γ') kTmp (Sum.inl M.k₀) _root_.id h.inputAlphabet.symm t₀
          getT putT l1 (Sum.inl M.main) (Sum.inl M.initialState)
      | Sum.inr 2 => .halt
  }
  let sub : Subroutine M H := {
    kMap := Sum.inl
    kMap_inj := Sum.inl_injective
    eΓ := fun _ => Equiv.refl _
    lMap := Sum.inl
    getVar := getM
    putVar := Sum.inl
    get_put := fun _ => rfl
    haltTarget := l2
    haltVar := v₀
    m_eq := fun _ => rfl
  }
  let timePoly : Polynomial ℕ := Polynomial.X + Polynomial.X + h.time + Polynomial.C 3
  have key : ∀ a, Nonempty (TM2OutputsInTime H (List.map (Equiv.refl Bool).invFun (ein a))
      (some (List.map h.outputAlphabet.invFun (eb (f a)))) (timePoly.eval (ein a).length)) := by
    intro a
    let str := transduce δ out q₀ (ein a)
    let S₀ := (initList H (List.map (Equiv.refl Bool).invFun (ein a))).stk
    have hS₀_in : S₀ kIn = ein a := by
      simp only [S₀, initList, H, dite_true]
      exact list_map_equiv_refl _
    have hS₀_oth : ∀ k, k ≠ kIn → S₀ k = [] := by
      intro k hk
      simp only [S₀, initList, H]
      simp [hk]
    have hne_in_tmp : kIn ≠ kTmp := by intro h; injection h with h; cases h
    -- Phase 0: transduce `kIn` into `kTmp`
    have hm0 : H.m l0 = transduceRevStmt (Γ := H.Γ) kIn kTmp _root_.id _root_.id t₀ δ out
        getQ getO put l0 l1 (putT none) := rfl
    obtain ⟨S₁, ⟨hrun1⟩, hS₁_in, hS₁_tmp, hS₁_oth⟩ :=
      run_transduceRev (H := H) kIn kTmp hne_in_tmp _root_.id _root_.id t₀ δ out getQ getO put
        (fun _ _ => rfl) (fun _ _ => rfl) l0 l1 (putT none) hm0 (ein a) q₀ S₀ hS₀_in
    have hS₁_tmp_eq : S₁ kTmp = str.reverse := by
      rw [hS₁_tmp, hS₀_oth kTmp hne_in_tmp.symm, List.append_nil]
      show (List.map _root_.id (transduce δ out q₀ (List.map _root_.id (ein a)))).reverse =
        str.reverse
      rw [List.map_id, List.map_id]
    -- Phase 1: move `kTmp` onto the input stack of `M`
    have hm1 : H.m l1 = moveRevGenStmt (Γ := H.Γ) kTmp (Sum.inl M.k₀) _root_.id
        h.inputAlphabet.symm t₀ getT putT l1 (Sum.inl M.main) (Sum.inl M.initialState) := rfl
    obtain ⟨S₂, ⟨hrun2⟩, hS₂_tmp, hS₂_k0, hS₂_oth⟩ :=
      run_moveRevGen (H := H) kTmp (Sum.inl M.k₀) (by simp [kTmp])
        _root_.id h.inputAlphabet.symm t₀ getT putT (fun _ => rfl)
        l1 (Sum.inl M.main) (Sum.inl M.initialState) hm1 str.reverse (putT none) S₁ hS₁_tmp_eq
    -- Phase 2: run `M`
    have hS₂_M : ∀ k, S₂ (sub.kMap k) =
        ((initList M (List.map h.inputAlphabet.invFun str)).stk k).map (sub.eΓ k) := by
      intro k
      simp only [initList, sub]
      by_cases hk : k = M.k₀
      · subst hk
        simp only [dite_true]
        rw [hS₂_k0]
        have h0 : S₁ (Sum.inl M.k₀) = [] := by
          rw [hS₁_oth _ (by simp [kIn]) (by simp [kTmp]), hS₀_oth _ (by simp [kIn])]
        rw [h0, List.append_nil, ← List.map_reverse]
        change List.map (⇑h.inputAlphabet.symm ∘ _root_.id) str.reverse.reverse = _
        rw [List.reverse_reverse]
        exact (list_map_equiv_refl _).symm
      · simp only [hk, dite_false, List.map_nil]
        have hne : (Sum.inl k : K') ≠ Sum.inl M.k₀ := fun h' => hk (Sum.inl_injective h')
        rw [hS₂_oth _ (by simp [kTmp]) hne, hS₁_oth _ (by simp [kIn]) (by simp [kTmp]),
          hS₀_oth _ (by simp [kIn])]
    obtain ⟨S₃, ⟨hrun3⟩, hS₃_M, hS₃_oth⟩ :=
      sub.run_outputsInTime (h.outputsFun a) S₂ hS₂_M
    -- Phase 3: halt
    have hstep4 : H.step ⟨some l2, v₀, S₃⟩ =
        some (haltList H (List.map h.outputAlphabet.invFun (eb (f a)))) := by
      simp only [FinTM2.step, TM2.step, H, l2, TM2.stepAux, haltList]
      congr 2
      funext k
      rcases k with k | (⟨⟩ | ⟨⟩)
      · have hM := hS₃_M k
        simp only [sub, haltList] at hM
        by_cases hk : k = M.k₁
        · subst hk
          simp only [dite_true] at hM ⊢
          exact hM.trans (list_map_equiv_refl _)
        · have hne : (Sum.inl k : K') ≠ Sum.inl M.k₁ := fun h' => hk (Sum.inl_injective h')
          simp only [hk, hne, dite_false, List.map_nil] at hM ⊢
          exact hM
      · have hne : (Sum.inr (Sum.inl ()) : K') ≠ Sum.inl M.k₁ := by simp
        simp only [hne, dite_false]
        rw [hS₃_oth _ (fun _ => by simp [sub]),
          hS₂_oth _ (by intro h; injection h with h; cases h) (by simp)]
        exact hS₁_in
      · have hne : (Sum.inr (Sum.inr ()) : K') ≠ Sum.inl M.k₁ := by simp
        simp only [hne, dite_false]
        rw [hS₃_oth _ (fun _ => by simp [sub])]
        exact hS₂_tmp
    have htot := evalsToInTime_trans hrun1
      (evalsToInTime_trans hrun2
        (evalsToInTime_trans hrun3 (evalsToInTime_of_step hstep4)))
    refine ⟨evalsToInTime_mono htot ?_⟩
    have hlen : str.length ≤ (ein a).length := transduce_length_le δ out q₀ (ein a)
    have hmono : h.time.eval (transduce δ out q₀ (ein a)).length ≤ h.time.eval (ein a).length :=
      poly_eval_mono h.time hlen
    have hstr : (transduce δ out q₀ (ein a)).length = str.length := rfl
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] at hmono ⊢
    have hg : @List.length (H.Γ kIn) (ein a) = (ein a).length := rfl
    have hi : @List.length (H.Γ kTmp) str.reverse = str.length := List.length_reverse
    rw [hg, hi]
    omega
  exact ⟨⟨⟨H, Equiv.refl _, h.outputAlphabet⟩, timePoly, fun a => Classical.choice (key a)⟩⟩

end ConnLean.Millennium
