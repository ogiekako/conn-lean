import ConnLean.TM2Core

/-!
# Reading an input over a finite alphabet through a binary expansion

A polynomial-time machine `M` that reads bit-strings can be run on inputs written over any finite
alphabet `T`, once every symbol `s : T` is replaced by one or two bits
`expandSym p1 p2 s = p1 s :: (p2 s).toList`.

`polyTM_precomp_expand` builds the host machine: it first rewrites the input stack, symbol by
symbol, into the bit-string (two stack passes), then runs `M` as a subroutine.  The host reads
`es a : List T` and outputs `eb (f a)` within a polynomial in `(es a).length`.

This is used in `ConnLean/Millennium/Bridge.lean` with `T = Bool ⊕ Option Bool`, the alphabet of
the pair strings `w#y` of `LeanMillenniumPrizeProblems`, whose expansion is `encPair`.
-/

open Turing StateTransition

namespace ConnLean.Millennium

/-- The bits that replace one input symbol. -/
def expandSym {T : Type} (p1 : T → Bool) (p2 : T → Option Bool) (s : T) : List Bool :=
  p1 s :: (p2 s).toList

lemma flatMap_expandSym_length_le {T : Type} (p1 : T → Bool) (p2 : T → Option Bool)
    (l : List T) : (l.flatMap (expandSym p1 p2)).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons s t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : (expandSym p1 p2 s).length ≤ 2 := by
      cases h : p2 s <;> simp [expandSym, h]
    omega

/-- Pop every symbol of `src` and push its expansion onto `dst` (the result is reversed). -/
def expandRevStmt {H : FinTM2} {T : Type} (src dst : H.K)
    (toT : H.Γ src → T) (p1 : T → Bool) (p2 : T → Option Bool) (ofBool : Bool → H.Γ dst)
    (getS : H.σ → Option T) (putS : Option T → H.σ)
    (lLoop lNext : H.Λ) (vNext : H.σ) : H.Stmt :=
  .pop src (fun _ o => putS (o.map toT))
    (.branch (fun v => (getS v).isSome)
      (.push dst (fun v => ofBool (((getS v).map p1).getD false))
        (.branch (fun v => ((getS v).bind p2).isSome)
          (.push dst (fun v => ofBool (((getS v).bind p2).getD false))
            (.goto (fun _ => lLoop)))
          (.goto (fun _ => lLoop))))
      (.load (fun _ => vNext) (.goto (fun _ => lNext))))

lemma run_expandRev {H : FinTM2} {T : Type} (src dst : H.K) (hne : src ≠ dst)
    (toT : H.Γ src → T) (p1 : T → Bool) (p2 : T → Option Bool) (ofBool : Bool → H.Γ dst)
    (getS : H.σ → Option T) (putS : Option T → H.σ)
    (hgp : ∀ o, getS (putS o) = o)
    (lLoop lNext : H.Λ) (vNext : H.σ)
    (hm : H.m lLoop = expandRevStmt src dst toT p1 p2 ofBool getS putS lLoop lNext vNext) :
    ∀ (xs : List (H.Γ src)) (v : H.σ) (S : ∀ k, List (H.Γ k)),
      S src = xs →
      ∃ S' : ∀ k, List (H.Γ k),
        Nonempty (EvalsToInTime H.step ⟨some lLoop, v, S⟩ (some ⟨some lNext, vNext, S'⟩)
          (xs.length + 1)) ∧
        S' src = [] ∧
        S' dst = ((xs.flatMap (fun x => expandSym p1 p2 (toT x))).map ofBool).reverse ++
          S dst ∧
        (∀ k, k ≠ src → k ≠ dst → S' k = S k) := by
  letI : DecidableEq H.K := H.kDecidableEq
  intro xs
  induction xs with
  | nil =>
    intro v S hsrc
    refine ⟨S, ⟨evalsToInTime_of_step ?_⟩, hsrc, by simp, fun _ _ _ => rfl⟩
    simp only [FinTM2.step, TM2.step, hm, expandRevStmt, TM2.stepAux, hsrc, List.head?_nil,
      Option.map_none, hgp, Option.isSome_none, Bool.cond_false, List.tail_nil]
    congr 2
    ext k
    by_cases hk : k = src
    · subst hk; simp [hsrc]
    · simp [Function.update_of_ne hk]
  | cons x t ih =>
    intro v S hsrc
    set S₁ := Function.update (Function.update S src t) dst
      (((expandSym p1 p2 (toT x)).map ofBool).reverse ++ S dst)
    have hstep : H.step ⟨some lLoop, v, S⟩ = some ⟨some lLoop, putS (some (toT x)), S₁⟩ := by
      cases hp : p2 (toT x) with
      | none =>
        simp only [FinTM2.step, TM2.step, hm, expandRevStmt, TM2.stepAux, hsrc, List.head?_cons,
          Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons,
          Option.getD_some, Option.bind_some, hp, Option.isSome_none, Bool.cond_false]
        congr 2
        simp only [S₁, expandSym, hp, Option.toList_none, List.map_cons, List.map_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          Function.update_of_ne hne.symm]
      | some b =>
        simp only [FinTM2.step, TM2.step, hm, expandRevStmt, TM2.stepAux, hsrc, List.head?_cons,
          Option.map_some, hgp, Option.isSome_some, Bool.cond_true, List.tail_cons,
          Option.getD_some, Option.bind_some, hp]
        congr 2
        funext k
        by_cases hk : k = dst
        · subst hk
          simp [S₁, expandSym, hp, Function.update_of_ne hne.symm]
        · simp [S₁, Function.update_of_ne hk]
    have hS₁src : S₁ src = t := by simp [S₁, Function.update_of_ne hne]
    obtain ⟨S', ⟨heval⟩, hsrc', hdst', hoth'⟩ := ih (putS (some (toT x))) S₁ hS₁src
    refine ⟨S', ⟨evalsToInTime_step_trans hstep heval⟩, hsrc', ?_, ?_⟩
    · rw [hdst']
      simp [S₁, List.flatMap_cons, List.map_append, List.reverse_append, List.append_assoc]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp [S₁, Function.update_of_ne hk1, Function.update_of_ne hk2]

/-- A polynomial-time machine on the bit-string `(es a).flatMap (expandSym p1 p2)` yields a
polynomial-time machine on `es a : List T` itself, for any finite alphabet `T`. -/
theorem polyTM_precomp_expand {α β T : Type} [Fintype T]
    (es : α → List T) (p1 : T → Bool) (p2 : T → Option Bool)
    {eb : β → List Bool} {f : α → β}
    (hf : PolyTM (fun a => (es a).flatMap (expandSym p1 p2)) eb f) :
    Nonempty (Turing.TM2ComputableInPolyTime es eb f) := by
  obtain ⟨h⟩ := hf
  let M := h.tm
  letI : DecidableEq M.K := M.kDecidableEq
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  letI : DecidableEq T := Classical.decEq T
  let K' := M.K ⊕ Unit ⊕ Unit
  let Γ' : K' → Type := Sum.elim M.Γ (Sum.elim (fun _ => T) (fun _ => Bool))
  let Λ' := M.Λ ⊕ Fin 3
  let σ' := M.σ ⊕ Option T ⊕ Option Bool
  let getM : σ' → M.σ := fun | Sum.inl s => s | _ => M.initialState
  let getS : σ' → Option T := fun | Sum.inr (Sum.inl o) => o | _ => none
  let putS : Option T → σ' := fun o => Sum.inr (Sum.inl o)
  let getB : σ' → Option Bool := fun | Sum.inr (Sum.inr o) => o | _ => none
  let putB : Option Bool → σ' := fun o => Sum.inr (Sum.inr o)
  let kIn : K' := Sum.inr (Sum.inl ())
  let kTmp : K' := Sum.inr (Sum.inr ())
  let l0 : Λ' := Sum.inr 0
  let l1 : Λ' := Sum.inr 1
  let l2 : Λ' := Sum.inr 2
  let v₀ : σ' := Sum.inr (Sum.inl none)
  let H : FinTM2 := {
    K := K'
    k₀ := kIn
    k₁ := Sum.inl M.k₁
    Γ := Γ'
    Λ := Λ'
    main := l0
    σ := σ'
    initialState := v₀
    Γk₀Fin := (inferInstance : Fintype T)
    m := fun
      | Sum.inl l =>
        liftStmt (Γ₂ := Γ') Sum.inl (fun _ => Equiv.refl _) Sum.inl getM Sum.inl l2 v₀ (M.m l)
      | Sum.inr 0 =>
        .pop kIn (fun _ o => putS (o.map _root_.id))
          (.branch (fun v => (getS v).isSome)
            (.push kTmp (fun v => _root_.id (((getS v).map p1).getD false))
              (.branch (fun v => ((getS v).bind p2).isSome)
                (.push kTmp (fun v => _root_.id (((getS v).bind p2).getD false))
                  (.goto (fun _ => l0)))
                (.goto (fun _ => l0))))
            (.load (fun _ => putB none) (.goto (fun _ => l1))))
      | Sum.inr 1 =>
        .pop kTmp (fun _ o => putB (o.map _root_.id))
          (.branch (fun v => (getB v).isSome)
            (.push (Sum.inl M.k₀) (fun v => h.inputAlphabet.symm ((getB v).getD false))
              (.goto fun _ => l1))
            (.load (fun _ => Sum.inl M.initialState) (.goto fun _ => Sum.inl M.main)))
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
  let timePoly : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * Polynomial.X +
    h.time.comp (Polynomial.C 2 * Polynomial.X) + Polynomial.C 3
  have key : ∀ a, Nonempty (TM2OutputsInTime H (List.map (Equiv.refl T).invFun (es a))
      (some (List.map h.outputAlphabet.invFun (eb (f a)))) (timePoly.eval (es a).length)) := by
    intro a
    let flat := (es a).flatMap (expandSym p1 p2)
    let S₀ := (initList H (List.map (Equiv.refl T).invFun (es a))).stk
    have hS₀_in : S₀ kIn = es a := by
      simp only [S₀, initList, H, dite_true]
      exact list_map_equiv_refl _
    have hS₀_oth : ∀ k, k ≠ kIn → S₀ k = [] := by
      intro k hk
      simp only [S₀, initList, H]
      simp [hk]
    -- Phase 0: expand `kIn` into `kTmp`
    have hm0 : H.m l0 = expandRevStmt (H := H) kIn kTmp _root_.id p1 p2 _root_.id getS putS
        l0 l1 (putB none) := rfl
    obtain ⟨S₁, ⟨hrun1⟩, hS₁_in, hS₁_tmp, hS₁_oth⟩ :=
      run_expandRev (H := H) kIn kTmp (by intro h; injection h with h; cases h) _root_.id p1 p2 _root_.id getS putS
        (fun _ => rfl) l0 l1 (putB none) hm0 (es a) v₀ S₀ hS₀_in
    have hS₁_tmp_eq : S₁ kTmp = flat.reverse := by
      rw [hS₁_tmp, hS₀_oth kTmp (by intro h; injection h with h; cases h), List.append_nil]
      show (List.map _root_.id flat).reverse = flat.reverse
      rw [List.map_id]
    -- Phase 1: move `kTmp` onto the input stack of `M`
    have hm1 : H.m l1 = moveRevStmt (H := H) kTmp (Sum.inl M.k₀)
        _root_.id h.inputAlphabet.symm getB putB l1 (Sum.inl M.main)
        (Sum.inl M.initialState) := rfl
    obtain ⟨S₂, ⟨hrun2⟩, hS₂_tmp, hS₂_k0, hS₂_oth⟩ :=
      run_moveRev (H := H) kTmp (Sum.inl M.k₀) (by simp [kTmp])
        _root_.id h.inputAlphabet.symm getB putB (fun _ => rfl)
        l1 (Sum.inl M.main) (Sum.inl M.initialState) hm1 flat.reverse (putB none) S₁ hS₁_tmp_eq
    -- Phase 2: run `M`
    have hS₂_M : ∀ k, S₂ (sub.kMap k) =
        ((initList M (List.map h.inputAlphabet.invFun flat)).stk k).map (sub.eΓ k) := by
      intro k
      simp only [initList, sub]
      by_cases hk : k = M.k₀
      · subst hk
        simp only [dite_true]
        rw [hS₂_k0]
        have h0 : S₁ (Sum.inl M.k₀) = [] := by
          rw [hS₁_oth _ (by simp [kIn]) (by simp [kTmp]), hS₀_oth _ (by simp [kIn])]
        rw [h0, List.append_nil, ← List.map_reverse]
        change List.map (⇑h.inputAlphabet.symm ∘ _root_.id) flat.reverse.reverse = _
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
    have hlen : flat.length ≤ 2 * (es a).length := flatMap_expandSym_length_le p1 p2 (es a)
    have hmono : h.time.eval ((es a).flatMap (expandSym p1 p2)).length ≤
        (h.time.comp (Polynomial.C 2 * Polynomial.X)).eval (es a).length := by
      rw [Polynomial.eval_comp]
      have := poly_eval_mono h.time hlen
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using this
    have hrev : flat.reverse.length = flat.length := List.length_reverse
    have hflat : ((es a).flatMap (expandSym p1 p2)).length = flat.length := rfl
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hmono ⊢
    have hg : @List.length (H.Γ kIn) (es a) = (es a).length := rfl
    have hi : @List.length (H.Γ kTmp) flat.reverse = flat.length := List.length_reverse
    rw [hg, hi]
    omega
  exact ⟨⟨⟨H, Equiv.refl _, h.outputAlphabet⟩, timePoly, fun a => Classical.choice (key a)⟩⟩

end ConnLean.Millennium
