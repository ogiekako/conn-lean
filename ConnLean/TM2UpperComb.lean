import ConnLean.TM2UpperParams

/-!
# Generic `PolyTM` & `ofCB` Combinators for `CircuitBuilder` Loops

Provides:
- `cb_fresh_wire_le_poly`: one-line linear wire-length bound for ANY polynomial gate budget.
- `rcbAll`, `rcbBuildWireArray`, `rcbBuildVecArray`, `rcbBuildIntMat`: raw loop combinators
  with generic `_extLen`, `_polyTM`, and `_ofCB` lemmas.
-/

namespace ConnLean

/-! ## Section 1: Generic Polynomial Fresh-Wire Length Bound -/

lemma natBitLen_poly_le (P : Polynomial ℕ) :
    ∃ C : ℕ, ∀ (N j : ℕ), j ≤ P.eval N → natBitLen j ≤ C * N + C := by
  -- Use `P.eval N ≤ (S + 1) * (N + 1) ^ d` where `d = P.natDegree`, `S = ∑ i ≤ d, P.coeff i`.
  let d := P.natDegree
  let S := ∑ i ∈ Finset.range (d + 1), P.coeff i
  have hPeval : ∀ N : ℕ, P.eval N ≤ (S + 1) * (N + 1) ^ d := by
    intro N
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (d + 1), P.coeff i * N ^ i
        ≤ ∑ i ∈ Finset.range (d + 1), P.coeff i * (N + 1) ^ d := by
          apply Finset.sum_le_sum; intro i hi
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          apply Nat.mul_le_mul_left
          calc N ^ i ≤ (N + 1) ^ i := Nat.pow_le_pow_left (by omega) i
            _ ≤ (N + 1) ^ d := Nat.pow_le_pow_right (by omega) hid
      _ = S * (N + 1) ^ d := (Finset.sum_mul _ _ _).symm
      _ ≤ (S + 1) * (N + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
  refine ⟨d + S + 3, fun N j hj => ?_⟩
  have h1 : j < 2 ^ ((d + 1) * (N + 1) + (S + 1)) := by
    have hpow1 : (N + 1) ^ d ≤ (2 ^ (N + 1)) ^ d := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) d
    have hpow2 : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
    have hmul : (S + 1) * (N + 1) ^ d < 2 ^ (S + 1) * (2 ^ (N + 1)) ^ d :=
      Nat.mul_lt_mul_of_lt_of_le' hpow2 hpow1 (Nat.pos_of_ne_zero (by positivity))
    rw [← pow_mul, ← pow_add] at hmul
    have hexp : S + 1 + (N + 1) * d ≤ (d + 1) * (N + 1) + (S + 1) := by nlinarith
    have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp
    have := hPeval N
    omega
  have h2 := natBitLen_le_of_lt_pow h1
  have h3 : (d + 1) * (N + 1) + (S + 1) + 1 ≤ (d + S + 3) * N + (d + S + 3) := by nlinarith
  omega

lemma cb_fresh_wire_le_poly (P : Polynomial ℕ) :
    ∃ C : ℕ, ∀ (cb₀ : RawCB) (N j : ℕ),
      (encRawCB cb₀).length ≤ N → j ≤ P.eval N →
      (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ C * N + C := by
  obtain ⟨C, hC⟩ := natBitLen_poly_le P
  refine ⟨2 * C + 8, fun cb₀ N j hcb hj => ?_⟩
  have h1 := cb_fresh_wire_le_log cb₀ j
  have h2 := hC N j hj
  nlinarith

/-- Generic `3D` wire array conversion `Fin R → Fin C → Fin W → ℕ` → `List (List (List ℕ))`. -/
def vec3ToList {R C W : ℕ} (f : Fin R → Fin C → Fin W → ℕ) : List (List (List ℕ)) :=
  (List.finRange R).map (fun r => vec2ToList (f r))

lemma vec3ToList_getD {R C W : ℕ} (f : Fin R → Fin C → Fin W → ℕ) (r : Fin R) :
    (vec3ToList f).getD r.1 [] = vec2ToList (f r) := by
  unfold vec3ToList
  rw [List.getD_eq_getElem _ _ (by simp [r.2])]
  simp only [List.getElem_map]
  have hr : (List.finRange R)[r.1]'(by simp [r.2]) = r := by ext; simp
  rw [hr]

lemma encList_list_list_getD_mem_le (M : List (List (List ℕ))) (r c : ℕ) {w : ℕ}
    (hw : w ∈ (M.getD r []).getD c []) :
    (encNat w).length ≤ (encList (encList (encList encNat)) M).length := by
  by_cases hr : r < M.length
  · rw [List.getD_eq_getElem _ _ hr] at hw
    exact le_trans (encList_list_getD_mem_le _ c hw)
      (encA_le_encList (encList (encList encNat)) (List.getElem_mem hr))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)] at hw
    simp [List.getD] at hw

/-! ## Section 2: `rcbAll` (`_extLen`, `_polyTM`, `_ofCB`) -/

def rcbAll {Ctx : Type} (step : Ctx × RawCB × ℕ → RawCB × ℕ) (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) :
    RawCB × ℕ :=
  let c0 := rcbConst cb true
  nRange.foldl (fun (st : RawCB × ℕ) i =>
    let r := step (ctx, st.1, i)
    rcbAnd r.1 st.2 r.2) c0

lemma rcbAll_extLen {Ctx : Type} {step : Ctx × RawCB × ℕ → RawCB × ℕ}
    (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) (perG Wlen : ℕ)
    (hstep : ∀ (c : RawCB) (i : ℕ), i ∈ nRange →
      (∀ j ≤ perG, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 perG (2 * Wlen + 2) ∧ (encNat (step (ctx, c, i)).2).length ≤ Wlen)
    (hw : ∀ j ≤ 1 + nRange.length * (perG + 1), (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbAll step ctx cb nRange).1 (1 + nRange.length * (perG + 1)) (2 * Wlen + 2) ∧
    (encNat (rcbAll step ctx cb nRange).2).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (st : RawCB × ℕ),
      (∀ i ∈ l, i ∈ nRange) →
      (encNat st.2).length ≤ Wlen →
      (∀ j ≤ l.length * (perG + 1), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (s : RawCB × ℕ) i => let res := step (ctx, s.1, i); rcbAnd res.1 s.2 res.2) st
      st.1.ExtLen r.1 (l.length * (perG + 1)) (2 * Wlen + 2) ∧ (encNat r.2).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st _ hw0 _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hw0⟩
    | cons i t ih =>
      intro st hsub hw0 hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * (perG + 1) = (perG + 1) + t.length * (perG + 1) := by ring
      obtain ⟨e1, w1⟩ := hstep st.1 i (hsub i List.mem_cons_self) (fun j hj => hwl j (by omega))
      obtain ⟨e2, w2⟩ := rcbAnd_extLen (step (ctx, st.1, i)).1 st.2 (step (ctx, st.1, i)).2 hw0 w1
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      have e12 := e1.trans e2
      obtain ⟨ef, wf⟩ := ih _ (fun x hx => hsub x (List.mem_cons_of_mem i hx)) w2
        (e12.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e12.trans ef; rwa [← hmul] at this, wf⟩
  obtain ⟨e0, w0⟩ := rcbConst_extLen cb true (fun j hj => hw j (by omega))
  obtain ⟨ef, wf⟩ := hgen nRange (rcbConst cb true) (fun _ h => h) w0 (e0.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e0.trans ef, wf⟩

lemma rcbAll_polyTM {Ctx : Type} {eCtx : Ctx → List Bool}
    {step : Ctx × RawCB × ℕ → RawCB × ℕ}
    (hstep : PolyTM (encProd eCtx (encProd encRawCB encNat)) (encProd encRawCB encNat) step)
    (P : Polynomial ℕ)
    (hExt : ∀ (ctx : Ctx) (c : RawCB) (i Wlen : ℕ),
      20 * (eCtx ctx).length + 20 * (encNat i).length + 40 ≤ Wlen →
      (∀ j ≤ P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 (P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
      (encNat (step (ctx, c, i)).2).length ≤ Wlen) :
    PolyTM (encProd eCtx (encProd encRawCB (encList encNat))) (encProd encRawCB encNat)
      (fun p => rcbAll step p.1 p.2.1 p.2.2) := by
  let E := encProd eCtx (encProd (encProd encRawCB encNat) encNat)
  let fstep : Ctx × (RawCB × ℕ) × ℕ → RawCB × ℕ := fun t =>
    let r := step (t.1, t.2.1.1, t.2.2)
    rcbAnd r.1 t.2.1.2 r.2
  have hfstep : PolyTM E (encProd encRawCB encNat) fstep := by
    have hctx : PolyTM E eCtx Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E encNat (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hr := PolyTM.comp (PolyTM.pair hctx (PolyTM.pair hcb hi)) hstep
    exact PolyTM.comp₂ (PolyTM.fst_of hr) (PolyTM.pair hacc (PolyTM.snd_of hr)) rcbAnd_polyTM
  obtain ⟨C, hC⟩ := cb_fresh_wire_le_poly (Polynomial.X * (P + Polynomial.C 1))
  have hfold := rcbFoldl_polyTM splitEncNat hfstep
    (Polynomial.X * (P + Polynomial.C 1))
    (Polynomial.C (2 * C + 80) * Polynomial.X + Polynomial.C (2 * C + 86))
    (Polynomial.C (C + 40) * Polynomial.X + Polynomial.C (C + 42))
    (fun ctx cb₀ s₀ l k _ => by
      set N := (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat)) (ctx, (cb₀, s₀), l)).length
      have hctx_le : (eCtx ctx).length ≤ N := left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB encNat (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hs0 : (encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB encNat (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l))
      have hlen_l : l.length ≤ N := le_trans (by have := encList_length_ge encNat l; omega) hl_enc
      set Wlen := (C + 40) * N + (C + 42)
      have hPmono : P.eval (eCtx ctx).length ≤ P.eval N := poly_eval_mono P hctx_le
      have hgen : ∀ (xs : List ℕ) (st : RawCB × ℕ),
          (∀ x ∈ xs, (encNat x).length ≤ N) →
          (encNat st.2).length ≤ Wlen →
          (∀ j ≤ xs.length * (P.eval (eCtx ctx).length + 1), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => fstep (ctx, s, i)) st
          st.1.ExtLen r.1 (xs.length * (P.eval (eCtx ctx).length + 1)) (2 * Wlen + 2) ∧ (encNat r.2).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st _ hw0 _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hw0⟩
        | cons i t ih =>
          intro st hxs hw0 hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (P.eval (eCtx ctx).length + 1) =
              (P.eval (eCtx ctx).length + 1) + t.length * (P.eval (eCtx ctx).length + 1) := by ring
          have hiN := hxs i List.mem_cons_self
          obtain ⟨e1, w1⟩ := hExt ctx st.1 i Wlen (by dsimp [Wlen]; nlinarith)
            (fun j hj => hwl j (by omega))
          obtain ⟨e2, w2⟩ := rcbAnd_extLen _ st.2 _ hw0 w1 (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have e12 := e1.trans e2
          obtain ⟨ef, wf⟩ := ih _ (fun x hx => hxs x (List.mem_cons_of_mem i hx)) w2
            (e12.fresh_shift (fun j hj => hwl j (by omega)))
          exact ⟨by have := e12.trans ef; rwa [← hmul] at this, wf⟩
      have htake_mem : ∀ x ∈ l.take k, (encNat x).length ≤ N := fun x hx =>
        le_trans (encA_le_encList encNat (List.mem_of_mem_take hx)) hl_enc
      have hfresh : ∀ j ≤ (l.take k).length * (P.eval (eCtx ctx).length + 1),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := fun j hj => by
        have hj' : j ≤ (Polynomial.X * (P + Polynomial.C 1)).eval N := by
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          simp only [List.length_take] at hj
          exact le_trans hj (Nat.mul_le_mul (by omega) (by omega))
        have := hC cb₀ N j hcb0 hj'
        dsimp [Wlen]; nlinarith
      obtain ⟨e, wf⟩ := hgen (l.take k) (cb₀, s₀) htake_mem (by dsimp [Wlen]; nlinarith) hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e ⊢
      have hgate : min k l.length * (P.eval (eCtx ctx).length + 1) ≤ N * (P.eval N + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      refine ⟨e.mono hgate (by dsimp [Wlen]; nlinarith), by dsimp [Wlen] at wf; omega⟩)
  let E0 := encProd eCtx (encProd encRawCB (encList encNat))
  have hc0 := PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd (eb := eCtx) (ec := encProd encRawCB (encList encNat))))
    (PolyTM.const E0 encBool true) rcbConst_polyTM
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat)))
      (fun p => (p.1, (rcbConst p.2.1 true, p.2.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair hc0 (PolyTM.snd_of PolyTM.snd))
  have hres := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rcbAll_ofCB {n : ℕ} {Ctx : Type} (stepRaw : Ctx × RawCB × ℕ → RawCB × ℕ) (ctx : Ctx)
    (cb : CircuitBuilder n) (N perB : ℕ)
    (spec : Fin N → (Fin n → Bool) → Bool)
    (stepCB : ∀ (i : Fin N) (c : CircuitBuilder n), cb.Extends c → CircuitBuilder.SWire c perB (spec i))
    (hstep : ∀ (i : Fin N) (c : CircuitBuilder n) (hc : cb.Extends c),
      stepRaw (ctx, ofCB c, i.1) = (ofCB (stepCB i c hc).cb', (stepCB i c hc).wire)) :
    let r := cb.sAll N perB spec stepCB
    rcbAll stepRaw ctx (ofCB cb) (List.range N) = (ofCB r.cb', r.wire) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let res := (List.range k).foldl (fun (st : RawCB × ℕ) i =>
        let r := stepRaw (ctx, st.1, i); rcbAnd r.1 st.2 r.2) (rcbConst (ofCB cb) true)
      let g := CircuitBuilder.sAll.go cb N perB spec stepCB k hk
      res = (ofCB g.cb', g.wire) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.sAll.go, CircuitBuilder.sConst]
      exact rcbConst_ofCB cb true
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      rw [CircuitBuilder.sAll.go]
      set prev := CircuitBuilder.sAll.go cb N perB spec stepCB k (by omega)
      dsimp only
      rw [hstep ⟨k, hk⟩ prev.cb' prev.ext]
      dsimp only
      unfold CircuitBuilder.sAnd
      symm
      rw [← rcbAnd_ofCB]
  unfold rcbAll CircuitBuilder.sAll
  exact hgen N le_rfl

/-! ## Section 3: `rcbBuildWireArray` (`_extLen`, `_polyTM`, `_ofCB`) -/

def rcbBuildWireArray {Ctx : Type} (step : Ctx × RawCB × ℕ → RawCB × ℕ)
    (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) : RawCB × List ℕ :=
  let r := nRange.foldl (fun (st : RawCB × List ℕ) i =>
    let res := step (ctx, st.1, i)
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbBuildWireArray_extLen {Ctx : Type} {step : Ctx × RawCB × ℕ → RawCB × ℕ}
    (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) (perG Wlen : ℕ)
    (hstep : ∀ (c : RawCB) (i : ℕ), i ∈ nRange →
      (∀ j ≤ perG, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 perG (2 * Wlen + 2) ∧ (encNat (step (ctx, c, i)).2).length ≤ Wlen)
    (hw : ∀ j ≤ nRange.length * perG, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbBuildWireArray step ctx cb nRange).1 (nRange.length * perG) (2 * Wlen + 2) ∧
    (rcbBuildWireArray step ctx cb nRange).2.length = nRange.length ∧
    ∀ w ∈ (rcbBuildWireArray step ctx cb nRange).2, (encNat w).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (c : RawCB) (acc : List ℕ),
      (∀ i ∈ l, i ∈ nRange) →
      (∀ w ∈ acc, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * perG, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List ℕ) i => let res := step (ctx, st.1, i); (res.1, res.2 :: st.2)) (c, acc)
      c.ExtLen r.1 (l.length * perG) (2 * Wlen + 2) ∧
      r.2.length = acc.length + l.length ∧
      ∀ w ∈ r.2, (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro c acc _ hm _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, trivial, hm⟩
    | cons i t ih =>
      intro c acc hsub hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * perG = perG + t.length * perG := by ring
      obtain ⟨e1, w1⟩ := hstep c i (hsub i List.mem_cons_self) (fun j hj => hwl j (by omega))
      obtain ⟨e2, hl, hm2⟩ := ih (step (ctx, c, i)).1 ((step (ctx, c, i)).2 :: acc)
        (fun x hx => hsub x (List.mem_cons_of_mem i hx))
        (fun w hw' => by rcases List.mem_cons.mp hw' with rfl | hw''; exact w1; exact hm w hw'')
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      dsimp only at hl ⊢
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by simp only [List.length_cons] at hl; omega, hm2⟩
  obtain ⟨e, hl, hm⟩ := hgen nRange cb [] (fun _ h => h) (fun _ h => by cases h) hw
  dsimp only at hl hm
  exact ⟨e, by simp only [rcbBuildWireArray, List.length_reverse, List.length_nil] at hl ⊢; omega,
    fun w hw' => hm w (by simpa [rcbBuildWireArray] using hw')⟩

lemma rcbBuildWireArray_polyTM {Ctx : Type} {eCtx : Ctx → List Bool}
    {step : Ctx × RawCB × ℕ → RawCB × ℕ}
    (hstep : PolyTM (encProd eCtx (encProd encRawCB encNat)) (encProd encRawCB encNat) step)
    (P : Polynomial ℕ)
    (hExt : ∀ (ctx : Ctx) (c : RawCB) (i Wlen : ℕ),
      20 * (eCtx ctx).length + 20 * (encNat i).length + 40 ≤ Wlen →
      (∀ j ≤ P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 (P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
      (encNat (step (ctx, c, i)).2).length ≤ Wlen) :
    PolyTM (encProd eCtx (encProd encRawCB (encList encNat))) (encProd encRawCB (encList encNat))
      (fun p => rcbBuildWireArray step p.1 p.2.1 p.2.2) := by
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let fstep : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let r := step (t.1, t.2.1.1, t.2.2)
    (r.1, r.2 :: t.2.1.2)
  have hfstep : PolyTM E (encProd encRawCB (encList encNat)) fstep := by
    have hctx : PolyTM E eCtx Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hr := PolyTM.comp (PolyTM.pair hctx (PolyTM.pair hcb hi)) hstep
    exact PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hacc (PolyTM.listCons encNat))
  obtain ⟨C, hC⟩ := cb_fresh_wire_le_poly (Polynomial.X * P)
  have hfold := rcbFoldl_polyTM splitEncNat hfstep
    (Polynomial.X * P)
    (Polynomial.C (2 * C + 80) * Polynomial.X + Polynomial.C (2 * C + 86))
    (Polynomial.C (C + 40) * Polynomial.X * Polynomial.X + Polynomial.C (C + 44) * Polynomial.X + Polynomial.C 4)
    (fun ctx cb₀ s₀ l k _ => by
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (ctx, (cb₀, s₀), l)).length
      have hctx_le : (eCtx ctx).length ≤ N := left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l))
      have hlen_l : l.length ≤ N := le_trans (by have := encList_length_ge encNat l; omega) hl_enc
      set Wlen := (C + 40) * N + (C + 42)
      have hPmono : P.eval (eCtx ctx).length ≤ P.eval N := poly_eval_mono P hctx_le
      have hgen : ∀ (xs : List ℕ) (c : RawCB) (acc : List ℕ),
          (∀ x ∈ xs, (encNat x).length ≤ N) →
          (∀ j ≤ xs.length * P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => fstep (ctx, s, i)) (c, acc)
          c.ExtLen r.1 (xs.length * P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
          (encList encNat r.2).length ≤ (encList encNat acc).length + xs.length * (Wlen + 1) := by
        intro xs
        induction xs with
        | nil => intro c acc _ _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, le_rfl⟩
        | cons i t ih =>
          intro c acc hxs hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * P.eval (eCtx ctx).length =
              P.eval (eCtx ctx).length + t.length * P.eval (eCtx ctx).length := by ring
          have hiN := hxs i List.mem_cons_self
          obtain ⟨e1, w1⟩ := hExt ctx c i Wlen (by dsimp [Wlen]; nlinarith)
            (fun j hj => hwl j (by omega))
          obtain ⟨e2, hlist⟩ := ih (step (ctx, c, i)).1 ((step (ctx, c, i)).2 :: acc)
            (fun x hx => hxs x (List.mem_cons_of_mem i hx))
            (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have hcons : (encList encNat ((step (ctx, c, i)).2 :: acc)).length ≤ (encList encNat acc).length + (Wlen + 1) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul2 : (t.length + 1) * (Wlen + 1) = t.length * (Wlen + 1) + (Wlen + 1) := by ring
          dsimp only [fstep] at hlist ⊢
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega⟩
      have htake_mem : ∀ x ∈ l.take k, (encNat x).length ≤ N := fun x hx =>
        le_trans (encA_le_encList encNat (List.mem_of_mem_take hx)) hl_enc
      have hfresh : ∀ j ≤ (l.take k).length * P.eval (eCtx ctx).length,
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := fun j hj => by
        have hj' : j ≤ (Polynomial.X * P).eval N := by
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          simp only [List.length_take] at hj
          exact le_trans hj (Nat.mul_le_mul (by omega) hPmono)
        have := hC cb₀ N j hcb0 hj'
        dsimp [Wlen]; nlinarith
      obtain ⟨e, hlist⟩ := hgen (l.take k) cb₀ s₀ htake_mem hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hlist ⊢
      have hgate : min k l.length * P.eval (eCtx ctx).length ≤ N * P.eval N := Nat.mul_le_mul (by omega) hPmono
      have hmul : min k l.length * (Wlen + 1) ≤ N * ((C + 40) * N + (C + 43)) :=
        Nat.mul_le_mul (by omega) (by dsimp [Wlen]; omega)
      refine ⟨e.mono hgate (by dsimp [Wlen]; nlinarith), by nlinarith⟩)
  let E0 := encProd eCtx (encProd encRawCB (encList encNat))
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => (p.1, ((p.2.1, []), p.2.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.listNil E0 encNat))
      (PolyTM.snd_of PolyTM.snd))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse splitEncNat)))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbBuildWireArray_ofCB {n : ℕ} {Ctx : Type} (stepRaw : Ctx × RawCB × ℕ → RawCB × ℕ) (ctx : Ctx)
    (cb : CircuitBuilder n) (N perB : ℕ)
    (spec : Fin N → (Fin n → Bool) → Bool)
    (stepCB : ∀ (i : Fin N) (c : CircuitBuilder n), cb.Extends c → CircuitBuilder.SWire c perB (spec i))
    (hstep : ∀ (i : Fin N) (c : CircuitBuilder n) (hc : cb.Extends c),
      stepRaw (ctx, ofCB c, i.1) = (ofCB (stepCB i c hc).cb', (stepCB i c hc).wire)) :
    let r := PolyWit.sBuildWireArray cb N perB spec stepCB
    rcbBuildWireArray stepRaw ctx (ofCB cb) (List.range N) = (ofCB r.cb', vecToList r.wires) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let res := (List.range k).foldl (fun (st : RawCB × List ℕ) i =>
        let r := stepRaw (ctx, st.1, i); (r.1, r.2 :: st.2)) (ofCB cb, [])
      let g := PolyWit.sBuildWireArray.go cb N perB spec stepCB k hk
      res = (ofCB g.cb', (vecToList g.wires).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [PolyWit.sBuildWireArray.go, vecToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev, PolyWit.sBuildWireArray.go]
      set prev := PolyWit.sBuildWireArray.go cb N perB spec stepCB k (by omega)
      dsimp only
      rw [hstep ⟨k, hk⟩ prev.cb' prev.ext]
      dsimp only
      congr 1
      rw [vecToList_snoc, List.reverse_append]; rfl
  unfold rcbBuildWireArray PolyWit.sBuildWireArray
  dsimp only
  rw [hgen N le_rfl, List.reverse_reverse]

/-! ## Section 4: `rcbBuildVecArray` (`_extLen`, `_polyTM`, `_ofCB`) -/

def rcbBuildVecArray {Ctx : Type} (step : Ctx × RawCB × ℕ → RawCB × List ℕ)
    (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) : RawCB × List (List ℕ) :=
  let r := nRange.foldl (fun (st : RawCB × List (List ℕ)) i =>
    let res := step (ctx, st.1, i)
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbBuildVecArray_extLen {Ctx : Type} {step : Ctx × RawCB × ℕ → RawCB × List ℕ}
    (ctx : Ctx) (cb : RawCB) (nRange : List ℕ) (perG W Wlen : ℕ)
    (hstep : ∀ (c : RawCB) (i : ℕ), i ∈ nRange →
      (∀ j ≤ perG, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 perG (2 * Wlen + 2) ∧
      (step (ctx, c, i)).2.length = W ∧
      ∀ w ∈ (step (ctx, c, i)).2, (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ nRange.length * perG, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbBuildVecArray step ctx cb nRange).1 (nRange.length * perG) (2 * Wlen + 2) ∧
    (rcbBuildVecArray step ctx cb nRange).2.length = nRange.length ∧
    (∀ v ∈ (rcbBuildVecArray step ctx cb nRange).2, v.length = W ∧ ∀ w ∈ v, (encNat w).length ≤ Wlen) := by
  have hgen : ∀ (l : List ℕ) (c : RawCB) (acc : List (List ℕ)),
      (∀ i ∈ l, i ∈ nRange) →
      (∀ v ∈ acc, v.length = W ∧ ∀ w ∈ v, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * perG, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List (List ℕ)) i => let res := step (ctx, st.1, i); (res.1, res.2 :: st.2)) (c, acc)
      c.ExtLen r.1 (l.length * perG) (2 * Wlen + 2) ∧
      r.2.length = acc.length + l.length ∧
      ∀ v ∈ r.2, v.length = W ∧ ∀ w ∈ v, (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro c acc _ hm _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, trivial, hm⟩
    | cons i t ih =>
      intro c acc hsub hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * perG = perG + t.length * perG := by ring
      obtain ⟨e1, hl1, hm1⟩ := hstep c i (hsub i List.mem_cons_self) (fun j hj => hwl j (by omega))
      obtain ⟨e2, hl, hm2⟩ := ih (step (ctx, c, i)).1 ((step (ctx, c, i)).2 :: acc)
        (fun x hx => hsub x (List.mem_cons_of_mem i hx))
        (fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exact ⟨hl1, hm1⟩; exact hm v hv')
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      dsimp only at hl ⊢
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by simp only [List.length_cons] at hl; omega, hm2⟩
  obtain ⟨e, hl, hm⟩ := hgen nRange cb [] (fun _ h => h) (fun _ h => by cases h) hw
  dsimp only at hl hm
  exact ⟨e, by simp only [rcbBuildVecArray, List.length_reverse, List.length_nil] at hl ⊢; omega,
    fun v hv => hm v (by simpa [rcbBuildVecArray] using hv)⟩

lemma rcbBuildVecArray_polyTM {Ctx : Type} {eCtx : Ctx → List Bool}
    {step : Ctx × RawCB × ℕ → RawCB × List ℕ}
    (hstep : PolyTM (encProd eCtx (encProd encRawCB encNat)) (encProd encRawCB (encList encNat)) step)
    (P Q : Polynomial ℕ)
    (hExt : ∀ (ctx : Ctx) (c : RawCB) (i Wlen : ℕ),
      20 * (eCtx ctx).length + 20 * (encNat i).length + 40 ≤ Wlen →
      (∀ j ≤ P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step (ctx, c, i)).1 (P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
      (step (ctx, c, i)).2.length ≤ Q.eval (eCtx ctx).length ∧
      ∀ w ∈ (step (ctx, c, i)).2, (encNat w).length ≤ Wlen) :
    PolyTM (encProd eCtx (encProd encRawCB (encList encNat))) (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray step p.1 p.2.1 p.2.2) := by
  let E := encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) encNat)
  let fstep : Ctx × (RawCB × List (List ℕ)) × ℕ → RawCB × List (List ℕ) := fun t =>
    let r := step (t.1, t.2.1.1, t.2.2)
    (r.1, r.2 :: t.2.1.2)
  have hfstep : PolyTM E (encProd encRawCB (encList (encList encNat))) fstep := by
    have hctx : PolyTM E eCtx Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList (encList encNat)) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hr := PolyTM.comp (PolyTM.pair hctx (PolyTM.pair hcb hi)) hstep
    exact PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hacc (PolyTM.listCons (encList encNat)))
  obtain ⟨C, hC⟩ := cb_fresh_wire_le_poly (Polynomial.X * P)
  have hfold := rcbFoldl_polyTM splitEncNat hfstep
    (Polynomial.X * P)
    (Polynomial.C (2 * C + 80) * Polynomial.X + Polynomial.C (2 * C + 86))
    (Polynomial.X + Polynomial.X * (Q * (Polynomial.C (C + 40) * Polynomial.X + Polynomial.C (C + 43)) + Polynomial.C 2))
    (fun ctx cb₀ s₀ l k _ => by
      set N := (encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) (encList encNat)) (ctx, (cb₀, s₀), l)).length
      have hctx_le : (eCtx ctx).length ≤ N := left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hs0 : (encList (encList encNat) s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l))
      have hlen_l : l.length ≤ N := le_trans (by have := encList_length_ge encNat l; omega) hl_enc
      set Wlen := (C + 40) * N + (C + 42)
      have hPmono : P.eval (eCtx ctx).length ≤ P.eval N := poly_eval_mono P hctx_le
      have hQmono : Q.eval (eCtx ctx).length ≤ Q.eval N := poly_eval_mono Q hctx_le
      have hgen : ∀ (xs : List ℕ) (c : RawCB) (acc : List (List ℕ)),
          (∀ x ∈ xs, (encNat x).length ≤ N) →
          (∀ j ≤ xs.length * P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => fstep (ctx, s, i)) (c, acc)
          c.ExtLen r.1 (xs.length * P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
          (encList (encList encNat) r.2).length ≤
            (encList (encList encNat) acc).length + xs.length * (Q.eval N * (Wlen + 1) + 2) := by
        intro xs
        induction xs with
        | nil => intro c acc _ _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, le_rfl⟩
        | cons i t ih =>
          intro c acc hxs hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * P.eval (eCtx ctx).length =
              P.eval (eCtx ctx).length + t.length * P.eval (eCtx ctx).length := by ring
          have hiN := hxs i List.mem_cons_self
          obtain ⟨e1, hl1, hm1⟩ := hExt ctx c i Wlen (by dsimp [Wlen]; nlinarith)
            (fun j hj => hwl j (by omega))
          obtain ⟨e2, hlist⟩ := ih (step (ctx, c, i)).1 ((step (ctx, c, i)).2 :: acc)
            (fun x hx => hxs x (List.mem_cons_of_mem i hx))
            (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have hbd := encList_length_le_of_bound encNat _ Wlen hm1
          have hq : (step (ctx, c, i)).2.length * (Wlen + 1) ≤ Q.eval N * (Wlen + 1) :=
            Nat.mul_le_mul_right _ (le_trans hl1 hQmono)
          have hcons : (encList (encList encNat) ((step (ctx, c, i)).2 :: acc)).length ≤
              (encList (encList encNat) acc).length + (Q.eval N * (Wlen + 1) + 2) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul2 : (t.length + 1) * (Q.eval N * (Wlen + 1) + 2) =
              t.length * (Q.eval N * (Wlen + 1) + 2) + (Q.eval N * (Wlen + 1) + 2) := by ring
          dsimp only [fstep] at hlist ⊢
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega⟩
      have htake_mem : ∀ x ∈ l.take k, (encNat x).length ≤ N := fun x hx =>
        le_trans (encA_le_encList encNat (List.mem_of_mem_take hx)) hl_enc
      have hfresh : ∀ j ≤ (l.take k).length * P.eval (eCtx ctx).length,
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := fun j hj => by
        have hj' : j ≤ (Polynomial.X * P).eval N := by
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          simp only [List.length_take] at hj
          exact le_trans hj (Nat.mul_le_mul (by omega) hPmono)
        have := hC cb₀ N j hcb0 hj'
        dsimp [Wlen]; nlinarith
      obtain ⟨e, hlist⟩ := hgen (l.take k) cb₀ s₀ htake_mem hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hlist ⊢
      have hgate : min k l.length * P.eval (eCtx ctx).length ≤ N * P.eval N := Nat.mul_le_mul (by omega) hPmono
      have hW1 : Wlen + 1 = (C + 40) * N + (C + 43) := by dsimp [Wlen]; omega
      have hmul : min k l.length * (Q.eval N * (Wlen + 1) + 2) ≤
          N * (Q.eval N * ((C + 40) * N + (C + 43)) + 2) := by
        rw [hW1]; exact Nat.mul_le_mul (by omega) le_rfl
      refine ⟨e.mono hgate (by dsimp [Wlen]; nlinarith), by omega⟩)
  let E0 := encProd eCtx (encProd encRawCB (encList encNat))
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) (encList encNat)))
      (fun p => (p.1, ((p.2.1, []), p.2.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.listNil E0 (encList encNat)))
      (PolyTM.snd_of PolyTM.snd))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse (splitEncList splitEncNat))))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbBuildVecArray_ofCB {n : ℕ} {Ctx : Type} (stepRaw : Ctx × RawCB × ℕ → RawCB × List ℕ) (ctx : Ctx)
    (cb : CircuitBuilder n) (N W perB : ℕ)
    (spec : Fin N → (Fin n → Bool) → ℕ)
    (stepCB : ∀ (i : Fin N) (c : CircuitBuilder n), cb.Extends c → CircuitBuilder.SVec c W perB (spec i))
    (hstep : ∀ (i : Fin N) (c : CircuitBuilder n) (hc : cb.Extends c),
      stepRaw (ctx, ofCB c, i.1) = (ofCB (stepCB i c hc).cb', vecToList (stepCB i c hc).wires)) :
    let r := cb.sBuildVecArray N W perB spec stepCB
    rcbBuildVecArray stepRaw ctx (ofCB cb) (List.range N) = (ofCB r.cb', vec2ToList r.wires) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let res := (List.range k).foldl (fun (st : RawCB × List (List ℕ)) i =>
        let r := stepRaw (ctx, st.1, i); (r.1, r.2 :: st.2)) (ofCB cb, [])
      let g := CircuitBuilder.sBuildVecArray.go cb N W perB spec stepCB k hk
      res = (ofCB g.cb', (vec2ToList g.wires).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.sBuildVecArray.go, vec2ToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev, CircuitBuilder.sBuildVecArray.go]
      set prev := CircuitBuilder.sBuildVecArray.go cb N W perB spec stepCB k (by omega)
      dsimp only
      rw [hstep ⟨k, hk⟩ prev.cb' prev.ext]
      dsimp only
      congr 1
      have hsnoc : vec2ToList (fun j : Fin (k + 1) => if h : j.1 < k then prev.wires ⟨j.1, h⟩ else (stepCB ⟨k, hk⟩ prev.cb' prev.ext).wires) =
          vec2ToList prev.wires ++ [vecToList (stepCB ⟨k, hk⟩ prev.cb' prev.ext).wires] := by
        apply List.ext_getElem
        · simp [vec2ToList]
        · intro i h1 _
          simp only [vec2ToList, List.length_map, List.length_finRange] at h1
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [vec2ToList, hik])]; simp [vec2ToList, hik]
          · have heq : i = k := by omega
            subst heq
            rw [List.getElem_append_right (by simp [vec2ToList])]
            simp [vec2ToList]
      rw [hsnoc, List.reverse_append]; rfl
  unfold rcbBuildVecArray CircuitBuilder.sBuildVecArray
  dsimp only
  rw [hgen N le_rfl, List.reverse_reverse]

/-! ## Section 5: `rcbBuildIntMat` (`_polyTM`, `_ofCB`) -/

def rcbBuildIntMat {Ctx : Type} (step : (Ctx × ℕ) × RawCB × ℕ → RawCB × List ℕ)
    (ctx : Ctx) (cb : RawCB) (rRange cRange : List ℕ) : RawCB × List (List (List ℕ)) :=
  let r := rRange.foldl (fun (st : RawCB × List (List (List ℕ))) row =>
    let res := rcbBuildVecArray step (ctx, row) st.1 cRange
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbBuildIntMat_polyTM {Ctx : Type} {eCtx : Ctx → List Bool}
    {step : (Ctx × ℕ) × RawCB × ℕ → RawCB × List ℕ}
    (hstep : PolyTM (encProd (encProd eCtx encNat) (encProd encRawCB encNat)) (encProd encRawCB (encList encNat)) step)
    (P Q : Polynomial ℕ)
    (hExt : ∀ (ctx : Ctx) (row : ℕ) (c : RawCB) (col Wlen : ℕ),
      20 * (eCtx ctx).length + 20 * (encNat row).length + 20 * (encNat col).length + 40 ≤ Wlen →
      (∀ j ≤ P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
      c.ExtLen (step ((ctx, row), c, col)).1 (P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
      (step ((ctx, row), c, col)).2.length ≤ Q.eval (eCtx ctx).length ∧
      ∀ w ∈ (step ((ctx, row), c, col)).2, (encNat w).length ≤ Wlen) :
    PolyTM (encProd (encProd eCtx (encList encNat)) (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList (encList encNat))))
      (fun p => rcbBuildIntMat step p.1.1 p.2.1 p.2.2 p.1.2) := by
  let Ctx2 := Ctx × List ℕ
  let eCtx2 : Ctx2 → List Bool := encProd eCtx (encList encNat)
  let E := encProd eCtx2 (encProd (encProd encRawCB (encList (encList (encList encNat)))) encNat)
  let fstep : Ctx2 × (RawCB × List (List (List ℕ))) × ℕ → RawCB × List (List (List ℕ)) := fun t =>
    let r := rcbBuildVecArray step (t.1.1, t.2.2) t.2.1.1 t.1.2
    (r.1, r.2 :: t.2.1.2)
  have hrow : PolyTM (encProd (encProd eCtx encNat) (encProd encRawCB (encList encNat)))
      (encProd encRawCB (encList (encList encNat)))
      (fun p => rcbBuildVecArray step p.1 p.2.1 p.2.2) :=
    rcbBuildVecArray_polyTM hstep P Q (fun cr c col Wlen hW hwf => by
      have hc : (eCtx cr.1).length + (encNat cr.2).length ≤ (encProd eCtx encNat cr).length := by
        rw [encProd_length]; omega
      have hPmono : P.eval (eCtx cr.1).length ≤ P.eval (encProd eCtx encNat cr).length :=
        poly_eval_mono P (left_le_encProd_length eCtx encNat cr)
      have hQmono : Q.eval (eCtx cr.1).length ≤ Q.eval (encProd eCtx encNat cr).length :=
        poly_eval_mono Q (left_le_encProd_length eCtx encNat cr)
      obtain ⟨e, hl, hm⟩ := hExt cr.1 cr.2 c col Wlen (by omega) (fun j hj => hwf j (le_trans hj hPmono))
      exact ⟨e.mono hPmono le_rfl, le_trans hl hQmono, hm⟩)
  have hfstep : PolyTM E (encProd encRawCB (encList (encList (encList encNat)))) fstep := by
    have hctx : PolyTM E eCtx (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hcR : PolyTM E (encList encNat) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList (encList (encList encNat))) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hrowIdx : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hr := PolyTM.comp (PolyTM.pair (PolyTM.pair hctx hrowIdx) (PolyTM.pair hcb hcR)) hrow
    exact PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hacc (PolyTM.listCons (encList (encList encNat))))
  obtain ⟨C, hC⟩ := cb_fresh_wire_le_poly (Polynomial.X * (Polynomial.X * P))
  have hfold := rcbFoldl_polyTM splitEncNat hfstep
    (Polynomial.X * (Polynomial.X * P))
    (Polynomial.C (2 * C + 120) * Polynomial.X + Polynomial.C (2 * C + 126))
    (Polynomial.X + Polynomial.X * (Polynomial.X * (Q * (Polynomial.C (C + 60) * Polynomial.X + Polynomial.C (C + 63)) + Polynomial.C 2) + Polynomial.C 2))
    (fun ctx2 cb₀ s₀ l k _ => by
      rcases ctx2 with ⟨ctx, cRange⟩
      set N := (encProd eCtx2 (encProd (encProd encRawCB (encList (encList (encList encNat)))) (encList encNat))
        ((ctx, cRange), (cb₀, s₀), l)).length
      have hctx_le : (eCtx ctx).length ≤ N :=
        le_trans (left_le_encProd_length eCtx _ (ctx, cRange)) (left_le_encProd_length eCtx2 _ ((ctx, cRange), (cb₀, s₀), l))
      have hcR_enc : (encList encNat cRange).length ≤ N :=
        le_trans (right_le_encProd_length eCtx _ (ctx, cRange)) (left_le_encProd_length eCtx2 _ ((ctx, cRange), (cb₀, s₀), l))
      have hlen_cR : cRange.length ≤ N := le_trans (by have := encList_length_ge encNat cRange; omega) hcR_enc
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx2 _ ((ctx, cRange), (cb₀, s₀), l)))
      have hs0 : (encList (encList (encList encNat)) s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx2 _ ((ctx, cRange), (cb₀, s₀), l)))
      have hl_enc : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length _ _ ((cb₀, s₀), l)) (right_le_encProd_length eCtx2 _ ((ctx, cRange), (cb₀, s₀), l))
      have hlen_l : l.length ≤ N := le_trans (by have := encList_length_ge encNat l; omega) hl_enc
      set Wlen := (C + 60) * N + (C + 62)
      have hPmono : P.eval (eCtx ctx).length ≤ P.eval N := poly_eval_mono P hctx_le
      have hQmono : Q.eval (eCtx ctx).length ≤ Q.eval N := poly_eval_mono Q hctx_le
      have hrow_ext : ∀ (row : ℕ) (c : RawCB),
          (encNat row).length ≤ N →
          (∀ j ≤ cRange.length * P.eval (eCtx ctx).length, (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
          let r := rcbBuildVecArray step (ctx, row) c cRange
          c.ExtLen r.1 (cRange.length * P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
          (encList (encList encNat) r.2).length ≤ 1 + cRange.length * (Q.eval N * (Wlen + 1) + 2) := by
        intro row c hrow_le hwf
        have hinner : ∀ (ys : List ℕ) (c' : RawCB) (acc : List (List ℕ)),
            (∀ y ∈ ys, (encNat y).length ≤ N) →
            (∀ j ≤ ys.length * P.eval (eCtx ctx).length, (encNat (c'.1.1 + c'.1.2 + j)).length ≤ Wlen) →
            let r := ys.foldl (fun (st : RawCB × List (List ℕ)) col =>
              let res := step ((ctx, row), st.1, col); (res.1, res.2 :: st.2)) (c', acc)
            c'.ExtLen r.1 (ys.length * P.eval (eCtx ctx).length) (2 * Wlen + 2) ∧
            (encList (encList encNat) r.2).length ≤ (encList (encList encNat) acc).length + ys.length * (Q.eval N * (Wlen + 1) + 2) := by
          intro ys
          induction ys with
          | nil => intro c' acc _ _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c' _, le_rfl⟩
          | cons col t ih =>
            intro c' acc hys hwl
            simp only [List.foldl_cons, List.length_cons] at hwl ⊢
            have hmul : (t.length + 1) * P.eval (eCtx ctx).length =
                P.eval (eCtx ctx).length + t.length * P.eval (eCtx ctx).length := by ring
            have hcolN := hys col List.mem_cons_self
            obtain ⟨e1, hl1, hm1⟩ := hExt ctx row c' col Wlen (by dsimp [Wlen]; nlinarith) (fun j hj => hwl j (by omega))
            obtain ⟨e2, hlist⟩ := ih (step ((ctx, row), c', col)).1 ((step ((ctx, row), c', col)).2 :: acc)
              (fun y hy => hys y (List.mem_cons_of_mem col hy)) (e1.fresh_shift (fun j hj => hwl j (by omega)))
            have hbd := encList_length_le_of_bound encNat _ Wlen hm1
            have hq : (step ((ctx, row), c', col)).2.length * (Wlen + 1) ≤ Q.eval N * (Wlen + 1) :=
              Nat.mul_le_mul_right _ (le_trans hl1 hQmono)
            have hcons : (encList (encList encNat) ((step ((ctx, row), c', col)).2 :: acc)).length ≤
                (encList (encList encNat) acc).length + (Q.eval N * (Wlen + 1) + 2) := by
              simp only [encList, List.length_cons, List.length_append]; omega
            have hmul2 : (t.length + 1) * (Q.eval N * (Wlen + 1) + 2) =
                t.length * (Q.eval N * (Wlen + 1) + 2) + (Q.eval N * (Wlen + 1) + 2) := by ring
            dsimp only at hlist ⊢
            exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega⟩
        obtain ⟨e, hlist⟩ := hinner cRange c [] (fun y hy =>
          le_trans (encA_le_encList encNat hy) hcR_enc) hwf
        refine ⟨e, ?_⟩
        unfold rcbBuildVecArray; dsimp only
        rw [encList_rev_len]
        simpa [encList] using hlist
      have hgen : ∀ (xs : List ℕ) (c : RawCB) (acc : List (List (List ℕ))),
          (∀ x ∈ xs, (encNat x).length ≤ N) →
          (∀ j ≤ xs.length * (cRange.length * P.eval (eCtx ctx).length), (encNat (c.1.1 + c.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => fstep ((ctx, cRange), s, i)) (c, acc)
          c.ExtLen r.1 (xs.length * (cRange.length * P.eval (eCtx ctx).length)) (2 * Wlen + 2) ∧
          (encList (encList (encList encNat)) r.2).length ≤
            (encList (encList (encList encNat)) acc).length +
            xs.length * (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) := by
        intro xs
        induction xs with
        | nil => intro c acc _ _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl c _, le_rfl⟩
        | cons row t ih =>
          intro c acc hxs hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (cRange.length * P.eval (eCtx ctx).length) =
              (cRange.length * P.eval (eCtx ctx).length) + t.length * (cRange.length * P.eval (eCtx ctx).length) := by ring
          obtain ⟨e1, hlen1⟩ := hrow_ext row c (hxs row List.mem_cons_self) (fun j hj => hwl j (by omega))
          obtain ⟨e2, hlist⟩ := ih (rcbBuildVecArray step (ctx, row) c cRange).1
            ((rcbBuildVecArray step (ctx, row) c cRange).2 :: acc)
            (fun x hx => hxs x (List.mem_cons_of_mem row hx)) (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have hcons : (encList (encList (encList encNat)) ((rcbBuildVecArray step (ctx, row) c cRange).2 :: acc)).length ≤
              (encList (encList (encList encNat)) acc).length + (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul2 : (t.length + 1) * (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) =
              t.length * (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) +
              (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) := by ring
          dsimp only [fstep] at hlist ⊢
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega⟩
      have htake_mem : ∀ x ∈ l.take k, (encNat x).length ≤ N := fun x hx =>
        le_trans (encA_le_encList encNat (List.mem_of_mem_take hx)) hl_enc
      have hfresh : ∀ j ≤ (l.take k).length * (cRange.length * P.eval (eCtx ctx).length),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := fun j hj => by
        have hj' : j ≤ (Polynomial.X * (Polynomial.X * P)).eval N := by
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          simp only [List.length_take] at hj
          exact le_trans hj (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hlen_cR hPmono))
        have := hC cb₀ N j hcb0 hj'
        dsimp [Wlen]; nlinarith
      obtain ⟨e, hlist⟩ := hgen (l.take k) cb₀ s₀ htake_mem hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hlist ⊢
      have hgate : min k l.length * (cRange.length * P.eval (eCtx ctx).length) ≤ N * (N * P.eval N) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hlen_cR hPmono)
      have hW1 : Wlen + 1 = (C + 60) * N + (C + 63) := by dsimp [Wlen]; omega
      have hmul1 : cRange.length * (Q.eval N * (Wlen + 1) + 2) ≤ N * (Q.eval N * ((C + 60) * N + (C + 63)) + 2) := by
        rw [hW1]; exact Nat.mul_le_mul hlen_cR le_rfl
      have hmul2 : min k l.length * (cRange.length * (Q.eval N * (Wlen + 1) + 2) + 2) ≤
          N * (N * (Q.eval N * ((C + 60) * N + (C + 63)) + 2) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      refine ⟨e.mono hgate (by dsimp [Wlen]; nlinarith), by omega⟩)
  let E0 := encProd eCtx2 (encProd encRawCB (encList encNat))
  have hprep : PolyTM E0 (encProd eCtx2 (encProd (encProd encRawCB (encList (encList (encList encNat)))) (encList encNat)))
      (fun p => (p.1, ((p.2.1, []), p.2.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.listNil E0 (encList (encList encNat))))
      (PolyTM.snd_of PolyTM.snd))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse (splitEncList (splitEncList splitEncNat)))))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbBuildIntMat_ofCB {n : ℕ} {Ctx : Type} (stepRaw : (Ctx × ℕ) × RawCB × ℕ → RawCB × List ℕ) (ctx : Ctx)
    (cb : CircuitBuilder n) (R C W perB : ℕ)
    (spec : Fin R → Fin C → (Fin n → Bool) → ℤ)
    (f : (r : Fin R) → (c : Fin C) → (cb' : CircuitBuilder n) → cb.Extends cb' → CircuitBuilder.SIntVec cb' W perB (spec r c))
    (hstep : ∀ (r : Fin R) (c : Fin C) (cb' : CircuitBuilder n) (hcb' : cb.Extends cb'),
      stepRaw ((ctx, r.1), ofCB cb', c.1) = (ofCB (f r c cb' hcb').cb', vecToList (f r c cb' hcb').wires)) :
    let res := PolyWit.sBuildIntMat cb R C W perB spec f
    rcbBuildIntMat stepRaw ctx (ofCB cb) (List.range R) (List.range C) = (ofCB res.cb', vec3ToList res.wires) := by
  intro res
  have hgen : ∀ (k : ℕ) (hk : k ≤ R),
      let r := (List.range k).foldl (fun (st : RawCB × List (List (List ℕ))) row =>
        let cur := rcbBuildVecArray stepRaw (ctx, row) st.1 (List.range C); (cur.1, cur.2 :: st.2)) (ofCB cb, [])
      let g := PolyWit.sBuildIntMat.goR cb R C W perB spec f k hk
      r = (ofCB g.1.1, (vec3ToList g.1.2).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [PolyWit.sBuildIntMat.goR, vec3ToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      rcases eqg : PolyWit.sBuildIntMat.goR cb R C W perB spec f k (by omega) with ⟨⟨cb1, ws1⟩, ext1, lt1, cor1, sz1⟩
      dsimp only at hprev ⊢
      have hrow := rcbBuildVecArray_ofCB stepRaw (ctx, k) cb1 C W perB
        (fun c w => CircuitBuilder.intToTwosNat W (spec ⟨k, hk⟩ c w))
        (fun c cb' hcb' =>
          match f ⟨k, hk⟩ c cb' (ext1.trans hcb') with
          | ⟨cb2, w2, e2, lt2, cor2, sz2⟩ => ⟨cb2, w2, e2, lt2, cor2, sz2⟩)
        (fun c cb' hcb' => by
          have hs := hstep ⟨k, hk⟩ c cb' (ext1.trans hcb')
          rcases eqf : f ⟨k, hk⟩ c cb' (ext1.trans hcb') with ⟨cb2, w2, e2, lt2, cor2, sz2⟩
          simpa [eqf] using hs)
      rcases eqrow : cb1.sBuildVecArray C W perB (fun c w => CircuitBuilder.intToTwosNat W (spec ⟨k, hk⟩ c w))
        (fun c cb' hcb' =>
          match f ⟨k, hk⟩ c cb' (ext1.trans hcb') with
          | ⟨cb2, w2, e2, lt2, cor2, sz2⟩ => ⟨cb2, w2, e2, lt2, cor2, sz2⟩) with
        ⟨cb2, rowW, ext2, ltRow, corRow, sz2⟩
      have hrow' : rcbBuildVecArray stepRaw (ctx, k) (ofCB cb1) (List.range C) = (ofCB cb2, vec2ToList rowW) := by
        simpa [eqrow] using hrow
      rw [PolyWit.sBuildIntMat.goR, eqg]; dsimp only; rw [eqrow]; dsimp only
      rw [hrow']; dsimp only
      congr 1
      have hsnoc : vec3ToList (fun r : Fin (k + 1) => if h : r.1 < k then ws1 ⟨r.1, h⟩ else rowW) =
          vec3ToList ws1 ++ [vec2ToList rowW] := by
        apply List.ext_getElem
        · simp [vec3ToList]
        · intro i h1 _
          simp only [vec3ToList, List.length_map, List.length_finRange] at h1
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [vec3ToList, hik])]; simp [vec3ToList, hik]
          · have heq : i = k := by omega
            subst heq
            rw [List.getElem_append_right (by simp [vec3ToList])]
            simp [vec3ToList]
      rw [hsnoc, List.reverse_append]; rfl
  have hR := hgen R le_rfl
  rcases eqR : PolyWit.sBuildIntMat.goR cb R C W perB spec f R le_rfl with ⟨⟨cbF, wsF⟩, extF, ltF, corF, szF⟩
  have hres : res.cb' = cbF ∧ res.wires = wsF := by
    dsimp only [res]; unfold PolyWit.sBuildIntMat; rw [eqR]; exact ⟨rfl, rfl⟩
  rw [hres.1, hres.2]
  unfold rcbBuildIntMat
  dsimp only at hR ⊢
  rw [eqR] at hR; dsimp only at hR
  rw [hR, List.reverse_reverse]

end ConnLean
