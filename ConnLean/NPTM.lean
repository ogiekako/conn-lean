import ConnLean.TM2Std
import ConnLean.Encoding

/-!
# `NP` and positive-query `NP^O` over Mathlib's polynomial-time Turing machines

The classes in `ConnLean/Section6.lean` (`InNP`, `InNPOracle`) bound only the *size* of
witnesses and oracle queries; the verifier there is an arbitrary Lean function.  This file gives
the Turing-machine versions used for the statements of Section 6:

* `NPVerifierTM ea A` — a verifier `verify : α × List Bool → Bool` that is computed by a Mathlib
  `Turing.TM2ComputableInPolyTime` machine on the input `encPair (ea x) w` (so its running time is
  polynomial in `|ea x| + |w|`), is sound for every bit-string `w`, and is complete with witnesses
  of length polynomial in `|ea x|`.  Witnesses are raw bit-strings.
* `NPOracleTM ea eb A O` — the positive-query nondeterministic oracle class: a polynomial-time
  Turing machine maps `(x, w)` to `none` (reject) or to a list of oracle queries, and accepts iff
  every query is in `O`.  Membership in this class implies membership in `NP^O` in the usual sense.

Both are closed under `PolyTimeTMReduction`.
-/

namespace ConnLean

/-- A polynomial-time Turing-machine verifier witnessing `A ∈ NP` (instances encoded by `ea`,
witnesses are raw bit-strings). -/
structure NPVerifierTM {α : Type} (ea : α → List Bool) (A : α → Prop) where
  verify : α × List Bool → Bool
  polyTime : PolyTM (encProd ea _root_.id) encBool verify
  bound : Polynomial ℕ
  sound : ∀ (x : α) (w : List Bool), verify (x, w) = true → A x
  complete : ∀ x : α, A x →
    ∃ w : List Bool, w.length ≤ bound.eval (ea x).length ∧ verify (x, w) = true

/-- `A ∈ NP` for instances encoded by `ea`, over `Turing.TM2ComputableInPolyTime`. -/
def InNPTM {α : Type} (ea : α → List Bool) (A : α → Prop) : Prop :=
  Nonempty (NPVerifierTM ea A)

/-- The usual formulation: `x ∈ A` iff some polynomially short witness is accepted. -/
theorem NPVerifierTM.correct {α : Type} {ea : α → List Bool} {A : α → Prop}
    (V : NPVerifierTM ea A) (x : α) :
    A x ↔ ∃ w : List Bool, w.length ≤ V.bound.eval (ea x).length ∧ V.verify (x, w) = true :=
  ⟨V.complete x, fun ⟨w, _, hw⟩ => V.sound x w hw⟩

/-- `NP` is closed downward under polynomial-time Turing-machine many-one reductions. -/
theorem InNPTM.of_reduction {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {A : α → Prop} {B : β → Prop}
    (red : PolyTimeTMReduction ea eb A B) (hB : InNPTM eb B) : InNPTM ea A := by
  obtain ⟨V⟩ := hB
  have hmap : PolyTM ea eb red.map := ⟨red.polyTime⟩
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hmap
  refine ⟨{
    verify := fun p => V.verify (red.map p.1, p.2)
    polyTime := PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.prodMap hmap (PolyTM.id _root_.id)) V.polyTime)
    bound := V.bound.comp Q
    sound := fun x w h => (red.correct x).2 (V.sound _ _ h)
    complete := fun x hx => ?_ }⟩
  obtain ⟨w, hw, hv⟩ := V.complete _ ((red.correct x).1 hx)
  refine ⟨w, le_trans hw ?_, hv⟩
  rw [Polynomial.eval_comp]
  exact poly_eval_mono V.bound (hQ x)

/-- A polynomial-time positive-query oracle verifier witnessing `A ∈ NP^O`.  On `(x, w)` the
machine either rejects (`none`) or outputs a list of oracle queries, and `(x, w)` is accepted iff
all of them lie in `O`. -/
structure NPOracleTM {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (A : α → Prop) (O : β → Prop) where
  gen : α × List Bool → Option (List β)
  polyTime : PolyTM (encProd ea _root_.id) (encOption (encList eb)) gen
  bound : Polynomial ℕ
  sound : ∀ (x : α) (w : List Bool) (qs : List β),
    gen (x, w) = some qs → (∀ q ∈ qs, O q) → A x
  complete : ∀ x : α, A x →
    ∃ w : List Bool, w.length ≤ bound.eval (ea x).length ∧
      ∃ qs : List β, gen (x, w) = some qs ∧ ∀ q ∈ qs, O q

/-- `A ∈ NP^O` (positive queries) over `Turing.TM2ComputableInPolyTime`. -/
def InNPOracleTM {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (A : α → Prop) (O : β → Prop) : Prop :=
  Nonempty (NPOracleTM ea eb A O)

/-- `NP^O` is closed downward under polynomial-time Turing-machine many-one reductions on the
problem side. -/
theorem InNPOracleTM.of_reduction {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {A : α → Prop} {B : β → Prop} {O : γ → Prop}
    (red : PolyTimeTMReduction ea eb A B) (hB : InNPOracleTM eb ec B O) :
    InNPOracleTM ea ec A O := by
  obtain ⟨M⟩ := hB
  have hmap : PolyTM ea eb red.map := ⟨red.polyTime⟩
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hmap
  refine ⟨{
    gen := fun p => M.gen (red.map p.1, p.2)
    polyTime := PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.prodMap hmap (PolyTM.id _root_.id)) M.polyTime)
    bound := M.bound.comp Q
    sound := fun x w qs h hq => (red.correct x).2 (M.sound _ _ qs h hq)
    complete := fun x hx => ?_ }⟩
  obtain ⟨w, hw, qs, hgen, hqs⟩ := M.complete _ ((red.correct x).1 hx)
  refine ⟨w, le_trans hw ?_, qs, hgen, hqs⟩
  rw [Polynomial.eval_comp]
  exact poly_eval_mono M.bound (hQ x)

/-- Replace the oracle `O` by `O'` along a polynomial-time Turing-machine many-one reduction
`O ⪯ O'` (each query is translated). -/
theorem InNPOracleTM.map_oracle {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {A : α → Prop} {O : β → Prop} {O' : γ → Prop}
    (hsplit : HasPolySplitter eb)
    (hA : InNPOracleTM ea eb A O) (red : PolyTimeTMReduction eb ec O O') :
    InNPOracleTM ea ec A O' := by
  obtain ⟨M⟩ := hA
  have hmap : PolyTM eb ec red.map := ⟨red.polyTime⟩
  have hlist : PolyTM (encList eb) (encList ec) (fun l : List β => l.map red.map) := by
    have h := PolyTM.listMap (ea := (fun _ : Unit => ([] : List Bool))) (encB := ec)
      (f := fun _ b => red.map b) hsplit (PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := eb)) hmap)
    have hp : PolyTM (encList eb) (encProd (fun _ : Unit => ([] : List Bool)) (encList eb))
        (fun l : List β => ((), l)) :=
      PolyTM.pair (PolyTM.const (encList eb) (fun _ : Unit => ([] : List Bool)) ()) (PolyTM.id (encList eb))
    have hc := PolyTM.comp hp h
    exact PolyTM.of_eq (fun _ => rfl) hc
  have hopt : PolyTM (encOption (encList eb)) (encOption (encList ec))
      (fun o : Option (List β) => o.map (fun l => l.map red.map)) := by
    have h := PolyTM.optionElim (ea := (fun _ : Unit => ([] : List Bool)))
      (encA := encList eb) (eb := encOption (encList ec))
      (fNone := fun _ => (none : Option (List γ)))
      (fSome := fun p => some (p.2.map red.map))
      (PolyTM.const _ _ none)
      (PolyTM.comp (PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encList eb)) hlist) (PolyTM.some (encList ec)))
    have hp : PolyTM (encOption (encList eb))
        (encProd (fun _ : Unit => ([] : List Bool)) (encOption (encList eb)))
        (fun o : Option (List β) => ((), o)) :=
      PolyTM.pair (PolyTM.const (encOption (encList eb)) (fun _ : Unit => ([] : List Bool)) ()) (PolyTM.id (encOption (encList eb)))
    have hc := PolyTM.comp hp h
    refine PolyTM.of_eq (fun o => ?_) hc
    cases o <;> rfl
  refine ⟨{
    gen := (fun o : Option (List β) => o.map (fun l => l.map red.map)) ∘ M.gen
    polyTime := PolyTM.comp M.polyTime hopt
    bound := M.bound
    sound := fun x w qs h hq => ?_
    complete := fun x hx => ?_ }⟩
  · change (M.gen (x, w)).map (fun l => l.map red.map) = some qs at h
    cases hgen : M.gen (x, w) with
    | none => rw [hgen] at h; cases h
    | some qs₀ =>
      rw [hgen] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      refine M.sound x w qs₀ hgen (fun q hq' => (red.correct q).2 (hq _ ?_))
      exact List.mem_map_of_mem hq'
  · obtain ⟨w, hw, qs, hgen, hqs⟩ := M.complete x hx
    refine ⟨w, hw, qs.map red.map, by simp [Function.comp, hgen], fun q hq => ?_⟩
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
    exact (red.correct q₀).1 (hqs q₀ hq₀)

end ConnLean
