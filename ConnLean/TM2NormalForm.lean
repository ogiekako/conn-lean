import ConnLean.TM2Std
import ConnLean.NormalForm
import ConnLean.PairedWord
import ConnLean.LowerSizeBounds

/-!
# Polynomial-Time `TM2` Compilation for the Algebraic Lower Bound

This file proves, purely on top of `ConnLean.TM2Std` and `ConnLean.TM2Core` (zero raw `FinTM2`
constructions, zero `sorry`s), that the complete algebraic lower-bound compiler
`plletrToPairedWord = compileWeakRowSystem ∘ toWeakRowSystem` is computable in polynomial time
on Mathlib's `Turing.TM2ComputableInPolyTime`:

1. `toWeakRowSystem_polyTM : PolyTM encodePLLETR encodeWeakRowSystem toWeakRowSystem`
2. `compileWeakRowSystem_polyTM : PolyTM encodeWeakRowSystem encodePairedReturnWord compileWeakRowSystem`
3. `plletrToPairedWord_polyTM : PolyTM encodePLLETR encodePairedReturnWord (fun X => compileWeakRowSystem (toWeakRowSystem X))`
-/

namespace ConnLean

/-! ## Section 0: Reusable `PolyTM` Combinators & Encoding Helpers -/

section Helpers

/-- Concatenation encoding `ea p.1 ++ eb p.2` (prefix-free whenever `ea` and `eb` are). -/
abbrev encCat {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool :=
  fun p => ea p.1 ++ eb p.2

lemma encCat_length {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (encCat ea eb p).length = (ea p.1).length + (eb p.2).length :=
  List.length_append

lemma PolyTM.prod_to_cat {α β : Type} {ea : α → List Bool} {eb : β → List Bool} :
    PolyTM (encProd ea eb) (encCat ea eb) _root_.id :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.concat PolyTM.fst PolyTM.snd)

lemma PolyTM.cat_to_prod {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : HasPolySplitter ea) :
    PolyTM (encCat ea eb) (encProd ea eb) _root_.id :=
  ha.split_concat

lemma PolyTM.fst_cat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : HasPolySplitter ea) :
    PolyTM (encCat ea eb) ea Prod.fst :=
  ha.fst_concat

lemma PolyTM.snd_cat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : HasPolySplitter ea) :
    PolyTM (encCat ea eb) eb Prod.snd :=
  ha.snd_concat

/-- Length of `encNat n` is bounded by `2 * n + 3`. -/
lemma encNat_length_le_linear (n : ℕ) : (encNat n).length ≤ 2 * n + 3 := by
  have h1 := encNat_length_le n
  have h2 : natBitLen n ≤ n + 1 := by
    unfold natBitLen; have := Nat.log_le_self 2 n; omega
  omega

/-- Length of `encInt z` is `1 + (encNat z.natAbs).length`. -/
lemma encInt_length_eq (z : ℤ) : (encInt z).length = 1 + (encNat z.natAbs).length := by
  simp [encInt]; omega

lemma encInt_length_le (z : ℤ) : (encInt z).length ≤ 2 * intBitLen z + 2 := by
  rw [encInt_length_eq]
  have h1 := encNat_length_le z.natAbs
  unfold intBitLen
  omega

lemma encRat_length_le (q : ℚ) : (encRat q).length ≤ 2 * ratBitLen q + 4 := by
  unfold encRat ratBitLen
  rw [List.length_append]
  have h1 := encInt_length_le q.num
  have h2 := encNat_length_le q.den
  omega

lemma encGaussianRat_length_le (g : GaussianRat) :
    (encGaussianRat g).length ≤ 2 * gaussianRatBitLen g + 8 := by
  unfold encGaussianRat gaussianRatBitLen
  rw [List.length_append]
  have h1 := encRat_length_le g.re
  have h2 := encRat_length_le g.im
  omega

lemma encList_length_le_of_forall {α : Type} (e : α → List Bool) (l : List α) (M : ℕ)
    (hM : ∀ a ∈ l, (e a).length ≤ M) :
    (encList e l).length ≤ l.length * (M + 1) + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [encList, List.length_cons, List.length_append]
    have ha := hM a List.mem_cons_self
    have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    have hmul : (t.length + 1) * (M + 1) = t.length * (M + 1) + (M + 1) := by ring
    omega

lemma encList_length_reverse {α : Type} (e : α → List Bool) (xs : List α) :
    (encList e xs.reverse).length = (encList e xs).length := by
  have happ : ∀ u v : List α, (encList e (u ++ v)).length + 1 = (encList e u).length + (encList e v).length := by
    intro u v; induction u with
    | nil => simp [encList]; omega
    | cons x xt ihu => simp only [List.cons_append, encList, List.length_cons, List.length_append]; omega
  induction xs with
  | nil => rfl
  | cons a t iht =>
    rw [List.reverse_cons]
    have h1 := happ t.reverse [a]
    simp only [encList, List.length_cons, List.length_append, List.length_nil] at h1 ⊢
    omega

lemma encList_length_take_le {α : Type} (e : α → List Bool) (l : List α) (k : ℕ) :
    (encList e (l.take k)).length ≤ (encList e l).length := by
  induction k generalizing l with
  | zero => cases l <;> simp [encList]
  | succ k ih =>
    cases l with
    | nil => simp [encList]
    | cons a t =>
      simp only [List.take_succ_cons, encList, List.length_cons, List.length_append]
      have := ih t; omega

lemma encList_length_drop_le' {α : Type} (e : α → List Bool) (l : List α) (k : ℕ) :
    (encList e (l.drop k)).length ≤ (encList e l).length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.drop_succ_cons]
      have h1 := ih t
      simp only [encList, List.length_cons, List.length_append]
      omega

/-- Subtype-friendly `listFoldl`: folds over `fl x` with environment `fa x` and initial state `fs₀ x`,
requiring the intermediate state size bound ONLY for actual inputs `x : γ`. -/
lemma PolyTM.listFoldl_on {γ α σ β : Type}
    {eg : γ → List Bool} {ea : α → List Bool} {es : σ → List Bool} {encA : β → List Bool}
    (hA : HasPolySplitter encA)
    {fa : γ → α} {fs₀ : γ → σ} {fl : γ → List β}
    (hfa : PolyTM eg ea fa) (hfs₀ : PolyTM eg es fs₀) (hfl : PolyTM eg (encList encA) fl)
    {step : α × σ × β → σ}
    (hstep : PolyTM (encProd ea (encProd es encA)) es step)
    (B : Polynomial ℕ)
    (hB : ∀ (x : γ) (k : ℕ), k ≤ (fl x).length →
      (es (((fl x).take k).foldl (fun s b => step (fa x, s, b)) (fs₀ x))).length ≤
        B.eval (eg x).length) :
    PolyTM eg es (fun x => (fl x).foldl (fun s b => step (fa x, s, b)) (fs₀ x)) := by
  obtain ⟨Qa, hQa⟩ := PolyTM.output_poly hfa
  obtain ⟨Ql, hQl⟩ := PolyTM.output_poly hfl
  let S := α × (σ × List β)
  let eS : S → List Bool := encProd ea (encProd es (encList encA))
  let init : γ → S := fun x => (fa x, (fs₀ x, fl x))
  let fstep : S → S := fun s =>
    match s.2.2 with
    | [] => s
    | b :: t => (s.1, (step (s.1, s.2.1, b), t))
  have hinit : PolyTM eg eS init :=
    PolyTM.pair hfa (PolyTM.pair hfs₀ hfl)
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
        have htail : PolyTM (fun x : {s : S // s.2.2.isEmpty = false} => eS x.1)
            (fun p : β × List β => encA p.1 ++ encList encA p.2)
            (fun x => match h : x.1.2.2 with
              | [] => False.elim (by have h2 := x.2; simp [h] at h2)
              | b :: t => (b, t)) := by
          have hrem := PolyTM.tail_bits (PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
            (PolyTM.comp (PolyTM.snd_of (PolyTM.snd (eb := ea) (ec := encProd es (encList encA))))
              (PolyTM.reindex (ea := encList encA) (eb := _root_.id) (f := encList encA) (fun _ => rfl))))
          obtain ⟨m⟩ := hrem
          refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
          rcases x with ⟨⟨a, st, l⟩, hl⟩
          cases l with
          | nil => simp at hl
          | cons b t => simpa [encList] using m.outputsFun ⟨(a, st, b :: t), hl⟩
        exact PolyTM.comp htail (hA.split_concat (eb := encList encA))
      have ha := PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
        (PolyTM.fst (eb := ea) (ec := encProd es (encList encA)))
      have hs := PolyTM.restrict (P := fun s : S => s.2.2.isEmpty = false)
        (PolyTM.fst_of (PolyTM.snd (eb := ea) (ec := encProd es (encList encA))))
      have hs' := PolyTM.comp (PolyTM.pair ha (PolyTM.pair hs (PolyTM.fst_of huncons))) hstep
      have hres := PolyTM.pair ha (PolyTM.pair hs' (PolyTM.snd_of huncons))
      refine PolyTM.of_eq (fun x => ?_) hres
      rcases x with ⟨⟨a, st, l⟩, hl⟩
      cases l with
      | nil => simp at hl
      | cons b t => rfl
    exact PolyTM.of_eq (fun s => by rcases s with ⟨a, st, l⟩; cases l <;> rfl)
      (PolyTM.ite_subtype (f := _root_.id) (g := fstep) hc ht hf)
  have hbound : PolyTM eg encNat (fun x => (encList encA (fl x)).length) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (g := fun l => (encList encA l).length) hfl (PolyTM.encLen (encList encA)))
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
  have hIter : PolyTM eg eS (fun x => fstep^[(encList encA (fl x)).length] (init x)) := by
    refine PolyTM.iter hinit hfstep hbound Ql
      (Polynomial.C 2 * Qa + Polynomial.C 2 * B + Ql + Polynomial.C 4)
      (fun x => hQl x) (fun x k _ => ?_)
    obtain ⟨h1, h2, h3⟩ := hInv k (fa x) (fs₀ x) (fl x)
    dsimp only [eS, init]
    rw [encProd_length, encProd_length, h1, h2, h3]
    have ha_le := hQa x
    have hl_le := le_trans (encList_length_drop_le' encA (fl x) k) (hQl x)
    have hs_le : (es (((fl x).take k).foldl (fun s b => step (fa x, s, b)) (fs₀ x))).length ≤
        B.eval (eg x).length := by
      by_cases hk : k ≤ (fl x).length
      · exact hB x k hk
      · rw [List.take_of_length_le (le_of_not_ge hk)]
        simpa using hB x (fl x).length le_rfl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  refine PolyTM.of_eq (fun x => ?_) (PolyTM.fst_of (PolyTM.snd_of hIter))
  obtain ⟨_, h2, _⟩ := hInv (encList encA (fl x)).length (fa x) (fs₀ x) (fl x)
  have hge := encList_length_ge encA (fl x)
  rw [h2, List.take_of_length_le (by omega)]

/-- Bounded `ℕ`-indexed loop: iterates `s ↦ step (fa x, s, i)` for `i = 0, 1, ..., fn x - 1`. -/
lemma PolyTM.natLoop_on {γ α σ : Type}
    {eg : γ → List Bool} {ea : α → List Bool} {es : σ → List Bool}
    {fa : γ → α} {fs₀ : γ → σ} {fn : γ → ℕ}
    (hfa : PolyTM eg ea fa) (hfs₀ : PolyTM eg es fs₀) (hfn : PolyTM eg encNat fn)
    (P : Polynomial ℕ) (hP : ∀ x, fn x ≤ P.eval (eg x).length)
    {step : α × σ × ℕ → σ}
    (hstep : PolyTM (encProd ea (encProd es encNat)) es step)
    (B : Polynomial ℕ)
    (hB : ∀ (x : γ) (k : ℕ), k ≤ fn x →
      (es ((List.range k).foldl (fun s i => step (fa x, s, i)) (fs₀ x))).length ≤
        B.eval (eg x).length) :
    PolyTM eg es (fun x => (List.range (fn x)).foldl (fun s i => step (fa x, s, i)) (fs₀ x)) := by
  have hrange := PolyTM.listRange hfn P hP
  refine PolyTM.listFoldl_on splitEncNat hfa hfs₀ hrange hstep B (fun x k hk => ?_)
  rw [List.length_range] at hk
  have htake : (List.range (fn x)).take k = List.range k := by
    rw [List.take_range, Nat.min_eq_left hk]
  rw [htake]
  exact hB x k hk

/-- `List.zipIdx` on `encList`. -/
lemma PolyTM.listZipIdx {α : Type} {encA : α → List Bool} (hA : HasPolySplitter encA) :
    PolyTM (encList encA) (encList (encCat encA encNat)) (fun l => l.zipIdx) := by
  let S := List (α × ℕ) × ℕ
  let eS : S → List Bool := encProd (encList (encCat encA encNat)) encNat
  let step : Unit × S × α → S := fun t => ((t.2.2, t.2.1.2) :: t.2.1.1, t.2.1.2 + 1)
  let eIn := encProd (fun _ : Unit => ([] : List Bool)) (encProd eS encA)
  have hstep : PolyTM eIn eS step := by
    have hsnd : PolyTM eIn (encProd eS encA) Prod.snd :=
      PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd eS encA)
    have hacc : PolyTM eIn (encList (encCat encA encNat)) (fun t => t.2.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of hsnd)
    have hidx : PolyTM eIn encNat (fun t => t.2.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of hsnd)
    have ha : PolyTM eIn encA (fun t => t.2.2) := PolyTM.snd_of hsnd
    have hpair : PolyTM eIn (encCat encA encNat) (fun t => (t.2.2, t.2.1.2)) :=
      PolyTM.concat ha hidx
    exact PolyTM.pair (PolyTM.comp₂ hpair hacc (PolyTM.listCons (encCat encA encNat)))
      (PolyTM.comp hidx PolyTM.natSucc)
  have hInv : ∀ (xs : List α) (acc : List (α × ℕ)) (i : ℕ),
      let r := xs.foldl (fun s b => step ((), s, b)) (acc, i)
      r.1.reverse = acc.reverse ++ xs.zipIdx i ∧ r.2 = i + xs.length ∧
      (encList (encCat encA encNat) r.1).length ≤
        (encList (encCat encA encNat) acc).length + (encList encA xs).length +
          xs.length * (2 * (i + xs.length) + 3) := by
    intro xs
    induction xs with
    | nil => intro acc i; simp
    | cons a t ih =>
      intro acc i
      simp only [List.foldl_cons, step]
      obtain ⟨h1, h2, h3⟩ := ih ((a, i) :: acc) (i + 1)
      refine ⟨?_, by dsimp only [step] at h2 ⊢; simp only [List.length_cons]; omega, ?_⟩
      · rw [h1]; simp
      · have hlen_cons : (encList (encCat encA encNat) ((a, i) :: acc)).length =
            1 + (encA a).length + (encNat i).length + (encList (encCat encA encNat) acc).length := by
          simp [encList, encCat]; omega
        have hlen_at : (encList encA (a :: t)).length = 1 + (encA a).length + (encList encA t).length := by
          simp [encList]; omega
        have hi_le := encNat_length_le_linear i
        have hmul : (t.length + 1) * (2 * (i + (t.length + 1)) + 3) =
            t.length * (2 * (i + 1 + t.length) + 3) + (2 * (i + (t.length + 1)) + 3) := by ring
        have hlt1 : 2 * i + 3 ≤ 2 * (i + (t.length + 1)) + 3 := by omega
        simp only [List.length_cons]
        dsimp only [step] at h3 ⊢
        omega
  have hfold := PolyTM.listFoldl_on (eg := encList encA) (ea := fun _ : Unit => []) (es := eS)
    hA (PolyTM.const _ _ ()) (PolyTM.const _ eS ([], 0)) (PolyTM.id _) hstep
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 14 * Polynomial.X + Polynomial.C 12)
    (fun l k hk => by
      obtain ⟨_, h2, h3⟩ := hInv (l.take k) [] 0
      dsimp only [eS, _root_.id]
      rw [encProd_length, h2]
      have htk_len : (l.take k).length ≤ (encList encA l).length := by
        have := encList_length_ge encA l; simp; omega
      have htk_enc : (encList encA (l.take k)).length ≤ (encList encA l).length :=
        encList_length_take_le encA l k
      have hidx_enc := encNat_length_le_linear (0 + (l.take k).length)
      have hmul : (l.take k).length * (2 * (0 + (l.take k).length) + 3) ≤
          (encList encA l).length * (2 * (encList encA l).length + 3) :=
        Nat.mul_le_mul htk_len (by omega)
      simp only [encList, List.length_cons, List.length_nil, Nat.zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3 hidx_enc hmul ⊢
      nlinarith)
  have hrev := PolyTM.comp (PolyTM.fst_of hfold) (PolyTM.listReverse (hA.append splitEncNat))
  refine PolyTM.of_eq (fun l => ?_) hrev
  obtain ⟨h1, _, _⟩ := hInv l [] 0
  simpa using h1

/-- `List.replicate (n x) (f x)` when `n x` is bounded by a polynomial `P`. -/
lemma PolyTM.listReplicate_on {α β : Type} {ea : α → List Bool} {encB : β → List Bool}
    {fn : α → ℕ} {fb : α → β}
    (hfn : PolyTM ea encNat fn) (hfb : PolyTM ea encB fb)
    (P : Polynomial ℕ) (hP : ∀ a, fn a ≤ P.eval (ea a).length) :
    PolyTM ea (encList encB) (fun a => List.replicate (fn a) (fb a)) := by
  obtain ⟨Qb, hQb⟩ := PolyTM.output_poly hfb
  have hstep : PolyTM (encProd encB (encProd (encList encB) encNat)) (encList encB)
      (fun t => t.1 :: t.2.1) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.fst_of PolyTM.snd) (PolyTM.listCons encB)
  have hloop := PolyTM.natLoop_on hfb (PolyTM.listNil ea encB) hfn P hP hstep
    (P * (Qb + Polynomial.C 1) + Polynomial.C 1) (fun a k hk => by
      have hrep : ∀ m : ℕ, (List.range m).foldl (fun s _ => fb a :: s) ([] : List β) =
          List.replicate m (fb a) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          rfl
      rw [hrep k]
      have hlen : (encList encB (List.replicate k (fb a))).length ≤ k * ((encB (fb a)).length + 1) + 1 := by
        simpa [List.length_replicate] using encList_length_le_of_forall encB (List.replicate k (fb a))
          (encB (fb a)).length (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2])
      have hk_le : k ≤ P.eval (ea a).length := le_trans hk (hP a)
      have hqb := hQb a
      have hmul : k * ((encB (fb a)).length + 1) ≤
          P.eval (ea a).length * (Qb.eval (ea a).length + 1) :=
        Nat.mul_le_mul hk_le (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith)
  refine PolyTM.of_eq (fun a => ?_) hloop
  have hrep : ∀ m : ℕ, (List.range m).foldl (fun s _ => fb a :: s) ([] : List β) =
      List.replicate m (fb a) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl
  exact hrep (fn a)

/-- `List.sum` on `List ℕ`. -/
lemma PolyTM.listSumNat : PolyTM (encList encNat) encNat List.sum := by
  have hstep : PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd encNat encNat)) encNat
      (fun t => t.2.1 + t.2.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd encNat encNat))
        PolyTM.natAdd)
  have hfold := PolyTM.listFoldl_on (eg := encList encNat) (ea := fun _ : Unit => []) (es := encNat)
    splitEncNat (PolyTM.const _ _ ()) (PolyTM.const _ encNat 0) (PolyTM.id _) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) (fun l k hk => by
      have hsum_eq : ∀ (xs : List ℕ) (acc : ℕ),
          xs.foldl (fun s b => s + b) acc = acc + xs.sum := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons a t ih => intro acc; simp [ih, Nat.add_assoc]
      rw [hsum_eq, Nat.zero_add]
      have hsum_le : ∀ xs : List ℕ, xs.sum < 2 ^ (encList encNat xs).length := by
        intro xs
        induction xs with
        | nil => simp [encList]
        | cons a t ih =>
          simp only [List.sum_cons, encList, List.length_cons, List.length_append]
          have ha : a < 2 ^ ConnLean.natBitLen a := lt_two_pow_natBitLen a
          have hab : ConnLean.natBitLen a ≤ (encNat a).length := natBitLen_le_encNat_length a
          have ha2 : a < 2 ^ (encNat a).length := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hab)
          have h1 : 2 ^ (encNat a).length ≤ 2 ^ ((encNat a).length + (encList encNat t).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (encList encNat t).length ≤ 2 ^ ((encNat a).length + (encList encNat t).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ']
          omega
      have hlt : (l.take k).sum < 2 ^ (encList encNat l).length := by
        have h1 := hsum_le (l.take k)
        have h2 := encList_length_take_le encNat l k
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
      have hbl : ConnLean.natBitLen (l.take k).sum ≤ (encList encNat l).length :=
        natBitLen_le_of_lt_two_pow (by have := encList_length_ge encNat l; omega) hlt
      have hel := encNat_length_le (l.take k).sum
      simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine PolyTM.of_eq (fun l => ?_) hfold
  have hsum_eq : ∀ (xs : List ℕ) (acc : ℕ),
      xs.foldl (fun s b => s + b) acc = acc + xs.sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, Nat.add_assoc]
  simpa using hsum_eq l 0

/-- `List.sum` on `List ℤ`. -/
lemma PolyTM.listSumInt : PolyTM (encList encInt) encInt List.sum := by
  have hstep : PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd encInt encInt)) encInt
      (fun t => t.2.1 + t.2.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd encInt encInt))
        PolyTM.intAdd)
  have hfold := PolyTM.listFoldl_on (eg := encList encInt) (ea := fun _ : Unit => []) (es := encInt)
    splitEncInt (PolyTM.const _ _ ()) (PolyTM.const _ encInt 0) (PolyTM.id _) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) (fun l k hk => by
      have hsum_eq : ∀ (xs : List ℤ) (acc : ℤ),
          xs.foldl (fun s b => s + b) acc = acc + xs.sum := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons a t ih => intro acc; simp [ih, add_assoc]
      rw [hsum_eq, zero_add]
      have hsum_le : ∀ xs : List ℤ, xs.sum.natAbs < 2 ^ (encList encInt xs).length := by
        intro xs
        induction xs with
        | nil => simp [encList]
        | cons a t ih =>
          simp only [List.sum_cons, encList, List.length_cons, List.length_append]
          have ha : a.natAbs < 2 ^ ConnLean.natBitLen a.natAbs := lt_two_pow_natBitLen a.natAbs
          have hab : ConnLean.natBitLen a.natAbs ≤ (encInt a).length := by
            rw [encInt_length_eq]; have := natBitLen_le_encNat_length a.natAbs; omega
          have ha2 : a.natAbs < 2 ^ (encInt a).length := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hab)
          have htri := Int.natAbs_add_le a t.sum
          have h1 : 2 ^ (encInt a).length ≤ 2 ^ ((encInt a).length + (encList encInt t).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (encList encInt t).length ≤ 2 ^ ((encInt a).length + (encList encInt t).length) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ']
          omega
      have hlt : (l.take k).sum.natAbs < 2 ^ (encList encInt l).length := by
        have h1 := hsum_le (l.take k)
        have h2 := encList_length_take_le encInt l k
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
      have hbl : ConnLean.natBitLen (l.take k).sum.natAbs ≤ (encList encInt l).length :=
        natBitLen_le_of_lt_two_pow (by have := encList_length_ge encInt l; omega) hlt
      rw [encInt_length_eq]
      have hel := encNat_length_le (l.take k).sum.natAbs
      simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine PolyTM.of_eq (fun l => ?_) hfold
  have hsum_eq : ∀ (xs : List ℤ) (acc : ℤ),
      xs.foldl (fun s b => s + b) acc = acc + xs.sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, add_assoc]
  simpa using hsum_eq l 0

/-- `List.prod` on `List ℕ`. -/
lemma PolyTM.listProdNat : PolyTM (encList encNat) encNat List.prod := by
  have hstep : PolyTM (encProd (fun _ : Unit => ([] : List Bool)) (encProd encNat encNat)) encNat
      (fun t => t.2.1 * t.2.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd encNat encNat))
        PolyTM.natMul)
  have hfold := PolyTM.listFoldl_on (eg := encList encNat) (ea := fun _ : Unit => []) (es := encNat)
    splitEncNat (PolyTM.const _ _ ()) (PolyTM.const _ encNat 1) (PolyTM.id _) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) (fun l k hk => by
      have hprod_eq : ∀ (xs : List ℕ) (acc : ℕ),
          xs.foldl (fun s b => s * b) acc = acc * xs.prod := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons a t ih => intro acc; simp [ih, Nat.mul_assoc]
      rw [hprod_eq, one_mul]
      have hprod_le : ∀ xs : List ℕ, xs.prod < 2 ^ (encList encNat xs).length := by
        intro xs
        induction xs with
        | nil => simp [encList]
        | cons a t ih =>
          simp only [List.prod_cons, encList, List.length_cons, List.length_append]
          have ha : a < 2 ^ ConnLean.natBitLen a := lt_two_pow_natBitLen a
          have hab : ConnLean.natBitLen a ≤ (encNat a).length := natBitLen_le_encNat_length a
          have ha2 : a < 2 ^ (encNat a).length := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hab)
          have hmul : a * t.prod < 2 ^ (encNat a).length * 2 ^ (encList encNat t).length :=
            Nat.mul_lt_mul_of_lt_of_lt ha2 ih
          rw [← pow_add] at hmul
          have hle : 2 ^ ((encNat a).length + (encList encNat t).length) ≤
              2 ^ ((encNat a).length + (encList encNat t).length + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      have hlt : (l.take k).prod < 2 ^ (encList encNat l).length := by
        have h1 := hprod_le (l.take k)
        have h2 := encList_length_take_le encNat l k
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
      have hbl : ConnLean.natBitLen (l.take k).prod ≤ (encList encNat l).length :=
        natBitLen_le_of_lt_two_pow (by have := encList_length_ge encNat l; omega) hlt
      have hel := encNat_length_le (l.take k).prod
      simp only [_root_.id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine PolyTM.of_eq (fun l => ?_) hfold
  have hprod_eq : ∀ (xs : List ℕ) (acc : ℕ),
      xs.foldl (fun s b => s * b) acc = acc * xs.prod := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, Nat.mul_assoc]
  simpa using hprod_eq l 1

/-- Natural power `fa x ^ fb x` when `fb x` is bounded by a polynomial `P`. -/
lemma PolyTM.natPow_on {α : Type} {ea : α → List Bool} {fa fb : α → ℕ}
    (hfa : PolyTM ea encNat fa) (hfb : PolyTM ea encNat fb)
    (P : Polynomial ℕ) (hP : ∀ x, fb x ≤ P.eval (ea x).length) :
    PolyTM ea encNat (fun x => fa x ^ fb x) := by
  obtain ⟨Qa, hQa⟩ := PolyTM.output_poly hfa
  have hstep : PolyTM (encProd encNat (encProd encNat encNat)) encNat (fun t => t.2.1 * t.1) :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) PolyTM.fst PolyTM.natMul
  have hloop := PolyTM.natLoop_on hfa (PolyTM.const ea encNat 1) hfb P hP hstep
    (Polynomial.C 2 * P * Qa + Polynomial.C 4) (fun x k hk => by
      have hpow : ∀ m : ℕ, (List.range m).foldl (fun s _ => s * fa x) 1 = fa x ^ m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]
      rw [hpow k]
      have h1 := encNat_length_le (fa x ^ k)
      have h2 := natBitLen_pow_le (fa x) k
      have h3 : ConnLean.natBitLen (fa x) ≤ Qa.eval (ea x).length :=
        le_trans (natBitLen_le_encNat_length (fa x)) (hQa x)
      have hk_le : k ≤ P.eval (ea x).length := le_trans hk (hP x)
      have hmul := Nat.mul_le_mul hk_le h3
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith)
  refine PolyTM.of_eq (fun x => ?_) hloop
  have hpow : ∀ m : ℕ, (List.range m).foldl (fun s _ => s * fa x) 1 = fa x ^ m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]
  exact hpow (fb x)

/-- Rational `2 ^ k` or `q ^ k` for `q = (a : ℚ)` via `natPow_on`. -/
lemma PolyTM.comp' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : PolyTM ea eb f) (hg : PolyTM eb ec g) :
    PolyTM ea ec (fun x => g (f x)) :=
  PolyTM.comp hf hg

lemma encList_mem_length_le {α : Type} (enc : α → List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

lemma PolyTM.optionGetD {α : Type} (ea : α → List Bool) (d : α) :
    PolyTM (encOption ea) ea (fun o => o.getD d) := by
  let eU : Unit → List Bool := fun _ => []
  have h := PolyTM.optionElim (ea := eU) (encA := ea) (eb := ea)
    (PolyTM.const eU ea d) (PolyTM.snd (eb := eU) (ec := ea))
  have h2 := PolyTM.comp' (PolyTM.pair (PolyTM.const (encOption ea) eU ()) (PolyTM.id (encOption ea))) h
  exact PolyTM.of_eq (fun o => by cases o <;> rfl) h2

lemma PolyTM.ratOfNat : PolyTM encNat encRat (fun n => (n : ℚ)) :=
  PolyTM.of_eq (fun n => by simp) (PolyTM.comp PolyTM.intOfNat PolyTM.ratOfInt)

/-- Constant-environment `listMap` and `listFilter`. -/
lemma PolyTM.listMap0 {β γ : Type} {encA : β → List Bool} {encB : γ → List Bool}
    (hA : HasPolySplitter encA) {f : β → γ} (hf : PolyTM encA encB f) :
    PolyTM (encList encA) (encList encB) (List.map f) := by
  let eU : Unit → List Bool := fun _ => []
  have hf' : PolyTM (encProd eU encA) encB (fun p => f p.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encA)) hf)
  have hm := PolyTM.listMap (ea := eU) (f := fun _ b => f b) hA hf'
  have h := PolyTM.comp (PolyTM.pair (PolyTM.const (encList encA) eU ()) (PolyTM.id (encList encA))) hm
  exact PolyTM.of_eq (fun _ => rfl) h

lemma PolyTM.listFilter0 {β : Type} {encA : β → List Bool}
    (hA : HasPolySplitter encA) {pred : β → Bool} (hp : PolyTM encA encBool pred) :
    PolyTM (encList encA) (encList encA) (List.filter pred) := by
  let eU : Unit → List Bool := fun _ => []
  have hp' : PolyTM (encProd eU encA) encBool (fun p => pred p.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (PolyTM.snd (eb := eU) (ec := encA)) hp)
  have hf := PolyTM.listFilter (ea := eU) (pred := fun _ b => pred b) hA hp'
  have h := PolyTM.comp (PolyTM.pair (PolyTM.const (encList encA) eU ()) (PolyTM.id (encList encA))) hf
  exact PolyTM.of_eq (fun _ => rfl) h

lemma PolyTM.natAddConst (c : ℕ) : PolyTM encNat encNat (fun n => n + c) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat c) PolyTM.natAdd

lemma PolyTM.natMulConst (c : ℕ) : PolyTM encNat encNat (fun n => c * n) :=
  PolyTM.comp₂ (PolyTM.const encNat encNat c) (PolyTM.id encNat) PolyTM.natMul

lemma PolyTM.natSq : PolyTM encNat encNat (fun n => n * n) :=
  PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.id encNat) PolyTM.natMul

lemma PolyTM.natPow4 : PolyTM encNat encNat (fun n => n ^ 4) :=
  PolyTM.of_eq (fun n => by dsimp only [Function.comp_apply]; ring) (PolyTM.comp PolyTM.natSq PolyTM.natSq)

lemma PolyTM.natPow5 : PolyTM encNat encNat (fun n => n ^ 5) :=
  PolyTM.of_eq (fun n => by dsimp only [_root_.id]; ring) (PolyTM.comp₂ PolyTM.natPow4 (PolyTM.id encNat) PolyTM.natMul)

/-- Encoding of `RawGate`, matching `encGate` in `Encoding.lean`. -/
def encRawGate : RawGate → List Bool
  | .const b => false :: [b]
  | .not src => true :: false :: encNat src
  | .and s₁ s₂ => true :: true :: (encNat s₁ ++ encNat s₂)

lemma encRawGate_length_le (g : RawGate) (N : ℕ)
    (h : match g with
      | .const _ => True
      | .not s => s ≤ N
      | .and s₁ s₂ => s₁ ≤ N ∧ s₂ ≤ N) :
    (encRawGate g).length ≤ 4 * natBitLen N + 4 := by
  have hmono : ∀ a : ℕ, a ≤ N → natBitLen a ≤ natBitLen N := fun a ha => by
    unfold natBitLen; have := Nat.log_mono_right (b := 2) ha; omega
  cases g with
  | const b => simp [encRawGate]
  | not s =>
    simp only [encRawGate, List.length_cons]
    have := encNat_length_le s; have := hmono s h; omega
  | and s₁ s₂ =>
    simp only [encRawGate, List.length_cons, List.length_append]
    have := encNat_length_le s₁; have := encNat_length_le s₂
    have := hmono s₁ h.1; have := hmono s₂ h.2; omega

/-- `encRawGate` has a polynomial-time splitter. -/
lemma splitEncRawGate : HasPolySplitter encRawGate := by
  unfold HasPolySplitter
  -- Branch on first bit: `false` -> `.const b`, `true` -> branch on second bit.
  have hc1 : PolyTM (fun p : RawGate × List Bool => encRawGate p.1 ++ p.2) encBool
      (fun p => (encRawGate p.1 ++ p.2).headD false) :=
    PolyTM.headD_bits false (PolyTM.reindex (fun _ => rfl))
  -- Branch `true`: `.not` or `.and`
  have hT : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} =>
        encRawGate x.1.1 ++ x.1.2)
      (fun p : RawGate × List Bool => encPair (encRawGate p.1) p.2) (fun x => x.1) := by
    have hc2 : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} =>
          encRawGate x.1.1 ++ x.1.2) encBool
        (fun x => (encRawGate x.1.1 ++ x.1.2).tail.headD false) :=
      PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
    -- Second bit `true` => `.and s₁ s₂`
    have hTT : PolyTM
        (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
            (encRawGate x.1.1 ++ x.1.2).tail.headD false = true} =>
          encRawGate y.1.1.1 ++ y.1.1.2)
        (fun p : RawGate × List Bool => encPair (encRawGate p.1) p.2) (fun y => y.1.1) := by
      have hbody : PolyTM
          (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
              (encRawGate x.1.1 ++ x.1.2).tail.headD false = true} =>
            encRawGate y.1.1.1 ++ y.1.1.2)
          _root_.id (fun y => (encRawGate y.1.1.1 ++ y.1.1.2).tail.tail) :=
        PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
      have hmid : PolyTM
          (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
              (encRawGate x.1.1 ++ x.1.2).tail.headD false = true} =>
            encRawGate y.1.1.1 ++ y.1.1.2)
          (fun q : (ℕ × ℕ) × List Bool => (encNat q.1.1 ++ encNat q.1.2) ++ q.2)
          (fun y => match y.1.1.1 with
            | .and s₁ s₂ => ((s₁, s₂), y.1.1.2)
            | _ => ((0, 0), [])) := by
        obtain ⟨mb⟩ := hbody
        refine ⟨⟨mb.toTM2ComputableAux, mb.time, fun y => ?_⟩⟩
        rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
        cases g with
        | const b => simp [encRawGate] at h1
        | not s => simp [encRawGate] at h2
        | and s₁ s₂ => simpa [encRawGate, List.append_assoc] using mb.outputsFun ⟨⟨(.and s₁ s₂, rest), h1⟩, h2⟩
      have hcast := PolyTM.comp hmid (splitEncNat.append splitEncNat)
      have hrepack : PolyTM
          (fun q : (ℕ × ℕ) × List Bool => encPair (encNat q.1.1 ++ encNat q.1.2) q.2)
          (fun q : (ℕ × ℕ) × List Bool => encPair (true :: true :: (encNat q.1.1 ++ encNat q.1.2)) q.2)
          _root_.id := by
        have hfst : PolyTM
            (fun q : (ℕ × ℕ) × List Bool => encPair (encNat q.1.1 ++ encNat q.1.2) q.2)
            _root_.id (fun q => true :: true :: (encNat q.1.1 ++ encNat q.1.2)) :=
          PolyTM.cons_bits true (PolyTM.cons_bits true
            (PolyTM.comp (PolyTM.fst (eb := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (ec := _root_.id))
              (PolyTM.reindex (ea := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (eb := _root_.id)
                (f := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (fun _ => rfl))))
        have hsnd : PolyTM
            (fun q : (ℕ × ℕ) × List Bool => encPair (encNat q.1.1 ++ encNat q.1.2) q.2)
            _root_.id Prod.snd :=
          PolyTM.snd (eb := fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) (ec := _root_.id)
        obtain ⟨m⟩ := PolyTM.pair hfst hsnd
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun q⟩⟩
      obtain ⟨m⟩ := PolyTM.comp hcast hrepack
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
      cases g with
      | const b => simp [encRawGate] at h1
      | not s => simp [encRawGate] at h2
      | and s₁ s₂ => simpa [encRawGate] using m.outputsFun ⟨⟨(.and s₁ s₂, rest), h1⟩, h2⟩
    -- Second bit `false` => `.not s`
    have hTF : PolyTM
        (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
            (encRawGate x.1.1 ++ x.1.2).tail.headD false = false} =>
          encRawGate y.1.1.1 ++ y.1.1.2)
        (fun p : RawGate × List Bool => encPair (encRawGate p.1) p.2) (fun y => y.1.1) := by
      have hbody : PolyTM
          (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
              (encRawGate x.1.1 ++ x.1.2).tail.headD false = false} =>
            encRawGate y.1.1.1 ++ y.1.1.2)
          _root_.id (fun y => (encRawGate y.1.1.1 ++ y.1.1.2).tail.tail) :=
        PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
      have hmid : PolyTM
          (fun y : {x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = true} //
              (encRawGate x.1.1 ++ x.1.2).tail.headD false = false} =>
            encRawGate y.1.1.1 ++ y.1.1.2)
          (fun q : ℕ × List Bool => encNat q.1 ++ q.2)
          (fun y => match y.1.1.1 with
            | .not s => (s, y.1.1.2)
            | _ => (0, [])) := by
        obtain ⟨mb⟩ := hbody
        refine ⟨⟨mb.toTM2ComputableAux, mb.time, fun y => ?_⟩⟩
        rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
        cases g with
        | const b => simp [encRawGate] at h1
        | not s => simpa [encRawGate] using mb.outputsFun ⟨⟨(.not s, rest), h1⟩, h2⟩
        | and s₁ s₂ => simp [encRawGate] at h2
      have hcast := PolyTM.comp hmid splitEncNat
      have hrepack : PolyTM
          (fun q : ℕ × List Bool => encPair (encNat q.1) q.2)
          (fun q : ℕ × List Bool => encPair (true :: false :: encNat q.1) q.2)
          _root_.id := by
        have hfst : PolyTM
            (fun q : ℕ × List Bool => encPair (encNat q.1) q.2)
            _root_.id (fun q => true :: false :: encNat q.1) :=
          PolyTM.cons_bits true (PolyTM.cons_bits false
            (PolyTM.comp (PolyTM.fst (eb := encNat) (ec := _root_.id))
              (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))))
        have hsnd : PolyTM (fun q : ℕ × List Bool => encPair (encNat q.1) q.2) _root_.id Prod.snd :=
          PolyTM.snd (eb := encNat) (ec := _root_.id)
        obtain ⟨m⟩ := PolyTM.pair hfst hsnd
        exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun q⟩⟩
      obtain ⟨m⟩ := PolyTM.comp hcast hrepack
      refine ⟨⟨m.toTM2ComputableAux, m.time, fun y => ?_⟩⟩
      rcases y with ⟨⟨⟨g, rest⟩, h1⟩, h2⟩
      cases g with
      | const b => simp [encRawGate] at h1
      | not s => simpa [encRawGate] using m.outputsFun ⟨⟨(.not s, rest), h1⟩, h2⟩
      | and s₁ s₂ => simp [encRawGate] at h2
    exact PolyTM.of_eq (fun x => by simp) (PolyTM.ite_subtype (f := fun x => x.1) (g := fun x => x.1) hc2 hTT hTF)
  -- Branch `false`: `.const b`
  have hF : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = false} =>
        encRawGate x.1.1 ++ x.1.2)
      (fun p : RawGate × List Bool => encPair (encRawGate p.1) p.2) (fun x => x.1) := by
    have hb : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = false} =>
          encRawGate x.1.1 ++ x.1.2) encBool
        (fun x => (encRawGate x.1.1 ++ x.1.2).tail.headD false) :=
      PolyTM.headD_bits false (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
    have hrest : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = false} =>
          encRawGate x.1.1 ++ x.1.2) _root_.id
        (fun x => (encRawGate x.1.1 ++ x.1.2).tail.tail) :=
      PolyTM.tail_bits (PolyTM.tail_bits (PolyTM.reindex (fun _ => rfl)))
    have hpack : PolyTM (fun x : {p : RawGate × List Bool // (encRawGate p.1 ++ p.2).headD false = false} =>
          encRawGate x.1.1 ++ x.1.2)
        (encProd _root_.id _root_.id)
        (fun x => (false :: [(encRawGate x.1.1 ++ x.1.2).tail.headD false],
          (encRawGate x.1.1 ++ x.1.2).tail.tail)) :=
      PolyTM.pair (PolyTM.cons_bits false (PolyTM.comp hb
        (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := encBool) (fun _ => rfl)))) hrest
    obtain ⟨m⟩ := hpack
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    rcases x with ⟨⟨g, rest⟩, h1⟩
    cases g with
    | const b => simpa [encRawGate, encProd] using m.outputsFun ⟨(.const b, rest), h1⟩
    | not s => simp [encRawGate] at h1
    | and s₁ s₂ => simp [encRawGate] at h1
  exact PolyTM.of_eq (fun p => by simp) (PolyTM.ite_subtype (f := _root_.id) (g := _root_.id) hc1 hT hF)

end Helpers

/-! ## Section 1A: Flat Circuit Representation `UCirc` & `PairedWord` Circuit Builders -/

section UCircPairedWord

/-- Flat circuit builder state `(numInputs, numGates, gatesRev)` with `gatesRev = gates.reverse`. -/
abbrev UCirc := ℕ × ℕ × List RawGate

abbrev encUCirc : UCirc → List Bool :=
  encProd encNat (encProd encNat (encList encRawGate))

lemma HasPolySplitter.prod {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (hb : HasPolySplitter eb) :
    HasPolySplitter (encProd ea eb) :=
  HasPolySplitter.of_map (fun p : α × β => (ea p.1, p.2))
    (fun p => by
      simp only [encProd, encPair]
      induction ea p.1 with
      | nil => rfl
      | cons b bs ih => simp [encList, encBool, ih])
    ((splitEncList splitEncBool).append hb)

lemma splitEncUCirc : HasPolySplitter encUCirc :=
  HasPolySplitter.prod (HasPolySplitter.prod (splitEncList splitEncRawGate))

/-- Erase dependent bounds from a `Gate`. -/
def gateToRaw {numInputs k : ℕ} : Gate numInputs k → RawGate
  | .const b => .const b
  | .not s => .not s.1
  | .and s₁ s₂ => .and s₁.1 s₂.1

lemma encRawGate_gateToRaw {numInputs k : ℕ} (g : Gate numInputs k) :
    encRawGate (gateToRaw g) = encGate g := by
  cases g <;> rfl

/-- Canonical flat representation of a `BoolCircuit`. -/
def uCircOfBoolCircuit (C : BoolCircuit) : UCirc :=
  (C.numInputs, C.numGates, ((List.finRange C.numGates).map fun k => gateToRaw (C.gates k)).reverse)

lemma encBoolCircuit_eq_uCirc (C : BoolCircuit) :
    encBoolCircuit C =
      encNat (uCircOfBoolCircuit C).1 ++ encNat (uCircOfBoolCircuit C).2.1 ++
      encList encRawGate (uCircOfBoolCircuit C).2.2.reverse := by
  unfold encBoolCircuit uCircOfBoolCircuit
  simp only [List.reverse_reverse]
  congr 1
  have hmap : ∀ l : List (Fin C.numGates),
      encList (fun k : Fin C.numGates => encGate (C.gates k)) l =
      encList encRawGate (l.map fun k => gateToRaw (C.gates k)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, encList, encRawGate_gateToRaw, ih]
  exact hmap (List.finRange C.numGates)

lemma uCircOfBoolCircuit_addGate (C : BoolCircuit) (g : Gate C.numInputs C.numGates) :
    uCircOfBoolCircuit (C.addGate g) =
      ((uCircOfBoolCircuit C).1, (uCircOfBoolCircuit C).2.1 + 1,
       gateToRaw g :: (uCircOfBoolCircuit C).2.2) := by
  unfold uCircOfBoolCircuit BoolCircuit.addGate
  dsimp only
  congr 2
  have hfin : (List.finRange (C.numGates + 1)).map (fun k : Fin (C.numGates + 1) =>
      gateToRaw (if h : k.1 < C.numGates then C.gates ⟨k.1, h⟩
        else cast (congrArg (Gate C.numInputs) (by omega : C.numGates = k.1)) g)) =
      ((List.finRange C.numGates).map fun k => gateToRaw (C.gates k)) ++ [gateToRaw g] := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      by_cases hlt : i < C.numGates
      · rw [dif_pos hlt, List.getElem_append_left (by simp [List.length_finRange]; omega)]
        simp only [List.getElem_map]
        have hcong : ∀ k₁ k₂ : Fin C.numGates, k₁ = k₂ → gateToRaw (C.gates k₁) = gateToRaw (C.gates k₂) :=
          fun _ _ h => by subst h; rfl
        exact hcong _ _ (by ext; simp [List.getElem_finRange])
      · have heq : i = C.numGates := by omega
        subst heq
        rw [dif_neg (Nat.lt_irrefl _), List.getElem_append_right (by simp [List.length_finRange])]
        simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
        have hcast : ∀ (k : ℕ) (hk : C.numGates = k), gateToRaw (cast (congrArg (Gate C.numInputs) hk) g) = gateToRaw g := by
          intro k hk; subst hk; rfl
        exact hcast _ (by simp [List.getElem_finRange])
  rw [hfin, List.reverse_append]
  rfl

/-- Total wire count of a `UCirc`. -/
def uNumWires (c : UCirc) : ℕ := c.1 + c.2.1

/-- Push a single `RawGate` onto `c`, returning `(c', newWire)`. -/
def uPushGate (c : UCirc) (g : RawGate) : UCirc × ℕ :=
  ((c.1, c.2.1 + 1, g :: c.2.2), c.1 + c.2.1)

lemma uNumWires_polyTM : PolyTM encUCirc encNat uNumWires :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (k := fun p : ℕ × ℕ => p.1 + p.2)
      (PolyTM.fst (eb := encNat) (ec := encProd encNat (encList encRawGate)))
      (PolyTM.fst_of (PolyTM.snd (eb := encNat) (ec := encProd encNat (encList encRawGate))))
      PolyTM.natAdd)

lemma uPushGate_polyTM : PolyTM (encProd encUCirc encRawGate) (encProd encUCirc encNat)
    (fun p => uPushGate p.1 p.2) := by
  have hc1 : PolyTM (encProd encUCirc encRawGate) encNat (fun p => p.1.1) :=
    PolyTM.fst_of PolyTM.fst
  have hc21 : PolyTM (encProd encUCirc encRawGate) encNat (fun p => p.1.2.1) :=
    PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hc22 : PolyTM (encProd encUCirc encRawGate) (encList encRawGate) (fun p => p.1.2.2) :=
    PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hg : PolyTM (encProd encUCirc encRawGate) encRawGate Prod.snd := PolyTM.snd
  exact PolyTM.pair
    (PolyTM.pair hc1 (PolyTM.pair (PolyTM.comp hc21 PolyTM.natSucc)
      (PolyTM.comp₂ hg hc22 (PolyTM.listCons encRawGate))))
    (PolyTM.comp₂ hc1 hc21 PolyTM.natAdd)

lemma mkRawConst_polyTM : PolyTM encBool encRawGate RawGate.const := by
  have h := PolyTM.cons_bits false
    (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := encBool) (fun _ => rfl))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun b => by simpa [encRawGate, encBool] using m.outputsFun b⟩⟩

lemma mkRawNot_polyTM : PolyTM encNat encRawGate RawGate.not := by
  have h := PolyTM.cons_bits true (PolyTM.cons_bits false
    (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun n => by simpa [encRawGate] using m.outputsFun n⟩⟩

lemma mkRawAnd_polyTM : PolyTM (encProd encNat encNat) encRawGate (fun p => RawGate.and p.1 p.2) := by
  have h := PolyTM.cons_bits true (PolyTM.cons_bits true
    (PolyTM.append_bits
      (PolyTM.comp PolyTM.fst (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))
      (PolyTM.comp PolyTM.snd (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encRawGate] using m.outputsFun p⟩⟩

/-- Flat mirrors of `cbConst`, `cbNot`, `cbAnd`, `cbOr`, `cbXor`, `cbMux`. -/
def uConst (c : UCirc) (b : Bool) : UCirc × ℕ := uPushGate c (.const b)

def uNot (c : UCirc) (a : ℕ) : UCirc × ℕ :=
  uPushGate c (if a < uNumWires c then .not a else .const false)

def uAnd (c : UCirc) (a b : ℕ) : UCirc × ℕ :=
  uPushGate c (if a < uNumWires c ∧ b < uNumWires c then .and a b else .const false)

def uOr (c : UCirc) (a b : ℕ) : UCirc × ℕ :=
  let r1 := uNot c a
  let r2 := uNot r1.1 b
  let r3 := uAnd r2.1 r1.2 r2.2
  uNot r3.1 r3.2

def uXor (c : UCirc) (a b : ℕ) : UCirc × ℕ :=
  let r1 := uNot c a
  let r2 := uNot r1.1 b
  let r3 := uAnd r2.1 a r2.2
  let r4 := uAnd r3.1 r1.2 b
  uOr r4.1 r3.2 r4.2

def uMux (c : UCirc) (sel a b : ℕ) : UCirc × ℕ :=
  let r1 := uNot c sel
  let r2 := uAnd r1.1 sel a
  let r3 := uAnd r2.1 r1.2 b
  uOr r3.1 r2.2 r3.2

/-- Exact gate-list growth invariant: `uCircOfBoolCircuit` commutes with `cbConst`..`cbMux`. -/
lemma uConst_eq (C : BoolCircuit) (b : Bool) :
    uConst (uCircOfBoolCircuit C) b = (uCircOfBoolCircuit (cbConst C b).1, (cbConst C b).2) := by
  unfold uConst cbConst uPushGate
  rw [uCircOfBoolCircuit_addGate]
  rfl

lemma uNot_eq (C : BoolCircuit) (a : ℕ) :
    uNot (uCircOfBoolCircuit C) a = (uCircOfBoolCircuit (cbNot C a).1, (cbNot C a).2) := by
  unfold uNot cbNot uPushGate uNumWires
  rw [uCircOfBoolCircuit_addGate]
  dsimp only [uCircOfBoolCircuit]
  split_ifs with h <;> rfl

lemma uAnd_eq (C : BoolCircuit) (a b : ℕ) :
    uAnd (uCircOfBoolCircuit C) a b = (uCircOfBoolCircuit (cbAnd C a b).1, (cbAnd C a b).2) := by
  unfold uAnd cbAnd uPushGate uNumWires
  rw [uCircOfBoolCircuit_addGate]
  dsimp only [uCircOfBoolCircuit]
  split_ifs with h <;> rfl

lemma uOr_eq (C : BoolCircuit) (a b : ℕ) :
    uOr (uCircOfBoolCircuit C) a b = (uCircOfBoolCircuit (cbOr C a b).1, (cbOr C a b).2) := by
  simp [uOr, cbOr, uNot_eq, uAnd_eq]

lemma uXor_eq (C : BoolCircuit) (a b : ℕ) :
    uXor (uCircOfBoolCircuit C) a b = (uCircOfBoolCircuit (cbXor C a b).1, (cbXor C a b).2) := by
  simp [uXor, cbXor, uNot_eq, uAnd_eq, uOr_eq]

lemma uMux_eq (C : BoolCircuit) (sel a b : ℕ) :
    uMux (uCircOfBoolCircuit C) sel a b = (uCircOfBoolCircuit (cbMux C sel a b).1, (cbMux C sel a b).2) := by
  simp [uMux, cbMux, uNot_eq, uAnd_eq, uOr_eq]

/-- `PolyTM` for `uConst`, `uNot`, `uAnd`, `uOr`, `uXor`, `uMux`. -/
lemma uConst_polyTM : PolyTM (encProd encUCirc encBool) (encProd encUCirc encNat) (fun p => uConst p.1 p.2) :=
  PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd mkRawConst_polyTM) uPushGate_polyTM

lemma uNot_polyTM : PolyTM (encProd encUCirc encNat) (encProd encUCirc encNat) (fun p => uNot p.1 p.2) := by
  have hcond : PolyTM (encProd encUCirc encNat) encBool (fun p => decide (p.2 < uNumWires p.1)) :=
    PolyTM.comp₂ PolyTM.snd (PolyTM.comp PolyTM.fst uNumWires_polyTM) PolyTM.natBlt
  have hgate : PolyTM (encProd encUCirc encNat) encRawGate
      (fun p => if p.2 < uNumWires p.1 then .not p.2 else .const false) :=
    PolyTM.of_eq (fun p => by simp)
      (PolyTM.ite hcond (PolyTM.comp PolyTM.snd mkRawNot_polyTM) (PolyTM.const _ encRawGate (.const false)))
  exact PolyTM.comp₂ PolyTM.fst hgate uPushGate_polyTM

lemma uAnd_polyTM : PolyTM (encProd encUCirc (encProd encNat encNat)) (encProd encUCirc encNat)
    (fun p => uAnd p.1 p.2.1 p.2.2) := by
  have hnw : PolyTM (encProd encUCirc (encProd encNat encNat)) encNat (fun p => uNumWires p.1) :=
    PolyTM.comp PolyTM.fst uNumWires_polyTM
  have hcond : PolyTM (encProd encUCirc (encProd encNat encNat)) encBool
      (fun p => decide (p.2.1 < uNumWires p.1) && decide (p.2.2 < uNumWires p.1)) :=
    PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) hnw PolyTM.natBlt)
      (PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) hnw PolyTM.natBlt) PolyTM.band
  have hgate : PolyTM (encProd encUCirc (encProd encNat encNat)) encRawGate
      (fun p => if p.2.1 < uNumWires p.1 ∧ p.2.2 < uNumWires p.1 then .and p.2.1 p.2.2 else .const false) :=
    PolyTM.of_eq (fun p => by by_cases h1 : p.2.1 < uNumWires p.1 <;> by_cases h2 : p.2.2 < uNumWires p.1 <;> simp [h1, h2])
      (PolyTM.ite hcond (PolyTM.comp PolyTM.snd mkRawAnd_polyTM) (PolyTM.const _ encRawGate (.const false)))
  exact PolyTM.comp₂ PolyTM.fst hgate uPushGate_polyTM

lemma uOr_polyTM : PolyTM (encProd encUCirc (encProd encNat encNat)) (encProd encUCirc encNat)
    (fun p => uOr p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd encNat encNat)
  have hr1 : PolyTM eIn (encProd encUCirc encNat) (fun p => uNot p.1 p.2.1) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.fst_of PolyTM.snd) uNot_polyTM
  have hr2 : PolyTM eIn (encProd encUCirc encNat) (fun p => uNot (uNot p.1 p.2.1).1 p.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.snd_of PolyTM.snd) uNot_polyTM
  have hr3 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uNot (uNot p.1 p.2.1).1 p.2.2).1 (uNot p.1 p.2.1).2 (uNot (uNot p.1 p.2.1).1 p.2.2).2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) uAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hr3 uNot_polyTM)

lemma uXor_polyTM : PolyTM (encProd encUCirc (encProd encNat encNat)) (encProd encUCirc encNat)
    (fun p => uXor p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd encNat encNat)
  have hr1 : PolyTM eIn (encProd encUCirc encNat) (fun p => uNot p.1 p.2.1) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.fst_of PolyTM.snd) uNot_polyTM
  have hr2 : PolyTM eIn (encProd encUCirc encNat) (fun p => uNot (uNot p.1 p.2.1).1 p.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.snd_of PolyTM.snd) uNot_polyTM
  have hr3 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uNot (uNot p.1 p.2.1).1 p.2.2).1 p.2.1 (uNot (uNot p.1 p.2.1).1 p.2.2).2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of hr2)) uAnd_polyTM
  have hr4 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uAnd (uNot (uNot p.1 p.2.1).1 p.2.2).1 p.2.1 (uNot (uNot p.1 p.2.1).1 p.2.2).2).1
        (uNot p.1 p.2.1).2 p.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of PolyTM.snd)) uAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4)) uOr_polyTM)

lemma uMux_polyTM : PolyTM (encProd encUCirc (encProd encNat (encProd encNat encNat))) (encProd encUCirc encNat)
    (fun p => uMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUCirc (encProd encNat (encProd encNat encNat))
  have hsel : PolyTM eIn encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have ha : PolyTM eIn encNat (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hb : PolyTM eIn encNat (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hr1 : PolyTM eIn (encProd encUCirc encNat) (fun p => uNot p.1 p.2.1) :=
    PolyTM.comp₂ PolyTM.fst hsel uNot_polyTM
  have hr2 : PolyTM eIn (encProd encUCirc encNat) (fun p => uAnd (uNot p.1 p.2.1).1 p.2.1 p.2.2.1) :=
    PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair hsel ha) uAnd_polyTM
  have hr3 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uAnd (uNot p.1 p.2.1).1 p.2.1 p.2.2.1).1 (uNot p.1 p.2.1).2 p.2.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) hb) uAnd_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr3)) uOr_polyTM)

/-- Uniform encoding-length growth bound for pushing a gate whose wire refs are `< c.1 + c.2.1`. -/
lemma encUCirc_uPushGate_le (c : UCirc) (g : RawGate) {M : ℕ} (hg : (encRawGate g).length ≤ M) :
    (encUCirc (uPushGate c g).1).length ≤ (encUCirc c).length + M + 10 := by
  unfold uPushGate encUCirc
  rw [encProd_length, encProd_length, encProd_length, encProd_length]
  simp only [encList, List.length_cons, List.length_append]
  have hsucc : (encNat (c.2.1 + 1)).length ≤ (encNat c.2.1).length + 4 := by
    have h1 := encNat_length_eq (c.2.1 + 1)
    have h2 := encNat_length_eq c.2.1
    have hb1 := natBitsLSB_length_le (c.2.1 + 1)
    have hb2 : natBitLen (c.2.1 + 1) ≤ natBitLen c.2.1 + 1 := by
      unfold natBitLen
      have hlt : c.2.1 + 1 < 2 ^ (Nat.log 2 c.2.1 + 2) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) c.2.1
        rw [pow_succ']; omega
      have hlog := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (Nat.succ_ne_zero _)).mpr hlt
      rw [Nat.succ_eq_add_one] at hlog
      omega
    have hge : natBitLen c.2.1 ≤ (natBitsLSB c.2.1).length + 1 := by
      cases h0 : c.2.1 with
      | zero => simp [natBitLen, natBitsLSB]
      | succ m =>
        have hlsb := lsbVal_natBitsLSB (m + 1)
        have hlt : lsbVal (natBitsLSB (m + 1)) < 2 ^ (natBitsLSB (m + 1)).length := by
          clear hlsb
          induction natBitsLSB (m + 1) with
          | nil => simp [lsbVal]
          | cons b t ih => simp only [lsbVal, List.length_cons, pow_succ']; cases b <;> simp <;> omega
        rw [hlsb] at hlt
        have hlog := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (Nat.succ_ne_zero m)).mpr hlt
        rw [Nat.succ_eq_add_one] at hlog
        unfold natBitLen; omega
    omega
  omega

/-- Growth of `encUCirc` for `uConst`, `uNot`, `uAnd`, `uOr`, `uXor`, `uMux`. -/
lemma uConst_enc_le (c : UCirc) (b : Bool) :
    (uConst c b).1.1 = c.1 ∧ (uConst c b).1.2.1 = c.2.1 + 1 ∧
    (uConst c b).2 = c.1 + c.2.1 ∧
    (encUCirc (uConst c b).1).length ≤ (encUCirc c).length + 12 := by
  unfold uConst
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h := encUCirc_uPushGate_le c (.const b) (M := 2) (by simp [encRawGate])
  omega

lemma natBitLen_add_le' (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b + 1 := by
  have h1 := lt_two_pow_natBitLen a
  have h2 := lt_two_pow_natBitLen b
  have h3 : a + b < 2 ^ (natBitLen a + natBitLen b + 1) := by
    have ha : 1 ≤ 2 ^ natBitLen a := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ natBitLen b := Nat.one_le_two_pow
    rw [pow_succ', pow_add]; nlinarith
  exact natBitLen_le_of_lt_two_pow (by omega) h3

lemma natBitLen_uNumWires_le (c : UCirc) :
    natBitLen (uNumWires c) ≤ (encUCirc c).length + 1 := by
  unfold uNumWires
  have h1 := natBitLen_add_le' c.1 c.2.1
  have hsum : (encNat c.1).length + (encNat c.2.1).length ≤ (encUCirc c).length := by
    unfold encUCirc; rw [encProd_length, encProd_length]; omega
  have h2' := natBitLen_le_encNat_length c.1
  have h3' := natBitLen_le_encNat_length c.2.1
  omega

lemma uNot_enc_le (c : UCirc) (a : ℕ) :
    (uNot c a).1.1 = c.1 ∧ (uNot c a).1.2.1 = c.2.1 + 1 ∧
    (uNot c a).2 = c.1 + c.2.1 ∧
    (encUCirc (uNot c a).1).length ≤ (encUCirc c).length + 4 * natBitLen (uNumWires c) + 14 := by
  unfold uNot
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hg : (encRawGate (if a < uNumWires c then .not a else .const false)).length ≤
      4 * natBitLen (uNumWires c) + 4 := by
    split_ifs with h
    · exact encRawGate_length_le (.not a) (uNumWires c) (le_of_lt h)
    · simp [encRawGate]
  have h := encUCirc_uPushGate_le c _ hg
  omega

lemma uAnd_enc_le (c : UCirc) (a b : ℕ) :
    (uAnd c a b).1.1 = c.1 ∧ (uAnd c a b).1.2.1 = c.2.1 + 1 ∧
    (uAnd c a b).2 = c.1 + c.2.1 ∧
    (encUCirc (uAnd c a b).1).length ≤ (encUCirc c).length + 4 * natBitLen (uNumWires c) + 14 := by
  unfold uAnd
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hg : (encRawGate (if a < uNumWires c ∧ b < uNumWires c then .and a b else .const false)).length ≤
      4 * natBitLen (uNumWires c) + 4 := by
    split_ifs with h
    · exact encRawGate_length_le (.and a b) (uNumWires c) ⟨le_of_lt h.1, le_of_lt h.2⟩
    · simp [encRawGate]
  have h := encUCirc_uPushGate_le c _ hg
  omega

lemma natBitLen_mono' {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen; have := Nat.log_mono_right (b := 2) h; omega

lemma uOr_enc_le (c : UCirc) (a b : ℕ) :
    (uOr c a b).1.1 = c.1 ∧ (uOr c a b).1.2.1 = c.2.1 + 4 ∧
    (uOr c a b).2 = c.1 + c.2.1 + 3 ∧
    (encUCirc (uOr c a b).1).length ≤ (encUCirc c).length + 16 * natBitLen (uNumWires c + 4) + 56 := by
  unfold uOr; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := uNot_enc_le c a
  obtain ⟨h2a, h2b, _, h2e⟩ := uNot_enc_le (uNot c a).1 b
  obtain ⟨h3a, h3b, _, h3e⟩ := uAnd_enc_le (uNot (uNot c a).1 b).1 (uNot c a).2 (uNot (uNot c a).1 b).2
  obtain ⟨h4a, h4b, h4w, h4e⟩ := uNot_enc_le (uAnd (uNot (uNot c a).1 b).1 (uNot c a).2 (uNot (uNot c a).1 b).2).1
    (uAnd (uNot (uNot c a).1 b).1 (uNot c a).2 (uNot (uNot c a).1 b).2).2
  have hn0 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + 4) := natBitLen_mono' (by omega)
  have hn1 : natBitLen (uNumWires (uNot c a).1) ≤ natBitLen (uNumWires c + 4) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn2 : natBitLen (uNumWires (uNot (uNot c a).1 b).1) ≤ natBitLen (uNumWires c + 4) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires (uAnd (uNot (uNot c a).1 b).1 (uNot c a).2 (uNot (uNot c a).1 b).2).1) ≤
      natBitLen (uNumWires c + 4) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma uXor_enc_le (c : UCirc) (a b : ℕ) :
    (uXor c a b).1.1 = c.1 ∧ (uXor c a b).1.2.1 = c.2.1 + 8 ∧
    (uXor c a b).2 = c.1 + c.2.1 + 7 ∧
    (encUCirc (uXor c a b).1).length ≤ (encUCirc c).length + 32 * natBitLen (uNumWires c + 8) + 112 := by
  unfold uXor; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := uNot_enc_le c a
  obtain ⟨h2a, h2b, _, h2e⟩ := uNot_enc_le (uNot c a).1 b
  obtain ⟨h3a, h3b, _, h3e⟩ := uAnd_enc_le (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2
  obtain ⟨h4a, h4b, _, h4e⟩ := uAnd_enc_le (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).1 (uNot c a).2 b
  obtain ⟨h5a, h5b, h5w, h5e⟩ := uOr_enc_le
    (uAnd (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).1 (uNot c a).2 b).1
    (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).2
    (uAnd (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).1 (uNot c a).2 b).2
  have hn0 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + 8) := natBitLen_mono' (by omega)
  have hn1 : natBitLen (uNumWires (uNot c a).1) ≤ natBitLen (uNumWires c + 8) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn2 : natBitLen (uNumWires (uNot (uNot c a).1 b).1) ≤ natBitLen (uNumWires c + 8) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).1) ≤
      natBitLen (uNumWires c + 8) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn4 : natBitLen (uNumWires (uAnd (uAnd (uNot (uNot c a).1 b).1 a (uNot (uNot c a).1 b).2).1 (uNot c a).2 b).1 + 4) ≤
      natBitLen (uNumWires c + 8) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma uMux_enc_le (c : UCirc) (sel a b : ℕ) :
    (uMux c sel a b).1.1 = c.1 ∧ (uMux c sel a b).1.2.1 = c.2.1 + 7 ∧
    (uMux c sel a b).2 = c.1 + c.2.1 + 6 ∧
    (encUCirc (uMux c sel a b).1).length ≤ (encUCirc c).length + 28 * natBitLen (uNumWires c + 7) + 98 := by
  unfold uMux; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := uNot_enc_le c sel
  obtain ⟨h2a, h2b, _, h2e⟩ := uAnd_enc_le (uNot c sel).1 sel a
  obtain ⟨h3a, h3b, _, h3e⟩ := uAnd_enc_le (uAnd (uNot c sel).1 sel a).1 (uNot c sel).2 b
  obtain ⟨h4a, h4b, h4w, h4e⟩ := uOr_enc_le
    (uAnd (uAnd (uNot c sel).1 sel a).1 (uNot c sel).2 b).1
    (uAnd (uNot c sel).1 sel a).2
    (uAnd (uAnd (uNot c sel).1 sel a).1 (uNot c sel).2 b).2
  have hn0 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + 7) := natBitLen_mono' (by omega)
  have hn1 : natBitLen (uNumWires (uNot c sel).1) ≤ natBitLen (uNumWires c + 7) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn2 : natBitLen (uNumWires (uAnd (uNot c sel).1 sel a).1) ≤ natBitLen (uNumWires c + 7) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires (uAnd (uAnd (uNot c sel).1 sel a).1 (uNot c sel).2 b).1 + 4) ≤
      natBitLen (uNumWires c + 7) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma natBitLen_uNumWires_add_le (c : UCirc) (k : ℕ) :
    natBitLen (uNumWires c + k) ≤ (encUCirc c).length + k + 3 := by
  have h1 := natBitLen_add_le' (uNumWires c) k
  have h2 := natBitLen_uNumWires_le c
  have h3 : natBitLen k ≤ k + 1 := by unfold natBitLen; have := Nat.log_le_self 2 k; omega
  omega

/-- Mirror of `cbConstNat`: builds `L` constant gates for bits `0 .. L-1` of `n`. -/
def uConstNat (c : UCirc) : ℕ → ℕ → UCirc × List ℕ
  | 0, _ => (c, [])
  | L + 1, n =>
    let r0 := uConst c (n.testBit 0)
    let r1 := uConstNat r0.1 L (n / 2)
    (r1.1, r0.2 :: r1.2)

lemma uConstNat_eq (C : BoolCircuit) (L n : ℕ) :
    uConstNat (uCircOfBoolCircuit C) L n =
      (uCircOfBoolCircuit (cbConstNat C L n).1, List.ofFn (cbConstNat C L n).2) := by
  induction L generalizing C n with
  | zero => simp [uConstNat, cbConstNat]
  | succ L ih =>
    simp only [uConstNat, cbConstNat, uConst_eq, ih, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

lemma uConstNat_enc_le (c : UCirc) (L n : ℕ) :
    (uConstNat c L n).1.1 = c.1 ∧ (uConstNat c L n).1.2.1 = c.2.1 + L ∧
    (uConstNat c L n).2.length = L ∧
    (∀ w ∈ (uConstNat c L n).2, w < uNumWires c + L) ∧
    (encUCirc (uConstNat c L n).1).length ≤ (encUCirc c).length + 12 * L := by
  induction L generalizing c n with
  | zero => simp [uConstNat]
  | succ L ih =>
    unfold uConstNat; dsimp only
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uConst_enc_le c (n.testBit 0)
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := ih (uConst c (n.testBit 0)).1 (n / 2)
    refine ⟨by omega, by omega, by rw [List.length_cons, h2l], ?_, by omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | ht
    · unfold uNumWires; omega
    · have := h2m w ht; unfold uNumWires at this ⊢; omega

lemma uConstNat_polyTM :
    PolyTM (encProd encUCirc (encProd encUnary encNat)) (encProd encUCirc (encList encNat))
      (fun p => uConstNat p.1 p.2.1 p.2.2) := by
  let S := (UCirc × List ℕ) × ℕ
  let eS : S → List Bool := encProd (encProd encUCirc (encList encNat)) encNat
  let step : Unit × S × ℕ → S := fun t =>
    let r := uConst t.2.1.1.1 (t.2.1.2 % 2 == 1)
    ((r.1, r.2 :: t.2.1.1.2), t.2.1.2 / 2)
  let eIn := encProd (fun _ : Unit => ([] : List Bool)) (encProd eS encNat)
  have hstep : PolyTM eIn eS step := by
    have hsnd : PolyTM eIn (encProd eS encNat) Prod.snd :=
      PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd eS encNat)
    have hc : PolyTM eIn encUCirc (fun t => t.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hws : PolyTM eIn (encList encNat) (fun t => t.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hn : PolyTM eIn encNat (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of hsnd)
    have hr : PolyTM eIn (encProd encUCirc encNat) (fun t => uConst t.2.1.1.1 (t.2.1.2 % 2 == 1)) :=
      PolyTM.comp₂ hc (PolyTM.comp hn PolyTM.natOdd) uConst_polyTM
    exact PolyTM.pair
      (PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hws (PolyTM.listCons encNat)))
      (PolyTM.comp hn PolyTM.natDiv2)
  have hInv : ∀ (k : ℕ) (c : UCirc) (acc : List ℕ) (n : ℕ),
      let r := (List.range k).foldl (fun s _ => step ((), s, 0)) ((c, acc), n)
      r.1.1 = (uConstNat c k n).1 ∧
      r.1.2.reverse = acc.reverse ++ (uConstNat c k n).2 ∧
      r.2 = n / 2 ^ k := by
    intro k
    induction k with
    | zero => intro c acc n; simp [uConstNat]
    | succ k ih =>
      intro c acc n
      rw [List.range_succ_eq_map, List.foldl_cons]
      have hfold_map : ∀ (l : List ℕ) (s : S),
          (l.map Nat.succ).foldl (fun s _ => step ((), s, 0)) s =
          l.foldl (fun s _ => step ((), s, 0)) s := by
        intro l; induction l with
        | nil => intro s; rfl
        | cons _ t iht => intro s; exact iht _
      rw [hfold_map]
      have htb : n.testBit 0 = (n % 2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
      have h1 := ih (uConst c (n % 2 == 1)).1 ((uConst c (n % 2 == 1)).2 :: acc) (n / 2)
      refine ⟨?_, ?_, ?_⟩
      · rw [uConstNat, htb]; exact h1.1
      · rw [uConstNat, htb]; dsimp only [step] at h1 ⊢
        rw [h1.2.1, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [h1.2.2, Nat.div_div_eq_div_mul, ← pow_succ']
  let eArg := encProd encUCirc (encProd encUnary encNat)
  have hL : PolyTM eArg encNat (fun p => p.2.1) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := _root_.id)
        (PolyTM.fst_of (PolyTM.snd (eb := encUCirc) (ec := encProd encUnary encNat)))
        PolyTM.unaryToNat)
  have hinit : PolyTM eArg eS (fun p => ((p.1, []), p.2.2)) :=
    PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.listNil _ encNat)) (PolyTM.snd_of PolyTM.snd)
  have hloop := PolyTM.natLoop_on (PolyTM.const eArg (fun _ : Unit => ([] : List Bool)) ()) hinit hL
    Polynomial.X (fun p => by
      have h1 : p.2.1 ≤ (encUnary p.2.1).length := by simp [encUnary]
      have h2 := le_trans (left_le_encProd_length encUnary encNat p.2)
        (right_le_encProd_length encUCirc (encProd encUnary encNat) p)
      dsimp only [eArg]; simp only [Polynomial.eval_X]; omega)
    hstep
    (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 120 * Polynomial.X + Polynomial.C 60)
    (fun p k hk => by
      have hstep_indep : ∀ (l : List ℕ) (s : S),
          l.foldl (fun s i => step ((), s, i)) s = l.foldl (fun s _ => step ((), s, 0)) s := by
        intro l; induction l with
        | nil => intro s; rfl
        | cons _ t iht => intro s; exact iht _
      rw [hstep_indep]
      obtain ⟨h1, h2, h3⟩ := hInv k p.1 [] p.2.2
      obtain ⟨_, _, hlen, hmem, henc⟩ := uConstNat_enc_le p.1 k p.2.2
      dsimp only [eS]
      rw [encProd_length, encProd_length, h1, h3]
      have hrev_len : (encList encNat ((List.range k).foldl (fun s _ => step ((), s, 0)) ((p.1, []), p.2.2)).1.2).length =
          (encList encNat (uConstNat p.1 k p.2.2).2).length := by
        have heq : ((List.range k).foldl (fun s _ => step ((), s, 0)) ((p.1, []), p.2.2)).1.2 =
            (uConstNat p.1 k p.2.2).2.reverse := by
          have := congrArg List.reverse h2; simpa using this
        rw [heq]; exact encList_length_reverse encNat _
      rw [hrev_len]
      dsimp only [eArg]
      have hc_le : (encUCirc p.1).length ≤ (encProd encUCirc (encProd encUnary encNat) p).length :=
        left_le_encProd_length encUCirc _ p
      have hk_le : k ≤ (encProd encUCirc (encProd encUnary encNat) p).length := by
        have h1' : p.2.1 ≤ (encUnary p.2.1).length := by simp [encUnary]
        have h2' := le_trans (left_le_encProd_length encUnary encNat p.2)
          (right_le_encProd_length encUCirc (encProd encUnary encNat) p)
        omega
      have hn_le : (encNat (p.2.2 / 2 ^ k)).length ≤ 2 * (encProd encUCirc (encProd encUnary encNat) p).length + 1 := by
        have hle1 := encNat_length_le (p.2.2 / 2 ^ k)
        have hle2 : ConnLean.natBitLen (p.2.2 / 2 ^ k) ≤ ConnLean.natBitLen p.2.2 :=
          natBitLen_mono' (Nat.div_le_self _ _)
        have hle3 := le_trans (natBitLen_le_encNat_length p.2.2)
          (le_trans (right_le_encProd_length encUnary encNat p.2)
            (right_le_encProd_length encUCirc (encProd encUnary encNat) p))
        omega
      have hws_le : (encList encNat (uConstNat p.1 k p.2.2).2).length ≤
          k * (2 * ((encUCirc p.1).length + k + 3) + 2) + 1 := by
        have h := encList_length_le_of_forall encNat (uConstNat p.1 k p.2.2).2
          (2 * ((encUCirc p.1).length + k + 3) + 1) (fun w hw => by
            have hlt := hmem w hw
            have hb1 := encNat_length_le w
            have hb2 := le_trans (natBitLen_mono' (le_of_lt hlt)) (natBitLen_uNumWires_add_le p.1 k)
            omega)
        rw [hlen] at h; exact h
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hres := PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of hloop))
    (PolyTM.comp (PolyTM.snd_of (PolyTM.fst_of hloop)) (PolyTM.listReverse splitEncNat))
  refine PolyTM.of_eq (fun p => ?_) hres
  have hstep_indep : ∀ (l : List ℕ) (s : S),
      l.foldl (fun s i => step ((), s, i)) s = l.foldl (fun s _ => step ((), s, 0)) s := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons _ t iht => intro s; exact iht _
  dsimp only [Function.comp_apply]
  rw [hstep_indep]
  obtain ⟨h1, h2, _⟩ := hInv p.2.1 p.1 [] p.2.2
  simp only [List.reverse_nil, List.nil_append] at h2
  exact Prod.ext h1 h2

/-- Mirror of `cbFullAdder`. -/
def uFullAdder (c : UCirc) (a b cin : ℕ) : UCirc × ℕ × ℕ :=
  let r1 := uXor c a b
  let r2 := uXor r1.1 r1.2 cin
  let r3 := uAnd r2.1 a b
  let r4 := uAnd r3.1 r1.2 cin
  let r5 := uOr r4.1 r3.2 r4.2
  (r5.1, r2.2, r5.2)

lemma uFullAdder_eq (C : BoolCircuit) (a b cin : ℕ) :
    uFullAdder (uCircOfBoolCircuit C) a b cin =
      (uCircOfBoolCircuit (cbFullAdder C a b cin).1,
       (cbFullAdder C a b cin).2.1, (cbFullAdder C a b cin).2.2) := by
  simp [uFullAdder, cbFullAdder, uXor_eq, uAnd_eq, uOr_eq]

lemma uFullAdder_polyTM :
    PolyTM (encProd encUCirc (encProd encNat (encProd encNat encNat)))
      (encProd encUCirc (encProd encNat encNat))
      (fun p => uFullAdder p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUCirc (encProd encNat (encProd encNat encNat))
  have ha : PolyTM eIn encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM eIn encNat (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hcin : PolyTM eIn encNat (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hr1 : PolyTM eIn (encProd encUCirc encNat) (fun p => uXor p.1 p.2.1 p.2.2.1) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.pair ha hb) uXor_polyTM
  have hr2 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair (PolyTM.snd_of hr1) hcin) uXor_polyTM
  have hr3 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1 p.2.1 p.2.2.1) :=
    PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair ha hb) uAnd_polyTM
  have hr4 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uAnd (uAnd (uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1 p.2.1 p.2.2.1).1
        (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr1) hcin) uAnd_polyTM
  have hr5 : PolyTM eIn (encProd encUCirc encNat)
      (fun p => uOr (uAnd (uAnd (uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1 p.2.1 p.2.2.1).1
        (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1
        (uAnd (uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1 p.2.1 p.2.2.1).2
        (uAnd (uAnd (uXor (uXor p.1 p.2.1 p.2.2.1).1 (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).1 p.2.1 p.2.2.1).1
        (uXor p.1 p.2.1 p.2.2.1).2 p.2.2.2).2) :=
    PolyTM.comp₂ (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4)) uOr_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr5)))

lemma uFullAdder_enc_le (c : UCirc) (a b cin : ℕ) :
    (uFullAdder c a b cin).1.1 = c.1 ∧ (uFullAdder c a b cin).1.2.1 = c.2.1 + 22 ∧
    (uFullAdder c a b cin).2.1 < uNumWires c + 22 ∧ (uFullAdder c a b cin).2.2 < uNumWires c + 22 ∧
    (encUCirc (uFullAdder c a b cin).1).length ≤ (encUCirc c).length + 88 * natBitLen (uNumWires c + 22) + 308 := by
  unfold uFullAdder; dsimp only
  obtain ⟨h1a, h1b, h1w, h1e⟩ := uXor_enc_le c a b
  obtain ⟨h2a, h2b, h2w, h2e⟩ := uXor_enc_le (uXor c a b).1 (uXor c a b).2 cin
  obtain ⟨h3a, h3b, h3w, h3e⟩ := uAnd_enc_le (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b
  obtain ⟨h4a, h4b, h4w, h4e⟩ := uAnd_enc_le (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).1 (uXor c a b).2 cin
  obtain ⟨h5a, h5b, h5w, h5e⟩ := uOr_enc_le
    (uAnd (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).1 (uXor c a b).2 cin).1
    (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).2
    (uAnd (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).1 (uXor c a b).2 cin).2
  have hn1 : natBitLen (uNumWires c + 8) ≤ natBitLen (uNumWires c + 22) := natBitLen_mono' (by omega)
  have hn2 : natBitLen (uNumWires (uXor c a b).1 + 8) ≤ natBitLen (uNumWires c + 22) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires (uXor (uXor c a b).1 (uXor c a b).2 cin).1) ≤ natBitLen (uNumWires c + 22) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn4 : natBitLen (uNumWires (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).1) ≤ natBitLen (uNumWires c + 22) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn5 : natBitLen (uNumWires (uAnd (uAnd (uXor (uXor c a b).1 (uXor c a b).2 cin).1 a b).1 (uXor c a b).2 cin).1 + 4) ≤
      natBitLen (uNumWires c + 22) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by unfold uNumWires; omega, by unfold uNumWires; omega, by omega⟩

/-- Mirror of `cbRippleAddLoop`. -/
def uRippleAdd (c : UCirc) : List ℕ → List ℕ → ℕ → UCirc × List ℕ × ℕ
  | [], _, cin => (c, [], cin)
  | a :: xs, ys, cin =>
    let r0 := uFullAdder c a (ys.headD 0) cin
    let r1 := uRippleAdd r0.1 xs ys.tail r0.2.2
    (r1.1, r0.2.1 :: r1.2.1, r1.2.2)

lemma uRippleAdd_eq (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) (cin : ℕ) :
    uRippleAdd (uCircOfBoolCircuit C) (List.ofFn x) (List.ofFn y) cin =
      (uCircOfBoolCircuit (cbRippleAddLoop C L x y cin).1,
       List.ofFn (cbRippleAddLoop C L x y cin).2.1,
       (cbRippleAddLoop C L x y cin).2.2) := by
  induction L generalizing C cin with
  | zero => simp [uRippleAdd, cbRippleAddLoop]
  | succ L ih =>
    simp only [List.ofFn_succ, uRippleAdd, cbRippleAddLoop, List.headD_cons, List.tail_cons,
      uFullAdder_eq, ih, Fin.cons_zero, Fin.cons_succ]

lemma uRippleAdd_enc_le (c : UCirc) (xs ys : List ℕ) (cin : ℕ) :
    (uRippleAdd c xs ys cin).1.1 = c.1 ∧
    (uRippleAdd c xs ys cin).1.2.1 = c.2.1 + 22 * xs.length ∧
    (uRippleAdd c xs ys cin).2.1.length = xs.length ∧
    (∀ w ∈ (uRippleAdd c xs ys cin).2.1, w < uNumWires c + 22 * xs.length) ∧
    (uRippleAdd c xs ys cin).2.2 < max (cin + 1) (uNumWires c + 22 * xs.length) ∧
    (encUCirc (uRippleAdd c xs ys cin).1).length ≤
      (encUCirc c).length + xs.length * (88 * natBitLen (uNumWires c + 22 * xs.length) + 308) := by
  induction xs generalizing c ys cin with
  | nil => simp [uRippleAdd]
  | cons a t ih =>
    unfold uRippleAdd; dsimp only
    obtain ⟨h1a, h1b, h1w1, h1w2, h1e⟩ := uFullAdder_enc_le c a (ys.headD 0) cin
    obtain ⟨h2a, h2b, h2l, h2m, h2c, h2e⟩ := ih (uFullAdder c a (ys.headD 0) cin).1 ys.tail (uFullAdder c a (ys.headD 0) cin).2.2
    have hnw1 : uNumWires (uFullAdder c a (ys.headD 0) cin).1 = uNumWires c + 22 := by unfold uNumWires; omega
    have hbl1 : natBitLen (uNumWires c + 22) ≤ natBitLen (uNumWires c + 22 * (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires (uFullAdder c a (ys.headD 0) cin).1 + 22 * t.length) ≤
        natBitLen (uNumWires c + 22 * (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hmul : (t.length + 1) * (88 * natBitLen (uNumWires c + 22 * (t.length + 1)) + 308) =
        t.length * (88 * natBitLen (uNumWires c + 22 * (t.length + 1)) + 308) +
        (88 * natBitLen (uNumWires c + 22 * (t.length + 1)) + 308) := by ring
    have hmul2 := Nat.mul_le_mul_left t.length (show 88 * natBitLen (uNumWires (uFullAdder c a (ys.headD 0) cin).1 + 22 * t.length) + 308 ≤
      88 * natBitLen (uNumWires c + 22 * (t.length + 1)) + 308 by omega)
    refine ⟨by omega, by rw [List.length_cons]; omega, by rw [List.length_cons, h2l, List.length_cons], ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · rw [List.length_cons]; omega
      · have := h2m w ht; rw [List.length_cons]; omega
    · rw [List.length_cons]; omega
    · rw [List.length_cons]; omega

lemma uRippleAdd_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)))
      (encProd encUCirc (encProd (encList encNat) encNat))
      (fun p => uRippleAdd p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let S := (UCirc × List ℕ) × (List ℕ × ℕ)
  let eS : S → List Bool := encProd (encProd encUCirc (encList encNat)) (encProd (encList encNat) encNat)
  let step : Unit × S × ℕ → S := fun t =>
    let r := uFullAdder t.2.1.1.1 t.2.2 (t.2.1.2.1.headD 0) t.2.1.2.2
    ((r.1, r.2.1 :: t.2.1.1.2), (t.2.1.2.1.tail, r.2.2))
  let eIn := encProd (fun _ : Unit => ([] : List Bool)) (encProd eS encNat)
  have hstep : PolyTM eIn eS step := by
    have hsnd : PolyTM eIn (encProd eS encNat) Prod.snd :=
      PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd eS encNat)
    have hc : PolyTM eIn encUCirc (fun t => t.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hacc : PolyTM eIn (encList encNat) (fun t => t.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hys : PolyTM eIn (encList encNat) (fun t => t.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of hsnd))
    have hcin : PolyTM eIn encNat (fun t => t.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of hsnd))
    have ha : PolyTM eIn encNat (fun t => t.2.2) := PolyTM.snd_of hsnd
    have hr := PolyTM.comp₂ hc (PolyTM.pair ha (PolyTM.pair (PolyTM.comp hys (PolyTM.listHeadD splitEncNat 0)) hcin))
      uFullAdder_polyTM
    exact PolyTM.pair
      (PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of hr)) hacc (PolyTM.listCons encNat)))
      (PolyTM.pair (PolyTM.comp hys (PolyTM.listTail splitEncNat)) (PolyTM.snd_of (PolyTM.snd_of hr)))
  have hInv : ∀ (xs : List ℕ) (c : UCirc) (acc ys : List ℕ) (cin : ℕ),
      let r := xs.foldl (fun s a => step ((), s, a)) ((c, acc), (ys, cin))
      r.1.1 = (uRippleAdd c xs ys cin).1 ∧
      r.1.2.reverse = acc.reverse ++ (uRippleAdd c xs ys cin).2.1 ∧
      r.2.1 = ys.drop xs.length ∧
      r.2.2 = (uRippleAdd c xs ys cin).2.2 := by
    intro xs
    induction xs with
    | nil => intro c acc ys cin; simp [uRippleAdd]
    | cons a t ih =>
      intro c acc ys cin
      simp only [List.foldl_cons, step]
      have h1 := ih (uFullAdder c a (ys.headD 0) cin).1 ((uFullAdder c a (ys.headD 0) cin).2.1 :: acc)
        ys.tail (uFullAdder c a (ys.headD 0) cin).2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [uRippleAdd]; exact h1.1
      · rw [uRippleAdd]; dsimp only; rw [h1.2.1, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [h1.2.2.1]; cases ys <;> simp
      · rw [uRippleAdd]; exact h1.2.2.2
  let eArg := encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat))
  have hinit : PolyTM eArg eS (fun p => ((p.1, []), (p.2.2.1, p.2.2.2))) :=
    PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.listNil _ encNat)) (PolyTM.snd_of PolyTM.snd)
  have hxs : PolyTM eArg (encList encNat) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hfold := PolyTM.listFoldl_on (eg := eArg) splitEncNat
    (PolyTM.const eArg (fun _ : Unit => ([] : List Bool)) ()) hinit hxs hstep
    (Polynomial.C 40000 * Polynomial.X * Polynomial.X + Polynomial.C 40000 * Polynomial.X + Polynomial.C 40000)
    (fun p k hk => by
      obtain ⟨h1, h2, h3, h4⟩ := hInv (p.2.1.take k) p.1 [] p.2.2.1 p.2.2.2
      obtain ⟨_, _, hlen, hmem, hcout, henc⟩ := uRippleAdd_enc_le p.1 (p.2.1.take k) p.2.2.1 p.2.2.2
      dsimp only [eS]
      rw [encProd_length (encProd encUCirc (encList encNat)),
          encProd_length encUCirc, encProd_length (encList encNat), h1, h3, h4]
      have hrev_len : (encList encNat ((p.2.1.take k).foldl (fun s a => step ((), s, a)) ((p.1, []), (p.2.2.1, p.2.2.2))).1.2).length =
          (encList encNat (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.1).length := by
        have heq : ((p.2.1.take k).foldl (fun s a => step ((), s, a)) ((p.1, []), (p.2.2.1, p.2.2.2))).1.2 =
            (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.1.reverse := by
          have := congrArg List.reverse h2; simpa using this
        rw [heq]; exact encList_length_reverse encNat _
      rw [hrev_len]
      dsimp only [eArg]
      set N := (encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)) p).length
      have hc_le : (encUCirc p.1).length ≤ N := left_le_encProd_length encUCirc _ p
      have htk_le : (p.2.1.take k).length ≤ N := by
        have h1' : (p.2.1.take k).length ≤ p.2.1.length := by simp
        have h2' := encList_length_ge encNat p.2.1
        have h3' := le_trans (left_le_encProd_length (encList encNat) (encProd (encList encNat) encNat) p.2)
          (right_le_encProd_length encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)) p)
        omega
      have hys_le : (encList encNat (p.2.2.1.drop (p.2.1.take k).length)).length ≤ N :=
        le_trans (encList_length_drop_le' encNat p.2.2.1 _)
          (le_trans (left_le_encProd_length (encList encNat) encNat p.2.2)
            (le_trans (right_le_encProd_length (encList encNat) (encProd (encList encNat) encNat) p.2)
              (right_le_encProd_length encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)) p)))
      have hcin_le : ConnLean.natBitLen p.2.2.2 ≤ N :=
        le_trans (natBitLen_le_encNat_length p.2.2.2)
          (le_trans (right_le_encProd_length (encList encNat) encNat p.2.2)
            (le_trans (right_le_encProd_length (encList encNat) (encProd (encList encNat) encNat) p.2)
              (right_le_encProd_length encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)) p)))
      have hbl_nw : ConnLean.natBitLen (uNumWires p.1 + 22 * (p.2.1.take k).length) ≤ 23 * N + 3 := by
        have := natBitLen_uNumWires_add_le p.1 (22 * (p.2.1.take k).length); omega
      have henc' : (encUCirc (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).1).length ≤
          N + N * (88 * (23 * N + 3) + 308) := by
        have hmul := Nat.mul_le_mul htk_le (show 88 * ConnLean.natBitLen (uNumWires p.1 + 22 * (p.2.1.take k).length) + 308 ≤
          88 * (23 * N + 3) + 308 by omega)
        omega
      have hws_le : (encList encNat (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.1).length ≤
          N * (2 * (23 * N + 3) + 2) + 1 := by
        have h := encList_length_le_of_forall encNat (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.1
          (2 * (23 * N + 3) + 1) (fun w hw => by
            have hb1 := encNat_length_le w
            have hb2 := le_trans (natBitLen_mono' (le_of_lt (hmem w hw))) hbl_nw
            omega)
        rw [hlen] at h
        have hmul := Nat.mul_le_mul_right (2 * (23 * N + 3) + 1 + 1) htk_le
        have hmul' : N * (2 * (23 * N + 3) + 1 + 1) = N * (2 * (23 * N + 3) + 2) := by ring
        omega
      have hcout_le : (encNat (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.2).length ≤ 2 * (23 * N + 4) + 1 := by
        have hb1 := encNat_length_le (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.2
        have hb2 : ConnLean.natBitLen (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.2 ≤ 23 * N + 4 := by
          by_cases hmax : p.2.2.2 + 1 ≤ uNumWires p.1 + 22 * (p.2.1.take k).length
          · have hlt : (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.2 ≤ uNumWires p.1 + 22 * (p.2.1.take k).length := by omega
            exact le_trans (natBitLen_mono' hlt) (by omega)
          · have hlt : (uRippleAdd p.1 (p.2.1.take k) p.2.2.1 p.2.2.2).2.2 ≤ p.2.2.2 := by omega
            exact le_trans (natBitLen_mono' hlt) (by omega)
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hres := PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of hfold))
    (PolyTM.pair (PolyTM.comp (PolyTM.snd_of (PolyTM.fst_of hfold)) (PolyTM.listReverse splitEncNat))
      (PolyTM.snd_of (PolyTM.snd_of hfold)))
  refine PolyTM.of_eq (fun p => ?_) hres
  obtain ⟨h1, h2, _, h4⟩ := hInv p.2.1 p.1 [] p.2.2.1 p.2.2.2
  simp only [Function.comp_apply, List.reverse_nil, List.nil_append] at h2 ⊢
  exact Prod.ext h1 (Prod.ext h2 h4)

/-- Mirror of `cbAdd`. -/
def uAdd (c : UCirc) (x y : List ℕ) : UCirc × List ℕ :=
  let r0 := uConst c false
  let r1 := uRippleAdd r0.1 x y r0.2
  (r1.1, r1.2.1)

lemma uAdd_eq (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) :
    uAdd (uCircOfBoolCircuit C) (List.ofFn x) (List.ofFn y) =
      (uCircOfBoolCircuit (cbAdd C L x y).1, List.ofFn (cbAdd C L x y).2) := by
  simp [uAdd, cbAdd, uConst_eq, uRippleAdd_eq]

lemma uAdd_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc (encList encNat)) (fun p => uAdd p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  have hr0 : PolyTM eIn (encProd encUCirc encNat) (fun p => uConst p.1 false) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.const eIn encBool false) uConst_polyTM
  have hr1 := PolyTM.comp₂ (PolyTM.fst_of hr0)
    (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of hr0)))
    uRippleAdd_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.fst_of (PolyTM.snd_of hr1)))

lemma uAdd_enc_le (c : UCirc) (x y : List ℕ) :
    (uAdd c x y).1.1 = c.1 ∧ (uAdd c x y).1.2.1 = c.2.1 + 22 * x.length + 1 ∧
    (uAdd c x y).2.length = x.length ∧
    (∀ w ∈ (uAdd c x y).2, w < uNumWires c + 22 * x.length + 1) ∧
    (encUCirc (uAdd c x y).1).length ≤
      (encUCirc c).length + 12 + x.length * (88 * natBitLen (uNumWires c + 22 * x.length + 1) + 308) := by
  unfold uAdd; dsimp only
  obtain ⟨h0a, h0b, _, h0e⟩ := uConst_enc_le c false
  obtain ⟨h1a, h1b, h1l, h1m, _, h1e⟩ := uRippleAdd_enc_le (uConst c false).1 x y (uConst c false).2
  have hnw : uNumWires (uConst c false).1 = uNumWires c + 1 := by unfold uNumWires; omega
  rw [hnw] at h1m h1e
  have heq : uNumWires c + 1 + 22 * x.length = uNumWires c + 22 * x.length + 1 := by omega
  rw [heq] at h1m h1e
  exact ⟨by omega, by omega, h1l, h1m, by omega⟩

/-- Mirror of `cbNotVec`. -/
def uNotVec (c : UCirc) : List ℕ → UCirc × List ℕ
  | [] => (c, [])
  | a :: xs =>
    let r0 := uNot c a
    let r1 := uNotVec r0.1 xs
    (r1.1, r0.2 :: r1.2)

lemma uNotVec_eq (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) :
    uNotVec (uCircOfBoolCircuit C) (List.ofFn x) =
      (uCircOfBoolCircuit (cbNotVec C L x).1, List.ofFn (cbNotVec C L x).2) := by
  induction L generalizing C with
  | zero => simp [uNotVec, cbNotVec]
  | succ L ih =>
    simp only [List.ofFn_succ, uNotVec, cbNotVec, uNot_eq, ih, Fin.cons_zero, Fin.cons_succ]

lemma uNotVec_enc_le (c : UCirc) (xs : List ℕ) :
    (uNotVec c xs).1.1 = c.1 ∧ (uNotVec c xs).1.2.1 = c.2.1 + xs.length ∧
    (uNotVec c xs).2.length = xs.length ∧
    (∀ w ∈ (uNotVec c xs).2, w < uNumWires c + xs.length) ∧
    (encUCirc (uNotVec c xs).1).length ≤
      (encUCirc c).length + xs.length * (4 * natBitLen (uNumWires c + xs.length) + 14) := by
  induction xs generalizing c with
  | nil => simp [uNotVec]
  | cons a t ih =>
    unfold uNotVec; dsimp only
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uNot_enc_le c a
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := ih (uNot c a).1
    have hnw1 : uNumWires (uNot c a).1 = uNumWires c + 1 := by unfold uNumWires; omega
    have hbl1 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires (uNot c a).1 + t.length) ≤ natBitLen (uNumWires c + (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hmul : (t.length + 1) * (4 * natBitLen (uNumWires c + (t.length + 1)) + 14) =
        t.length * (4 * natBitLen (uNumWires c + (t.length + 1)) + 14) +
        (4 * natBitLen (uNumWires c + (t.length + 1)) + 14) := by ring
    have hmul2 := Nat.mul_le_mul_left t.length (show 4 * natBitLen (uNumWires (uNot c a).1 + t.length) + 14 ≤
      4 * natBitLen (uNumWires c + (t.length + 1)) + 14 by omega)
    refine ⟨by omega, by rw [List.length_cons]; omega, by rw [List.length_cons, h2l, List.length_cons], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · rw [List.length_cons]; unfold uNumWires; omega
      · have := h2m w ht; rw [List.length_cons]; omega
    · rw [List.length_cons]; omega

lemma uNotVec_polyTM :
    PolyTM (encProd encUCirc (encList encNat)) (encProd encUCirc (encList encNat))
      (fun p => uNotVec p.1 p.2) := by
  let S := UCirc × List ℕ
  let eS : S → List Bool := encProd encUCirc (encList encNat)
  let step : Unit × S × ℕ → S := fun t =>
    let r := uNot t.2.1.1 t.2.2
    (r.1, r.2 :: t.2.1.2)
  let eIn := encProd (fun _ : Unit => ([] : List Bool)) (encProd eS encNat)
  have hstep : PolyTM eIn eS step := by
    have hsnd : PolyTM eIn (encProd eS encNat) Prod.snd :=
      PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encProd eS encNat)
    have hr := PolyTM.comp₂ (PolyTM.fst_of (PolyTM.fst_of hsnd)) (PolyTM.snd_of hsnd) uNot_polyTM
    exact PolyTM.pair (PolyTM.fst_of hr)
      (PolyTM.comp₂ (PolyTM.snd_of hr) (PolyTM.snd_of (PolyTM.fst_of hsnd)) (PolyTM.listCons encNat))
  have hInv : ∀ (xs : List ℕ) (c : UCirc) (acc : List ℕ),
      let r := xs.foldl (fun s a => step ((), s, a)) (c, acc)
      r.1 = (uNotVec c xs).1 ∧ r.2.reverse = acc.reverse ++ (uNotVec c xs).2 := by
    intro xs; induction xs with
    | nil => intro c acc; simp [uNotVec]
    | cons a t ih =>
      intro c acc
      simp only [List.foldl_cons, step]
      have h1 := ih (uNot c a).1 ((uNot c a).2 :: acc)
      refine ⟨by rw [uNotVec]; exact h1.1, ?_⟩
      rw [uNotVec]; dsimp only; rw [h1.2, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hfold := PolyTM.listFoldl_on (eg := eS) splitEncNat
    (PolyTM.const eS (fun _ : Unit => ([] : List Bool)) ())
    (PolyTM.pair PolyTM.fst (PolyTM.listNil _ encNat)) PolyTM.snd hstep
    (Polynomial.C 40 * Polynomial.X * Polynomial.X + Polynomial.C 120 * Polynomial.X + Polynomial.C 40)
    (fun p k hk => by
      obtain ⟨h1, h2⟩ := hInv (p.2.take k) p.1 []
      obtain ⟨_, _, hlen, hmem, henc⟩ := uNotVec_enc_le p.1 (p.2.take k)
      dsimp only [eS]
      rw [encProd_length encUCirc, h1]
      have hrev_len : (encList encNat ((p.2.take k).foldl (fun s a => step ((), s, a)) (p.1, [])).2).length =
          (encList encNat (uNotVec p.1 (p.2.take k)).2).length := by
        have heq : ((p.2.take k).foldl (fun s a => step ((), s, a)) (p.1, [])).2 =
            (uNotVec p.1 (p.2.take k)).2.reverse := by
          have := congrArg List.reverse h2; simpa using this
        rw [heq]; exact encList_length_reverse encNat _
      rw [hrev_len]
      set N := (encProd encUCirc (encList encNat) p).length
      have hc_le : (encUCirc p.1).length ≤ N := left_le_encProd_length encUCirc (encList encNat) p
      have htk_le : (p.2.take k).length ≤ N := by
        have h1' : (p.2.take k).length ≤ p.2.length := by simp
        have h2' := encList_length_ge encNat p.2
        have h3' := right_le_encProd_length encUCirc (encList encNat) p
        omega
      have hbl_nw : ConnLean.natBitLen (uNumWires p.1 + (p.2.take k).length) ≤ 2 * N + 3 := by
        have := natBitLen_uNumWires_add_le p.1 (p.2.take k).length; omega
      have henc' : (encUCirc (uNotVec p.1 (p.2.take k)).1).length ≤ N + N * (4 * (2 * N + 3) + 14) := by
        have hmul := Nat.mul_le_mul htk_le (show 4 * ConnLean.natBitLen (uNumWires p.1 + (p.2.take k).length) + 14 ≤
          4 * (2 * N + 3) + 14 by omega)
        omega
      have hws_le : (encList encNat (uNotVec p.1 (p.2.take k)).2).length ≤ N * (2 * (2 * N + 3) + 2) + 1 := by
        have h := encList_length_le_of_forall encNat (uNotVec p.1 (p.2.take k)).2 (2 * (2 * N + 3) + 1)
          (fun w hw => by
            have hb1 := encNat_length_le w
            have hb2 := le_trans (natBitLen_mono' (le_of_lt (hmem w hw))) hbl_nw
            omega)
        rw [hlen] at h
        have hmul := Nat.mul_le_mul_right (2 * (2 * N + 3) + 1 + 1) htk_le
        have hmul' : N * (2 * (2 * N + 3) + 1 + 1) = N * (2 * (2 * N + 3) + 2) := by ring
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hres := PolyTM.pair (PolyTM.fst_of hfold)
    (PolyTM.comp (PolyTM.snd_of hfold) (PolyTM.listReverse splitEncNat))
  refine PolyTM.of_eq (fun p => ?_) hres
  obtain ⟨h1, h2⟩ := hInv p.2 p.1 []
  simp only [Function.comp_apply, List.reverse_nil, List.nil_append] at h2 ⊢
  exact Prod.ext h1 h2

/-- Mirror of `cbNeg`. -/
def uNeg (c : UCirc) (x : List ℕ) : UCirc × List ℕ :=
  let r1 := uNotVec c x
  let r2 := uConstNat r1.1 x.length 1
  uAdd r2.1 r1.2 r2.2

lemma uNeg_eq (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) :
    uNeg (uCircOfBoolCircuit C) (List.ofFn x) =
      (uCircOfBoolCircuit (cbNeg C L x).1, List.ofFn (cbNeg C L x).2) := by
  simp [uNeg, cbNeg, uNotVec_eq, uConstNat_eq, uAdd_eq, List.length_ofFn]

lemma uNeg_polyTM :
    PolyTM (encProd encUCirc (encList encNat)) (encProd encUCirc (encList encNat))
      (fun p => uNeg p.1 p.2) := by
  let eIn := encProd encUCirc (encList encNat)
  have hr1 : PolyTM eIn (encProd encUCirc (encList encNat)) (fun p => uNotVec p.1 p.2) := uNotVec_polyTM
  have hlen : PolyTM eIn encNat (fun p => p.2.length) :=
    PolyTM.comp PolyTM.snd (PolyTM.listLen splitEncNat)
  have hlenU : PolyTM eIn encUnary (fun p => p.2.length) :=
    PolyTM.natToUnary hlen Polynomial.X (fun p => by
      have h1 := encList_length_ge encNat p.2
      have h2 := right_le_encProd_length encUCirc (encList encNat) p
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
  have hr2 : PolyTM eIn (encProd encUCirc (encList encNat))
      (fun p => uConstNat (uNotVec p.1 p.2).1 p.2.length 1) :=
    PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair hlenU (PolyTM.const eIn encNat 1)) uConstNat_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) uAdd_polyTM)

lemma uNeg_enc_le (c : UCirc) (x : List ℕ) :
    (uNeg c x).1.1 = c.1 ∧ (uNeg c x).1.2.1 = c.2.1 + 24 * x.length + 1 ∧
    (uNeg c x).2.length = x.length ∧
    (∀ w ∈ (uNeg c x).2, w < uNumWires c + 24 * x.length + 1) ∧
    (encUCirc (uNeg c x).1).length ≤
      (encUCirc c).length + 12 + x.length * (92 * natBitLen (uNumWires c + 24 * x.length + 1) + 334) := by
  unfold uNeg; dsimp only
  obtain ⟨h1a, h1b, h1l, _, h1e⟩ := uNotVec_enc_le c x
  obtain ⟨h2a, h2b, _, _, h2e⟩ := uConstNat_enc_le (uNotVec c x).1 x.length 1
  obtain ⟨h3a, h3b, h3l, h3m, h3e⟩ := uAdd_enc_le (uConstNat (uNotVec c x).1 x.length 1).1 (uNotVec c x).2
    (uConstNat (uNotVec c x).1 x.length 1).2
  rw [h1l] at h3b h3l h3m h3e
  have hnw2 : uNumWires (uConstNat (uNotVec c x).1 x.length 1).1 = uNumWires c + 2 * x.length := by
    unfold uNumWires; omega
  rw [hnw2] at h3m h3e
  have hbl1 : natBitLen (uNumWires c + x.length) ≤ natBitLen (uNumWires c + 24 * x.length + 1) :=
    natBitLen_mono' (by omega)
  have hbl2 : natBitLen (uNumWires c + 2 * x.length + 22 * x.length + 1) ≤ natBitLen (uNumWires c + 24 * x.length + 1) :=
    natBitLen_mono' (by omega)
  have hm1 := Nat.mul_le_mul_left x.length (show 4 * natBitLen (uNumWires c + x.length) + 14 ≤
    4 * natBitLen (uNumWires c + 24 * x.length + 1) + 14 by omega)
  have hm2 := Nat.mul_le_mul_left x.length (show 88 * natBitLen (uNumWires c + 2 * x.length + 22 * x.length + 1) + 308 ≤
    88 * natBitLen (uNumWires c + 24 * x.length + 1) + 308 by omega)
  have hring : x.length * (4 * natBitLen (uNumWires c + 24 * x.length + 1) + 14) + 12 * x.length +
      x.length * (88 * natBitLen (uNumWires c + 24 * x.length + 1) + 308) =
      x.length * (92 * natBitLen (uNumWires c + 24 * x.length + 1) + 334) := by ring
  refine ⟨by omega, by omega, h3l, fun w hw => by have := h3m w hw; omega, by omega⟩

/-- Mirror of `cbSub`. -/
def uSub (c : UCirc) (x y : List ℕ) : UCirc × List ℕ :=
  let r1 := uNeg c y
  uAdd r1.1 x r1.2

lemma uSub_eq (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) :
    uSub (uCircOfBoolCircuit C) (List.ofFn x) (List.ofFn y) =
      (uCircOfBoolCircuit (cbSub C L x y).1, List.ofFn (cbSub C L x y).2) := by
  simp [uSub, cbSub, uNeg_eq, uAdd_eq]

lemma uSub_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc (encList encNat)) (fun p => uSub p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  have hr1 : PolyTM eIn (encProd encUCirc (encList encNat)) (fun p => uNeg p.1 p.2.2) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.snd_of PolyTM.snd) uNeg_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of hr1)) uAdd_polyTM)

/-- Mirror of `cbMuxVec`. -/
def uMuxVec (c : UCirc) (sel : ℕ) : List ℕ → List ℕ → UCirc × List ℕ
  | [], _ => (c, [])
  | a :: xs, ys =>
    let r0 := uMux c sel a (ys.headD 0)
    let r1 := uMuxVec r0.1 sel xs ys.tail
    (r1.1, r0.2 :: r1.2)

lemma uMuxVec_eq (C : BoolCircuit) (sel L : ℕ) (x y : Fin L → ℕ) :
    uMuxVec (uCircOfBoolCircuit C) sel (List.ofFn x) (List.ofFn y) =
      (uCircOfBoolCircuit (cbMuxVec C sel L x y).1, List.ofFn (cbMuxVec C sel L x y).2) := by
  induction L generalizing C with
  | zero => simp [uMuxVec, cbMuxVec]
  | succ L ih =>
    simp only [List.ofFn_succ, uMuxVec, cbMuxVec, List.headD_cons, List.tail_cons,
      uMux_eq, ih, Fin.cons_zero, Fin.cons_succ]

lemma uMuxVec_enc_le (c : UCirc) (sel : ℕ) (xs ys : List ℕ) :
    (uMuxVec c sel xs ys).1.1 = c.1 ∧ (uMuxVec c sel xs ys).1.2.1 = c.2.1 + 7 * xs.length ∧
    (uMuxVec c sel xs ys).2.length = xs.length ∧
    (∀ w ∈ (uMuxVec c sel xs ys).2, w < uNumWires c + 7 * xs.length) ∧
    (encUCirc (uMuxVec c sel xs ys).1).length ≤
      (encUCirc c).length + xs.length * (28 * natBitLen (uNumWires c + 7 * xs.length) + 98) := by
  induction xs generalizing c ys with
  | nil => simp [uMuxVec]
  | cons a t ih =>
    unfold uMuxVec; dsimp only
    obtain ⟨h1a, h1b, h1w, h1e⟩ := uMux_enc_le c sel a (ys.headD 0)
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := ih (uMux c sel a (ys.headD 0)).1 ys.tail
    have hnw1 : uNumWires (uMux c sel a (ys.headD 0)).1 = uNumWires c + 7 := by unfold uNumWires; omega
    have hbl1 : natBitLen (uNumWires c + 7) ≤ natBitLen (uNumWires c + 7 * (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires (uMux c sel a (ys.headD 0)).1 + 7 * t.length) ≤
        natBitLen (uNumWires c + 7 * (t.length + 1)) :=
      natBitLen_mono' (by omega)
    have hmul : (t.length + 1) * (28 * natBitLen (uNumWires c + 7 * (t.length + 1)) + 98) =
        t.length * (28 * natBitLen (uNumWires c + 7 * (t.length + 1)) + 98) +
        (28 * natBitLen (uNumWires c + 7 * (t.length + 1)) + 98) := by ring
    have hmul2 := Nat.mul_le_mul_left t.length (show 28 * natBitLen (uNumWires (uMux c sel a (ys.headD 0)).1 + 7 * t.length) + 98 ≤
      28 * natBitLen (uNumWires c + 7 * (t.length + 1)) + 98 by omega)
    refine ⟨by omega, by rw [List.length_cons]; omega, by rw [List.length_cons, h2l, List.length_cons], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · rw [List.length_cons]; unfold uNumWires; omega
      · have := h2m w ht; rw [List.length_cons]; omega
    · rw [List.length_cons]; omega

lemma uMuxVec_polyTM :
    PolyTM (encProd encUCirc (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encProd encUCirc (encList encNat))
      (fun p => uMuxVec p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let S := (UCirc × List ℕ) × List ℕ
  let eS : S → List Bool := encProd (encProd encUCirc (encList encNat)) (encList encNat)
  let step : ℕ × S × ℕ → S := fun t =>
    let r := uMux t.2.1.1.1 t.1 t.2.2 (t.2.1.2.headD 0)
    ((r.1, r.2 :: t.2.1.1.2), t.2.1.2.tail)
  let eIn := encProd encNat (encProd eS encNat)
  have hstep : PolyTM eIn eS step := by
    have hsel : PolyTM eIn encNat Prod.fst := PolyTM.fst
    have hsnd : PolyTM eIn (encProd eS encNat) Prod.snd := PolyTM.snd
    have hc : PolyTM eIn encUCirc (fun t => t.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hacc : PolyTM eIn (encList encNat) (fun t => t.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of hsnd))
    have hys : PolyTM eIn (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of hsnd)
    have ha : PolyTM eIn encNat (fun t => t.2.2) := PolyTM.snd_of hsnd
    have hr := PolyTM.comp₂ hc (PolyTM.pair hsel (PolyTM.pair ha (PolyTM.comp hys (PolyTM.listHeadD splitEncNat 0))))
      uMux_polyTM
    exact PolyTM.pair
      (PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hacc (PolyTM.listCons encNat)))
      (PolyTM.comp hys (PolyTM.listTail splitEncNat))
  have hInv : ∀ (xs : List ℕ) (c : UCirc) (sel : ℕ) (acc ys : List ℕ),
      let r := xs.foldl (fun s a => step (sel, s, a)) ((c, acc), ys)
      r.1.1 = (uMuxVec c sel xs ys).1 ∧
      r.1.2.reverse = acc.reverse ++ (uMuxVec c sel xs ys).2 ∧
      r.2 = ys.drop xs.length := by
    intro xs; induction xs with
    | nil => intro c sel acc ys; simp [uMuxVec]
    | cons a t ih =>
      intro c sel acc ys
      simp only [List.foldl_cons, step]
      have h1 := ih (uMux c sel a (ys.headD 0)).1 sel ((uMux c sel a (ys.headD 0)).2 :: acc) ys.tail
      refine ⟨by rw [uMuxVec]; exact h1.1, ?_, ?_⟩
      · rw [uMuxVec]; dsimp only; rw [h1.2.1, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [h1.2.2]; cases ys <;> simp
  let eArg := encProd encUCirc (encProd encNat (encProd (encList encNat) (encList encNat)))
  have hfold := PolyTM.listFoldl_on (eg := eArg) splitEncNat
    (PolyTM.fst_of PolyTM.snd)
    (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.listNil _ encNat)) (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
    (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) hstep
    (Polynomial.C 4000 * Polynomial.X * Polynomial.X + Polynomial.C 4000 * Polynomial.X + Polynomial.C 4000)
    (fun p k hk => by
      obtain ⟨h1, h2, h3⟩ := hInv (p.2.2.1.take k) p.1 p.2.1 [] p.2.2.2
      obtain ⟨_, _, hlen, hmem, henc⟩ := uMuxVec_enc_le p.1 p.2.1 (p.2.2.1.take k) p.2.2.2
      rw [encProd_length (encProd encUCirc (encList encNat)), encProd_length encUCirc, h1, h3]
      have hrev_len : (encList encNat ((p.2.2.1.take k).foldl (fun s a => step (p.2.1, s, a)) ((p.1, []), p.2.2.2)).1.2).length =
          (encList encNat (uMuxVec p.1 p.2.1 (p.2.2.1.take k) p.2.2.2).2).length := by
        have heq : ((p.2.2.1.take k).foldl (fun s a => step (p.2.1, s, a)) ((p.1, []), p.2.2.2)).1.2 =
            (uMuxVec p.1 p.2.1 (p.2.2.1.take k) p.2.2.2).2.reverse := by
          have := congrArg List.reverse h2; simpa using this
        rw [heq]; exact encList_length_reverse encNat _
      rw [hrev_len]
      set N := (encProd encUCirc (encProd encNat (encProd (encList encNat) (encList encNat))) p).length
      have hc_le : (encUCirc p.1).length ≤ N := left_le_encProd_length encUCirc _ p
      have htk_le : (p.2.2.1.take k).length ≤ N := by
        have h1' : (p.2.2.1.take k).length ≤ p.2.2.1.length := by simp
        have h2' := encList_length_ge encNat p.2.2.1
        have h3' := le_trans (left_le_encProd_length (encList encNat) (encList encNat) p.2.2)
          (le_trans (right_le_encProd_length encNat (encProd (encList encNat) (encList encNat)) p.2)
            (right_le_encProd_length encUCirc (encProd encNat (encProd (encList encNat) (encList encNat))) p))
        omega
      have hys_le : (encList encNat (p.2.2.2.drop (p.2.2.1.take k).length)).length ≤ N :=
        le_trans (encList_length_drop_le' encNat p.2.2.2 _)
          (le_trans (right_le_encProd_length (encList encNat) (encList encNat) p.2.2)
            (le_trans (right_le_encProd_length encNat (encProd (encList encNat) (encList encNat)) p.2)
              (right_le_encProd_length encUCirc (encProd encNat (encProd (encList encNat) (encList encNat))) p)))
      have hbl_nw : ConnLean.natBitLen (uNumWires p.1 + 7 * (p.2.2.1.take k).length) ≤ 8 * N + 3 := by
        have := natBitLen_uNumWires_add_le p.1 (7 * (p.2.2.1.take k).length); omega
      have henc' : (encUCirc (uMuxVec p.1 p.2.1 (p.2.2.1.take k) p.2.2.2).1).length ≤
          N + N * (28 * (8 * N + 3) + 98) := by
        have hmul := Nat.mul_le_mul htk_le (show 28 * ConnLean.natBitLen (uNumWires p.1 + 7 * (p.2.2.1.take k).length) + 98 ≤
          28 * (8 * N + 3) + 98 by omega)
        omega
      have hws_le : (encList encNat (uMuxVec p.1 p.2.1 (p.2.2.1.take k) p.2.2.2).2).length ≤
          N * (2 * (8 * N + 3) + 2) + 1 := by
        have h := encList_length_le_of_forall encNat (uMuxVec p.1 p.2.1 (p.2.2.1.take k) p.2.2.2).2
          (2 * (8 * N + 3) + 1) (fun w hw => by
            have hb1 := encNat_length_le w
            have hb2 := le_trans (natBitLen_mono' (le_of_lt (hmem w hw))) hbl_nw
            omega)
        rw [hlen] at h
        have hmul := Nat.mul_le_mul_right (2 * (8 * N + 3) + 1 + 1) htk_le
        have hmul' : N * (2 * (8 * N + 3) + 1 + 1) = N * (2 * (8 * N + 3) + 2) := by ring
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hres := PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of hfold))
    (PolyTM.comp (PolyTM.snd_of (PolyTM.fst_of hfold)) (PolyTM.listReverse splitEncNat))
  refine PolyTM.of_eq (fun p => ?_) hres
  obtain ⟨h1, h2, _⟩ := hInv p.2.2.1 p.1 p.2.1 [] p.2.2.2
  simp only [Function.comp_apply, List.reverse_nil, List.nil_append] at h2 ⊢
  exact Prod.ext h1 h2

/-- Mirror of `cbSignExtend` (when `W = x.length ≤ L`). -/
def uSignExtend (c : UCirc) (L : ℕ) (x : List ℕ) : UCirc × List ℕ :=
  if x.isEmpty then uConstNat c L 0
  else (c, x ++ List.replicate (L - x.length) (x.getD (x.length - 1) 0))

lemma uSignExtend_eq (C : BoolCircuit) {W L : ℕ} (hWL : W ≤ L) (x : Fin W → ℕ) :
    uSignExtend (uCircOfBoolCircuit C) L (List.ofFn x) =
      (uCircOfBoolCircuit (cbSignExtend C W L x).1, List.ofFn (cbSignExtend C W L x).2) := by
  unfold uSignExtend cbSignExtend
  by_cases hW : W = 0
  · subst hW; simp [uConstNat_eq]
  · have hne : (List.ofFn x).isEmpty = false := by
      cases h : List.ofFn x with
      | nil => have := congrArg List.length h; simp [List.length_ofFn] at this; omega
      | cons _ _ => rfl
    rw [if_neg (by simp [hne]), dif_neg hW]
    congr 1
    apply List.ext_getElem
    · simp [List.length_ofFn]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simp only [List.getElem_ofFn, List.length_ofFn]
      by_cases hiW : i < W
      · rw [List.getElem_append_left (by simp [List.length_ofFn]; exact hiW), dif_pos hiW]
        simp [List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp [List.length_ofFn]; omega), dif_neg hiW]
        simp only [List.length_ofFn, List.getElem_replicate]
        have hlt : W - 1 < (List.ofFn x).length := by simp [List.length_ofFn]; omega
        rw [List.getD_eq_getElem _ _ hlt]
        simp [List.getElem_ofFn]

lemma uSignExtend_polyTM :
    PolyTM (encProd encUCirc (encProd encUnary (encList encNat)))
      (encProd encUCirc (encList encNat)) (fun p => uSignExtend p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd encUnary (encList encNat))
  have hc : PolyTM eIn encBool (fun p => p.2.2.isEmpty) :=
    PolyTM.comp (PolyTM.snd_of PolyTM.snd) (PolyTM.listIsEmpty encNat)
  have hT : PolyTM eIn (encProd encUCirc (encList encNat)) (fun p => uConstNat p.1 p.2.1 0) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.const eIn encNat 0))
      uConstNat_polyTM
  have hL : PolyTM eIn encNat (fun p => p.2.1) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := _root_.id)
        (PolyTM.fst_of (PolyTM.snd (eb := encUCirc) (ec := encProd encUnary (encList encNat))))
        PolyTM.unaryToNat)
  have hlenX : PolyTM eIn encNat (fun p => p.2.2.length) :=
    PolyTM.comp (PolyTM.snd_of PolyTM.snd) (PolyTM.listLen splitEncNat)
  have hdiff : PolyTM eIn encNat (fun p => p.2.1 - p.2.2.length) :=
    PolyTM.comp₂ hL hlenX PolyTM.natSub
  have hlast : PolyTM eIn encNat (fun p => p.2.2.getD (p.2.2.length - 1) 0) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) (PolyTM.comp hlenX PolyTM.natPred) (PolyTM.listGetD splitEncNat 0)
  have hrep : PolyTM eIn (encList encNat) (fun p => List.replicate (p.2.1 - p.2.2.length) (p.2.2.getD (p.2.2.length - 1) 0)) :=
    PolyTM.listReplicate_on hdiff hlast Polynomial.X (fun p => by
      have h1 : p.2.1 ≤ (encUnary p.2.1).length := by simp [encUnary]
      have h2 := le_trans (left_le_encProd_length encUnary (encList encNat) p.2)
        (right_le_encProd_length encUCirc (encProd encUnary (encList encNat)) p)
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
  have hF : PolyTM eIn (encProd encUCirc (encList encNat))
      (fun p => (p.1, p.2.2 ++ List.replicate (p.2.1 - p.2.2.length) (p.2.2.getD (p.2.2.length - 1) 0))) :=
    PolyTM.pair PolyTM.fst (PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) hrep (PolyTM.listAppend encNat))
  exact PolyTM.of_eq (fun p => by unfold uSignExtend; cases p.2.2.isEmpty <;> rfl) (PolyTM.ite hc hT hF)

/-- One double-and-optionally-add step of `uMulConstNat`. -/
def uMulConstNatStep (x : List ℕ) (s : UCirc × List ℕ) (b : Bool) : UCirc × List ℕ :=
  let dbl := uAdd s.1 s.2 s.2
  if b then uAdd dbl.1 dbl.2 x else dbl

/-- Mirror of `cbMulConstNat`: MSB-first double-and-add over `(natBitsLSB n).reverse.tail`. -/
def uMulConstNat (c : UCirc) (x : List ℕ) (n : ℕ) : UCirc × List ℕ :=
  if n == 0 then uConstNat c x.length 0
  else ((natBitsLSB n).reverse.tail).foldl (uMulConstNatStep x) (c, x)

lemma uMulConstNat_eq (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) (n : ℕ) :
    uMulConstNat (uCircOfBoolCircuit C) (List.ofFn x) n =
      (uCircOfBoolCircuit (cbMulConstNat C L x n).1, List.ofFn (cbMulConstNat C L x n).2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [uMulConstNat, cbMulConstNat, uConstNat_eq, List.length_ofFn]
    | 1 =>
      simp [uMulConstNat, cbMulConstNat, natBitsLSB]
    | m + 2 =>
      unfold uMulConstNat cbMulConstNat
      have hne : (m + 2 == 0) = false := rfl
      rw [if_neg (by simp [hne])]
      have hdiv_pos : 0 < (m + 2) / 2 := by omega
      have hdiv_lt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by norm_num)
      have hdiv_ne : ((m + 2) / 2 == 0) = false := beq_false_of_ne (by omega)
      have hbits : natBitsLSB (m + 2) = ((m + 2) % 2 == 1) :: natBitsLSB ((m + 2) / 2) := by
        rw [natBitsLSB]
      have hrev_ne : (natBitsLSB ((m + 2) / 2)).reverse ≠ [] := by
        intro h
        have hnil : natBitsLSB ((m + 2) / 2) = [] := by
          have := congrArg List.reverse h; simpa using this
        cases hq : (m + 2) / 2 with
        | zero => omega
        | succ k => rw [hq, natBitsLSB] at hnil; cases hnil
      have htail : (natBitsLSB (m + 2)).reverse.tail =
          (natBitsLSB ((m + 2) / 2)).reverse.tail ++ [(m + 2) % 2 == 1] := by
        rw [hbits, List.reverse_cons]
        cases h : (natBitsLSB ((m + 2) / 2)).reverse with
        | nil => exact absurd h hrev_ne
        | cons _ _ => rfl
      rw [htail, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih ((m + 2) / 2) hdiv_lt
      unfold uMulConstNat at hih
      rw [if_neg (by rw [hdiv_ne]; decide)] at hih
      rw [hih]
      unfold uMulConstNatStep
      dsimp only
      rw [uAdd_eq]
      by_cases hodd : (m + 2) % 2 = 1
      · have hm : m % 2 = 1 := by omega
        simp [hm, uAdd_eq]
      · have hm : ¬ (m % 2 = 1) := by omega
        simp [hm]

lemma uMulConstNatStep_enc_le (x : List ℕ) (s : UCirc × List ℕ) (b : Bool) (hs : s.2.length = x.length) :
    (uMulConstNatStep x s b).1.1 = s.1.1 ∧
    (uMulConstNatStep x s b).1.2.1 ≤ s.1.2.1 + 44 * x.length + 2 ∧
    (uMulConstNatStep x s b).2.length = x.length ∧
    (∀ w ∈ (uMulConstNatStep x s b).2, w < uNumWires s.1 + 44 * x.length + 2) ∧
    (encUCirc (uMulConstNatStep x s b).1).length ≤
      (encUCirc s.1).length + 24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) := by
  unfold uMulConstNatStep; dsimp only
  obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uAdd_enc_le s.1 s.2 s.2
  rw [hs] at h1b h1l h1m h1e
  have hbl1 : natBitLen (uNumWires s.1 + 22 * x.length + 1) ≤ natBitLen (uNumWires s.1 + 44 * x.length + 2) :=
    natBitLen_mono' (by omega)
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm1 := Nat.mul_le_mul_left x.length (show 88 * natBitLen (uNumWires s.1 + 22 * x.length + 1) + 308 ≤
      88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308 by omega)
    have h2x : x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) ≤
        2 * x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) := by nlinarith
    exact ⟨h1a, by omega, h1l, fun w hw => by have := h1m w hw; omega, by omega⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := uAdd_enc_le (uAdd s.1 s.2 s.2).1 (uAdd s.1 s.2 s.2).2 x
    rw [h1l] at h2b h2l h2m h2e
    have hnw1 : uNumWires (uAdd s.1 s.2 s.2).1 = uNumWires s.1 + 22 * x.length + 1 := by unfold uNumWires; omega
    rw [hnw1] at h2m h2e
    have heq : uNumWires s.1 + 22 * x.length + 1 + 22 * x.length + 1 = uNumWires s.1 + 44 * x.length + 2 := by omega
    rw [heq] at h2m h2e
    have hm1 := Nat.mul_le_mul_left x.length (show 88 * natBitLen (uNumWires s.1 + 22 * x.length + 1) + 308 ≤
      88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308 by omega)
    have hring : x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) +
        x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) =
        2 * x.length * (88 * natBitLen (uNumWires s.1 + 44 * x.length + 2) + 308) := by ring
    exact ⟨by omega, by omega, h2l, h2m, by omega⟩

lemma uMulConstNatFold_enc_le (x : List ℕ) (bs : List Bool) (s : UCirc × List ℕ) (hs : s.2.length = x.length) :
    let r := bs.foldl (uMulConstNatStep x) s
    r.1.1 = s.1.1 ∧
    r.1.2.1 ≤ s.1.2.1 + bs.length * (44 * x.length + 2) ∧
    r.2.length = x.length ∧
    (∀ w ∈ r.2, w ∈ s.2 ∨ w < uNumWires s.1 + bs.length * (44 * x.length + 2)) ∧
    (encUCirc r.1).length ≤
      (encUCirc s.1).length + bs.length * (24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + bs.length * (44 * x.length + 2)) + 308)) := by
  induction bs generalizing s with
  | nil =>
    exact ⟨rfl, by simp, hs, fun w hw => Or.inl hw, by simp⟩
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uMulConstNatStep_enc_le x s b hs
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := ih (uMulConstNatStep x s b) h1l
    set M := 44 * x.length + 2
    have hM_eq : uNumWires s.1 + 44 * x.length + 2 = uNumWires s.1 + M := by omega
    rw [hM_eq] at h1e
    have hnw1 : uNumWires (uMulConstNatStep x s b).1 ≤ uNumWires s.1 + M := by unfold uNumWires; omega
    have hringM : (t.length + 1) * M = M + t.length * M := by ring
    have hbl1 : natBitLen (uNumWires s.1 + M) ≤ natBitLen (uNumWires s.1 + (t.length + 1) * M) :=
      natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires (uMulConstNatStep x s b).1 + t.length * M) ≤
        natBitLen (uNumWires s.1 + (t.length + 1) * M) :=
      natBitLen_mono' (by omega)
    have hm1 := Nat.mul_le_mul_left (2 * x.length) (show 88 * natBitLen (uNumWires s.1 + M) + 308 ≤
      88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308 by omega)
    have hm2 := Nat.mul_le_mul_left t.length
      (show 24 + 2 * x.length * (88 * natBitLen (uNumWires (uMulConstNatStep x s b).1 + t.length * M) + 308) ≤
        24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308) by
          have := Nat.mul_le_mul_left (2 * x.length) (show 88 * natBitLen (uNumWires (uMulConstNatStep x s b).1 + t.length * M) + 308 ≤
            88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308 by omega); omega)
    have hringE : (t.length + 1) * (24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308)) =
        t.length * (24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308)) +
        (24 + 2 * x.length * (88 * natBitLen (uNumWires s.1 + (t.length + 1) * M) + 308)) := by ring
    refine ⟨by omega, by omega, h2l, ?_, by omega⟩
    intro w hw
    rcases h2m w hw with h1 | h2
    · exact Or.inr (lt_of_lt_of_le (h1m w h1) (by omega))
    · exact Or.inr (lt_of_lt_of_le h2 (by omega))

lemma uMulConstNat_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) encNat))
      (encProd encUCirc (encList encNat)) (fun p => uMulConstNat p.1 p.2.1 p.2.2) := by
  let eArg := encProd encUCirc (encProd (encList encNat) encNat)
  have hc0 : PolyTM eArg encBool (fun p => p.2.2 == 0) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) (PolyTM.const eArg encNat 0) PolyTM.natBeq
  have hlenU : PolyTM eArg encUnary (fun p => p.2.1.length) :=
    PolyTM.natToUnary (PolyTM.comp (PolyTM.fst_of PolyTM.snd) (PolyTM.listLen splitEncNat))
      Polynomial.X (fun p => by
        have h1 := encList_length_ge encNat p.2.1
        have h2 := le_trans (left_le_encProd_length (encList encNat) encNat p.2)
          (right_le_encProd_length encUCirc (encProd (encList encNat) encNat) p)
        dsimp only [eArg]; simp only [Polynomial.eval_X]; omega)
  have hZero : PolyTM eArg (encProd encUCirc (encList encNat)) (fun p => uConstNat p.1 p.2.1.length 0) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.pair hlenU (PolyTM.const eArg encNat 0)) uConstNat_polyTM
  -- Nonzero branch: fold over `(natBitsLSB p.2.2).reverse.tail` encoded as `encList encBool`
  have hBits : PolyTM eArg (encList encBool) (fun p => (natBitsLSB p.2.2).reverse.tail) := by
    -- Convert `List Bool` (encoded via `_root_.id`) to `encList encBool` via `PolyTM.iter` or `listFoldl`?
    -- Actually `encList encBool bs` is simply `bs.flatMap (fun b => [true, b]) ++ [false]`,
    -- which is `encPair bs []`!!
    have hraw : PolyTM eArg _root_.id (fun p => (natBitsLSB p.2.2).reverse.tail) :=
      PolyTM.tail_bits (PolyTM.reverse_bits (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.natToBits))
    have hpair := PolyTM.pair hraw (PolyTM.const eArg (fun _ : Unit => ([] : List Bool)) ())
    obtain ⟨m⟩ := hpair
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
    have henc : ∀ bs : List Bool, encPair bs [] = encList encBool bs := by
      intro bs; induction bs with
      | nil => rfl
      | cons b t ih => simp only [encPair, encList, encBool, List.flatMap_cons, List.cons_append,
          List.nil_append, List.append_nil] at ih ⊢; rw [ih]
    simpa [henc] using m.outputsFun p
  let S := UCirc × List ℕ
  let eS : S → List Bool := encProd encUCirc (encList encNat)
  let eStep := encProd (encList encNat) (encProd eS encBool)
  have hstep : PolyTM eStep eS (fun t => uMulConstNatStep t.1 t.2.1 t.2.2) := by
    have hx : PolyTM eStep (encList encNat) Prod.fst := PolyTM.fst
    have hc : PolyTM eStep encUCirc (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM eStep (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hb : PolyTM eStep encBool (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hdbl : PolyTM eStep eS (fun t => uAdd t.2.1.1 t.2.1.2 t.2.1.2) :=
      PolyTM.comp₂ hc (PolyTM.pair hacc hacc) uAdd_polyTM
    have hadd : PolyTM eStep eS (fun t => uAdd (uAdd t.2.1.1 t.2.1.2 t.2.1.2).1 (uAdd t.2.1.1 t.2.1.2 t.2.1.2).2 t.1) :=
      PolyTM.comp₂ (PolyTM.fst_of hdbl) (PolyTM.pair (PolyTM.snd_of hdbl) hx) uAdd_polyTM
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.ite hb hadd hdbl)
  have hFold := PolyTM.listFoldl_on (eg := eArg) splitEncBool
    (PolyTM.fst_of PolyTM.snd) (PolyTM.pair PolyTM.fst (PolyTM.fst_of PolyTM.snd)) hBits hstep
    (Polynomial.C 40000 * Polynomial.X ^ 4 + Polynomial.C 40000 * Polynomial.X ^ 3 +
     Polynomial.C 40000 * Polynomial.X ^ 2 + Polynomial.C 40000 * Polynomial.X + Polynomial.C 40000)
    (fun p k hk => by
      set bs := ((natBitsLSB p.2.2).reverse.tail).take k
      obtain ⟨_, _, hlen, hmem, henc⟩ := uMulConstNatFold_enc_le p.2.1 bs (p.1, p.2.1) rfl
      dsimp only at hlen hmem henc
      dsimp only [eS, eArg]
      rw [encProd_length encUCirc]
      set N := (encProd encUCirc (encProd (encList encNat) encNat) p).length
      have hc_le : (encUCirc p.1).length ≤ N := left_le_encProd_length encUCirc _ p
      have hx_enc : (encList encNat p.2.1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) encNat p.2)
          (right_le_encProd_length encUCirc (encProd (encList encNat) encNat) p)
      have hx_len : p.2.1.length ≤ N := by have := encList_length_ge encNat p.2.1; omega
      have hbs_len : bs.length ≤ N := by
        have h1 : bs.length ≤ (natBitsLSB p.2.2).reverse.tail.length := by simp [bs]
        have h2 : (natBitsLSB p.2.2).reverse.tail.length ≤ (natBitsLSB p.2.2).length := by simp
        have h3 := le_trans (natBitsLSB_length_le_encNat p.2.2)
          (le_trans (right_le_encProd_length (encList encNat) encNat p.2)
            (right_le_encProd_length encUCirc (encProd (encList encNat) encNat) p))
        omega
      have hM_le : bs.length * (44 * p.2.1.length + 2) ≤ N * (44 * N + 2) :=
        Nat.mul_le_mul hbs_len (by omega)
      have hbl_nw : ConnLean.natBitLen (uNumWires p.1 + bs.length * (44 * p.2.1.length + 2)) ≤ 44 * N ^ 2 + 3 * N + 3 := by
        have := natBitLen_uNumWires_add_le p.1 (bs.length * (44 * p.2.1.length + 2))
        nlinarith
      have hstep_le : 24 + 2 * p.2.1.length * (88 * ConnLean.natBitLen (uNumWires p.1 + bs.length * (44 * p.2.1.length + 2)) + 308) ≤
          24 + 2 * N * (88 * (44 * N ^ 2 + 3 * N + 3) + 308) := by
        have := Nat.mul_le_mul hx_len (show 88 * ConnLean.natBitLen (uNumWires p.1 + bs.length * (44 * p.2.1.length + 2)) + 308 ≤
          88 * (44 * N ^ 2 + 3 * N + 3) + 308 by omega)
        nlinarith
      have henc' : (encUCirc (bs.foldl (uMulConstNatStep p.2.1) (p.1, p.2.1)).1).length ≤
          N + N * (24 + 2 * N * (88 * (44 * N ^ 2 + 3 * N + 3) + 308)) := by
        have := Nat.mul_le_mul hbs_len hstep_le
        omega
      have hws_le : (encList encNat (bs.foldl (uMulConstNatStep p.2.1) (p.1, p.2.1)).2).length ≤
          N * (2 * (44 * N ^ 2 + 3 * N + 3) + 2) + 1 := by
        have h := encList_length_le_of_forall encNat (bs.foldl (uMulConstNatStep p.2.1) (p.1, p.2.1)).2
          (2 * (44 * N ^ 2 + 3 * N + 3) + 1) (fun w hw => by
            rcases hmem w hw with hinx | hlt
            · have hmem_le : ∀ (xs : List ℕ), w ∈ xs → (encNat w).length ≤ (encList encNat xs).length := by
                intro xs; induction xs with
                | nil => intro h; cases h
                | cons a t iht =>
                  intro h; simp only [encList, List.length_cons, List.length_append]
                  rcases List.mem_cons.mp h with rfl | ht
                  · omega
                  · have := iht ht; omega
              have := hmem_le p.2.1 hinx; omega
            · have hb1 := encNat_length_le w
              have hb2 := le_trans (natBitLen_mono' (le_of_lt hlt)) hbl_nw
              omega)
        rw [hlen] at h
        have hmul := Nat.mul_le_mul_right (2 * (44 * N ^ 2 + 3 * N + 3) + 1 + 1) hx_len
        have hmul' : N * (2 * (44 * N ^ 2 + 3 * N + 3) + 1 + 1) = N * (2 * (44 * N ^ 2 + 3 * N + 3) + 2) := by ring
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith [sq_nonneg N])
  exact PolyTM.of_eq (fun p => by unfold uMulConstNat; cases (p.2.2 == 0) <;> rfl) (PolyTM.ite hc0 hZero hFold)

/-- Mirror of `cbMulConstInt`. -/
def uMulConstInt (c : UCirc) (x : List ℕ) (z : ℤ) : UCirc × List ℕ :=
  let r1 := uMulConstNat c x z.natAbs
  if z < 0 then uNeg r1.1 r1.2 else r1

lemma uMulConstInt_eq (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) (z : ℤ) :
    uMulConstInt (uCircOfBoolCircuit C) (List.ofFn x) z =
      (uCircOfBoolCircuit (cbMulConstInt C L x z).1, List.ofFn (cbMulConstInt C L x z).2) := by
  unfold uMulConstInt cbMulConstInt
  rw [uMulConstNat_eq]
  split_ifs <;> simp [uNeg_eq]

lemma uMulConstInt_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) encInt))
      (encProd encUCirc (encList encNat)) (fun p => uMulConstInt p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) encInt)
  have hr1 : PolyTM eIn (encProd encUCirc (encList encNat)) (fun p => uMulConstNat p.1 p.2.1 p.2.2.natAbs) :=
    PolyTM.comp₂ PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.intNatAbs)) uMulConstNat_polyTM
  have hneg : PolyTM eIn encBool (fun p => decide (p.2.2 < 0)) :=
    PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) (PolyTM.const eIn encInt 0) PolyTM.intBlt
  exact PolyTM.of_eq (fun p => by unfold uMulConstInt; by_cases h : p.2.2 < 0 <;> simp [h])
    (PolyTM.ite hneg (PolyTM.comp hr1 uNeg_polyTM) hr1)

/-- Mirror of `cbMulGaussConst`. -/
def uMulGaussConst (c : UCirc) (xr xi : List ℕ) (a b : ℤ) : UCirc × List ℕ × List ℕ :=
  let r1 := uMulConstInt c xr a
  let r2 := uMulConstInt r1.1 xi b
  let r3 := uSub r2.1 r1.2 r2.2
  let r4 := uMulConstInt r3.1 xr b
  let r5 := uMulConstInt r4.1 xi a
  let r6 := uAdd r5.1 r4.2 r5.2
  (r6.1, r3.2, r6.2)

lemma uMulGaussConst_eq (C : BoolCircuit) (L : ℕ) (xr xi : Fin L → ℕ) (a b : ℤ) :
    uMulGaussConst (uCircOfBoolCircuit C) (List.ofFn xr) (List.ofFn xi) a b =
      (uCircOfBoolCircuit (cbMulGaussConst C L xr xi a b).1,
       List.ofFn (cbMulGaussConst C L xr xi a b).2.1,
       List.ofFn (cbMulGaussConst C L xr xi a b).2.2) := by
  simp [uMulGaussConst, cbMulGaussConst, uMulConstInt_eq, uSub_eq, uAdd_eq]

lemma uMulGaussConst_polyTM :
    PolyTM (encProd encUCirc (encProd (encProd (encList encNat) (encList encNat)) (encProd encInt encInt)))
      (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (fun p => uMulGaussConst p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUCirc (encProd (encProd (encList encNat) (encList encNat)) (encProd encInt encInt))
  have hxr : PolyTM eIn (encList encNat) (fun p => p.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have hxi : PolyTM eIn (encList encNat) (fun p => p.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have ha : PolyTM eIn encInt (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hb : PolyTM eIn encInt (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hr1 := PolyTM.comp₂ PolyTM.fst (PolyTM.pair hxr ha) uMulConstInt_polyTM
  have hr2 := PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair hxi hb) uMulConstInt_polyTM
  have hr3 := PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair (PolyTM.snd_of hr1) (PolyTM.snd_of hr2)) uSub_polyTM
  have hr4 := PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair hxr hb) uMulConstInt_polyTM
  have hr5 := PolyTM.comp₂ (PolyTM.fst_of hr4) (PolyTM.pair hxi ha) uMulConstInt_polyTM
  have hr6 := PolyTM.comp₂ (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr4) (PolyTM.snd_of hr5)) uAdd_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hr6) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr6)))

/-- Well-formedness of a `UCirc`: `gatesRev.length = numGates` and every wire ref `< uNumWires c`. -/
def uCircWF (c : UCirc) : Prop :=
  c.2.2.length = c.2.1 ∧
  ∀ g ∈ c.2.2, match g with
    | .const _ => True
    | .not s => s < uNumWires c
    | .and s₁ s₂ => s₁ < uNumWires c ∧ s₂ < uNumWires c

lemma uCircWF_ofBoolCircuit (C : BoolCircuit) : uCircWF (uCircOfBoolCircuit C) := by
  unfold uCircWF uCircOfBoolCircuit uNumWires
  refine ⟨by simp [List.length_finRange], ?_⟩
  intro g hg
  rw [List.mem_reverse, List.mem_map] at hg
  rcases hg with ⟨k, _, rfl⟩
  cases h : C.gates k with
  | const b => trivial
  | not s => dsimp [gateToRaw]; have := s.2; have := k.2; omega
  | and s₁ s₂ => dsimp [gateToRaw]; have := s₁.2; have := s₂.2; have := k.2; omega

lemma encUCirc_of_uCircWF (c : UCirc) (hwf : uCircWF c) :
    (encUCirc c).length ≤
      4 * natBitLen c.1 + 4 * natBitLen c.2.1 + c.2.1 * (4 * natBitLen (uNumWires c) + 5) + 10 := by
  unfold encUCirc
  rw [encProd_length, encProd_length]
  have h1 := encNat_length_le c.1
  have h2 := encNat_length_le c.2.1
  have h3 := encList_length_le_of_forall encRawGate c.2.2 (4 * natBitLen (uNumWires c) + 4) (fun g hg => by
    have hgw := hwf.2 g hg
    apply encRawGate_length_le g (uNumWires c)
    cases g with
    | const _ => trivial
    | not s => exact le_of_lt hgw
    | and s₁ s₂ => exact ⟨le_of_lt hgw.1, le_of_lt hgw.2⟩)
  rw [hwf.1] at h3
  have h5 : 4 * natBitLen (uNumWires c) + 4 + 1 = 4 * natBitLen (uNumWires c) + 5 := by omega
  rw [h5] at h3
  omega

lemma uCircWF_uPushGate (c : UCirc) (g : RawGate) (hwf : uCircWF c)
    (hg : match g with
      | .const _ => True
      | .not s => s < uNumWires c
      | .and s₁ s₂ => s₁ < uNumWires c ∧ s₂ < uNumWires c) :
    uCircWF (uPushGate c g).1 := by
  unfold uCircWF uNumWires at hwf ⊢
  unfold uPushGate; dsimp only
  simp only [uNumWires] at hg
  refine ⟨by simp [hwf.1], ?_⟩
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | ht
  · cases g' with
    | const _ => trivial
    | not s => omega
    | and s₁ s₂ => omega
  · have h := hwf.2 g' ht
    cases g' with
    | const _ => trivial
    | not s => omega
    | and s₁ s₂ => omega

lemma uCircWF_uConst (c : UCirc) (b : Bool) (h : uCircWF c) : uCircWF (uConst c b).1 :=
  uCircWF_uPushGate c (.const b) h trivial

lemma uCircWF_uNot (c : UCirc) (a : ℕ) (h : uCircWF c) : uCircWF (uNot c a).1 :=
  uCircWF_uPushGate c _ h (by split_ifs with ha <;> [exact ha; trivial])

lemma uCircWF_uAnd (c : UCirc) (a b : ℕ) (h : uCircWF c) : uCircWF (uAnd c a b).1 :=
  uCircWF_uPushGate c _ h (by split_ifs with hab <;> [exact hab; trivial])

lemma uCircWF_uOr (c : UCirc) (a b : ℕ) (h : uCircWF c) : uCircWF (uOr c a b).1 :=
  uCircWF_uNot _ _ (uCircWF_uAnd _ _ _ (uCircWF_uNot _ _ (uCircWF_uNot _ _ h)))

lemma uCircWF_uXor (c : UCirc) (a b : ℕ) (h : uCircWF c) : uCircWF (uXor c a b).1 :=
  uCircWF_uOr _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uNot _ _ (uCircWF_uNot _ _ h))))

lemma uCircWF_uMux (c : UCirc) (sel a b : ℕ) (h : uCircWF c) : uCircWF (uMux c sel a b).1 :=
  uCircWF_uOr _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uNot _ _ h)))

lemma uCircWF_uConstNat (c : UCirc) (L n : ℕ) (h : uCircWF c) : uCircWF (uConstNat c L n).1 := by
  induction L generalizing c n with
  | zero => exact h
  | succ L ih => exact ih _ _ (uCircWF_uConst c _ h)

lemma uCircWF_uFullAdder (c : UCirc) (a b cin : ℕ) (h : uCircWF c) : uCircWF (uFullAdder c a b cin).1 :=
  uCircWF_uOr _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uAnd _ _ _ (uCircWF_uXor _ _ _ (uCircWF_uXor _ _ _ h))))

lemma uCircWF_uRippleAdd (c : UCirc) (xs ys : List ℕ) (cin : ℕ) (h : uCircWF c) :
    uCircWF (uRippleAdd c xs ys cin).1 := by
  induction xs generalizing c ys cin with
  | nil => exact h
  | cons a t ih => rw [uRippleAdd]; exact ih _ _ _ (uCircWF_uFullAdder c _ _ _ h)

lemma uCircWF_uAdd (c : UCirc) (x y : List ℕ) (h : uCircWF c) : uCircWF (uAdd c x y).1 :=
  uCircWF_uRippleAdd _ _ _ _ (uCircWF_uConst c false h)

lemma uCircWF_uNotVec (c : UCirc) (x : List ℕ) (h : uCircWF c) : uCircWF (uNotVec c x).1 := by
  induction x generalizing c with
  | nil => exact h
  | cons a t ih => exact ih _ (uCircWF_uNot c a h)

lemma uCircWF_uNeg (c : UCirc) (x : List ℕ) (h : uCircWF c) : uCircWF (uNeg c x).1 :=
  uCircWF_uAdd _ _ _ (uCircWF_uConstNat _ _ _ (uCircWF_uNotVec c x h))

lemma uCircWF_uSub (c : UCirc) (x y : List ℕ) (h : uCircWF c) : uCircWF (uSub c x y).1 :=
  uCircWF_uAdd _ _ _ (uCircWF_uNeg c y h)

lemma uCircWF_uMuxVec (c : UCirc) (sel : ℕ) (x y : List ℕ) (h : uCircWF c) :
    uCircWF (uMuxVec c sel x y).1 := by
  induction x generalizing c y with
  | nil => exact h
  | cons a t ih => exact ih _ _ (uCircWF_uMux c sel a _ h)

lemma uCircWF_uSignExtend (c : UCirc) (L : ℕ) (x : List ℕ) (h : uCircWF c) :
    uCircWF (uSignExtend c L x).1 := by
  unfold uSignExtend; split_ifs; · exact uCircWF_uConstNat c L 0 h
  · exact h

lemma uCircWF_uMulConstNat (c : UCirc) (x : List ℕ) (n : ℕ) (h : uCircWF c) :
    uCircWF (uMulConstNat c x n).1 := by
  unfold uMulConstNat; split_ifs
  · exact uCircWF_uConstNat c x.length 0 h
  · suffices ∀ (bs : List Bool) (s : UCirc × List ℕ), uCircWF s.1 →
        uCircWF (bs.foldl (uMulConstNatStep x) s).1 from this _ (c, x) h
    intro bs; induction bs with
    | nil => intro s hs; exact hs
    | cons b t ih =>
      intro s hs
      apply ih
      unfold uMulConstNatStep; dsimp only; split_ifs
      · exact uCircWF_uAdd _ _ _ (uCircWF_uAdd _ _ _ hs)
      · exact uCircWF_uAdd _ _ _ hs

lemma uCircWF_uMulConstInt (c : UCirc) (x : List ℕ) (z : ℤ) (h : uCircWF c) :
    uCircWF (uMulConstInt c x z).1 := by
  unfold uMulConstInt; split_ifs
  · exact uCircWF_uNeg _ _ (uCircWF_uMulConstNat c x z.natAbs h)
  · exact uCircWF_uMulConstNat c x z.natAbs h

lemma uCircWF_uMulGaussConst (c : UCirc) (xr xi : List ℕ) (a b : ℤ) (h : uCircWF c) :
    uCircWF (uMulGaussConst c xr xi a b).1 :=
  uCircWF_uAdd _ _ _ (uCircWF_uMulConstInt _ _ _ (uCircWF_uMulConstInt _ _ _
    (uCircWF_uSub _ _ _ (uCircWF_uMulConstInt _ _ _ (uCircWF_uMulConstInt c xr a h)))))

lemma uMulConstInt_gates_le (c : UCirc) (x : List ℕ) (z : ℤ) :
    (uMulConstInt c x z).1.1 = c.1 ∧
    (uMulConstInt c x z).1.2.1 ≤ c.2.1 + ((encInt z).length + 1) * (44 * x.length + 2) + 25 * x.length + 1 ∧
    (uMulConstInt c x z).2.length = x.length ∧
    (∀ w ∈ (uMulConstInt c x z).2, w ∈ x ∨ w < uNumWires c + ((encInt z).length + 1) * (44 * x.length + 2) + 25 * x.length + 1) := by
  have hnat : (uMulConstNat c x z.natAbs).1.1 = c.1 ∧
      (uMulConstNat c x z.natAbs).1.2.1 ≤ c.2.1 + (encInt z).length * (44 * x.length + 2) + x.length ∧
      (uMulConstNat c x z.natAbs).2.length = x.length ∧
      (∀ w ∈ (uMulConstNat c x z.natAbs).2, w ∈ x ∨ w < uNumWires c + (encInt z).length * (44 * x.length + 2) + x.length) := by
    unfold uMulConstNat
    split_ifs
    · obtain ⟨h1, h2, h3, h4, _⟩ := uConstNat_enc_le c x.length 0
      exact ⟨h1, by omega, h3, fun w hw => Or.inr (lt_of_lt_of_le (h4 w hw) (by omega))⟩
    · obtain ⟨h1, h2, h3, h4, _⟩ := uMulConstNatFold_enc_le x (natBitsLSB z.natAbs).reverse.tail (c, x) rfl
      dsimp only at h1 h2 h3 h4
      have hbl : (natBitsLSB z.natAbs).reverse.tail.length ≤ (encInt z).length := by
        have h1' : (natBitsLSB z.natAbs).reverse.tail.length ≤ (natBitsLSB z.natAbs).length := by simp
        have h2' := natBitsLSB_length_le_encNat z.natAbs
        rw [encInt_length_eq]; omega
      have hmul := Nat.mul_le_mul_right (44 * x.length + 2) hbl
      exact ⟨h1, by omega, h3, fun w hw => by
        rcases h4 w hw with hx | hlt
        · exact Or.inl hx
        · exact Or.inr (lt_of_lt_of_le hlt (by omega))⟩
  unfold uMulConstInt; dsimp only
  have hring : ((encInt z).length + 1) * (44 * x.length + 2) =
      (encInt z).length * (44 * x.length + 2) + (44 * x.length + 2) := by ring
  split_ifs
  · obtain ⟨h1, h2, h3, h4, _⟩ := uNeg_enc_le (uMulConstNat c x z.natAbs).1 (uMulConstNat c x z.natAbs).2
    rw [hnat.2.2.1] at h2 h3 h4
    have hnw : uNumWires (uMulConstNat c x z.natAbs).1 ≤ uNumWires c + (encInt z).length * (44 * x.length + 2) + x.length := by
      unfold uNumWires; omega
    exact ⟨by omega, by omega, h3, fun w hw => Or.inr (lt_of_lt_of_le (h4 w hw) (by omega))⟩
  · exact ⟨hnat.1, by omega, hnat.2.2.1, fun w hw => by
      rcases hnat.2.2.2 w hw with hx | hlt
      · exact Or.inl hx
      · exact Or.inr (lt_of_lt_of_le hlt (by omega))⟩

lemma uMulGaussConst_gates_le (c : UCirc) (xr xi : List ℕ) (hlen : xi.length = xr.length) (a b : ℤ) :
    let G := (2 * (encInt a).length + 2 * (encInt b).length + 8) * (70 * xr.length + 4)
    (uMulGaussConst c xr xi a b).1.1 = c.1 ∧
    (uMulGaussConst c xr xi a b).1.2.1 ≤ c.2.1 + G ∧
    (uMulGaussConst c xr xi a b).2.1.length = xr.length ∧
    (uMulGaussConst c xr xi a b).2.2.length = xr.length ∧
    (∀ w ∈ (uMulGaussConst c xr xi a b).2.1, w < uNumWires c + G) ∧
    (∀ w ∈ (uMulGaussConst c xr xi a b).2.2, w < uNumWires c + G) := by
  have hsub_g : ∀ (c0 : UCirc) (u v : List ℕ), v.length = u.length →
      (uSub c0 u v).1.1 = c0.1 ∧ (uSub c0 u v).1.2.1 = c0.2.1 + 46 * u.length + 2 ∧
      (uSub c0 u v).2.length = u.length ∧
      (∀ w ∈ (uSub c0 u v).2, w < uNumWires c0 + 46 * u.length + 2) := by
    intro c0 u v huv
    unfold uSub; dsimp only
    obtain ⟨h1a, h1b, h1l, _, _⟩ := uNeg_enc_le c0 v
    obtain ⟨h2a, h2b, h2l, h2m, _⟩ := uAdd_enc_le (uNeg c0 v).1 u (uNeg c0 v).2
    refine ⟨by omega, by omega, h2l, fun w hw => ?_⟩
    have := h2m w hw; unfold uNumWires at this ⊢; omega
  unfold uMulGaussConst; dsimp only
  generalize hr1 : uMulConstInt c xr a = r1
  generalize hr2 : uMulConstInt r1.1 xi b = r2
  generalize hr3 : uSub r2.1 r1.2 r2.2 = r3
  generalize hr4 : uMulConstInt r3.1 xr b = r4
  generalize hr5 : uMulConstInt r4.1 xi a = r5
  generalize hr6 : uAdd r5.1 r4.2 r5.2 = r6
  obtain ⟨h1a, h1b, h1l, _⟩ := hr1 ▸ uMulConstInt_gates_le c xr a
  obtain ⟨h2a, h2b, h2l, _⟩ := hr2 ▸ uMulConstInt_gates_le r1.1 xi b
  obtain ⟨h3a, h3b, h3l, h3m⟩ := hr3 ▸ hsub_g r2.1 r1.2 r2.2 (by omega)
  obtain ⟨h4a, h4b, h4l, _⟩ := hr4 ▸ uMulConstInt_gates_le r3.1 xr b
  obtain ⟨h5a, h5b, h5l, _⟩ := hr5 ▸ uMulConstInt_gates_le r4.1 xi a
  obtain ⟨h6a, h6b, h6l, h6m, _⟩ := hr6 ▸ uAdd_enc_le r5.1 r4.2 r5.2
  rw [hlen] at h2b h2l h5b h5l
  rw [h1l] at h3b h3l h3m
  rw [h4l] at h6b h6l h6m
  set ea := (encInt a).length
  set eb := (encInt b).length
  set L := xr.length
  have hG : 2 * ((ea + 1) * (44 * L + 2) + 25 * L + 1) + 2 * ((eb + 1) * (44 * L + 2) + 25 * L + 1) +
      (46 * L + 2) + (22 * L + 1) ≤ (2 * ea + 2 * eb + 8) * (70 * L + 4) := by
    nlinarith
  refine ⟨by omega, by omega, h3l, h6l, ?_, ?_⟩
  · intro w hw
    have h := h3m w hw; unfold uNumWires at h ⊢; omega
  · intro w hw
    have h := h6m w hw; unfold uNumWires at h ⊢; omega

/-- One step of `cbTermProdLoop` on `UCirc`: `item = (((hatV_re, hatV_im), q), alphaWire)`. -/
abbrev UProdItem := ((ℤ × ℤ) × ℕ) × ℕ
abbrev encUProdItem : UProdItem → List Bool :=
  encCat (encCat (encCat encInt encInt) encNat) encNat

lemma splitEncUProdItem : HasPolySplitter encUProdItem :=
  ((splitEncInt.append splitEncInt).append splitEncNat).append splitEncNat

def uTermProdStep (s : UCirc × List ℕ × List ℕ) (item : UProdItem) : UCirc × List ℕ × List ℕ :=
  let r1 := uMulGaussConst s.1 s.2.1 s.2.2 item.1.1.1 (-item.1.1.2)
  let r0 := uMulGaussConst r1.1 s.2.1 s.2.2 (item.1.2 : ℤ) 0
  let rmR := uMuxVec r0.1 item.2 r1.2.1 r0.2.1
  let rmI := uMuxVec rmR.1 item.2 r1.2.2 r0.2.2
  (rmI.1, rmR.2, rmI.2)

lemma uTermProdStep_eq (C : BoolCircuit) (L : ℕ) (xr xi : Fin L → ℕ)
    (hatV : ℤ × ℤ) (q alpha : ℕ) :
    uTermProdStep (uCircOfBoolCircuit C, List.ofFn xr, List.ofFn xi) ((hatV, q), alpha) =
      let r1 := cbMulGaussConst C L xr xi hatV.1 (-hatV.2)
      let r0 := cbMulGaussConst r1.1 L xr xi (q : ℤ) 0
      let rmR := cbMuxVec r0.1 alpha L r1.2.1 r0.2.1
      let rmI := cbMuxVec rmR.1 alpha L r1.2.2 r0.2.2
      (uCircOfBoolCircuit rmI.1, List.ofFn rmR.2, List.ofFn rmI.2) := by
  simp [uTermProdStep, uMulGaussConst_eq, uMuxVec_eq]

lemma uTermProdStep_polyTM :
    PolyTM (encProd (encProd encUCirc (encProd (encList encNat) (encList encNat))) encUProdItem)
      (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (fun p => uTermProdStep p.1 p.2) := by
  let eS := encProd encUCirc (encProd (encList encNat) (encList encNat))
  let eIn := encProd eS encUProdItem
  have hc : PolyTM eIn encUCirc (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hxr : PolyTM eIn (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hxi : PolyTM eIn (encList encNat) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hunpack : PolyTM encUProdItem (encProd (encProd (encProd encInt encInt) encNat) encNat) _root_.id :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.cat_to_prod ((splitEncInt.append splitEncInt).append splitEncNat))
        (PolyTM.prodMap
          (PolyTM.of_eq (fun _ => rfl)
            (PolyTM.comp (PolyTM.cat_to_prod (splitEncInt.append splitEncInt))
              (PolyTM.prodMap (PolyTM.cat_to_prod splitEncInt) (PolyTM.id encNat))))
          (PolyTM.id encNat)))
  have hit : PolyTM eIn (encProd (encProd (encProd encInt encInt) encNat) encNat) (fun p => p.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (g := _root_.id) (PolyTM.snd (eb := eS) (ec := encUProdItem)) hunpack)
  have hre : PolyTM eIn encInt (fun p => p.2.1.1.1) := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of hit))
  have him : PolyTM eIn encInt (fun p => p.2.1.1.2) := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of hit))
  have hq : PolyTM eIn encNat (fun p => p.2.1.2) := PolyTM.snd_of (PolyTM.fst_of hit)
  have hal : PolyTM eIn encNat (fun p => p.2.2) := PolyTM.snd_of hit
  have hr1 := PolyTM.comp₂ hc (PolyTM.pair (PolyTM.pair hxr hxi) (PolyTM.pair hre (PolyTM.comp him PolyTM.intNeg)))
    uMulGaussConst_polyTM
  have hr0 := PolyTM.comp₂ (PolyTM.fst_of hr1)
    (PolyTM.pair (PolyTM.pair hxr hxi) (PolyTM.pair (PolyTM.comp hq PolyTM.intOfNat) (PolyTM.const eIn encInt 0)))
    uMulGaussConst_polyTM
  have hrmR := PolyTM.comp₂ (PolyTM.fst_of hr0)
    (PolyTM.pair hal (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of hr1)) (PolyTM.fst_of (PolyTM.snd_of hr0))))
    uMuxVec_polyTM
  have hrmI := PolyTM.comp₂ (PolyTM.fst_of hrmR)
    (PolyTM.pair hal (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of hr1)) (PolyTM.snd_of (PolyTM.snd_of hr0))))
    uMuxVec_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.fst_of hrmI) (PolyTM.pair (PolyTM.snd_of hrmR) (PolyTM.snd_of hrmI)))

lemma uTermProdLoop_eq {m : ℕ} (C : BoolCircuit) (L : ℕ)
    (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ) (alphas : Fin m → ℕ)
    (xr xi : Fin L → ℕ) (j : ℕ) (hj : j ≤ m) :
    ((List.finRange m).take j |>.map fun e => ((hatVs e, qs e), alphas e)).foldl
        uTermProdStep (uCircOfBoolCircuit C, List.ofFn xr, List.ofFn xi) =
      (uCircOfBoolCircuit (cbTermProdLoop C L hatVs qs alphas xr xi j hj).1,
       List.ofFn (cbTermProdLoop C L hatVs qs alphas xr xi j hj).2.1,
       List.ofFn (cbTermProdLoop C L hatVs qs alphas xr xi j hj).2.2) := by
  induction j with
  | zero => simp [cbTermProdLoop]
  | succ j ih =>
    have htake : (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [⟨j, hj⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [List.length_finRange]; omega)]
      simp [List.getElem_finRange]
    rw [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (by omega), uTermProdStep_eq]
    rfl

end UCircPairedWord

/-! ## Section 1C: `compileWeakRowSystem_polyTM_of_bound` -/

section CompileWeakRowSystemPolyTM

/-- Flat representation of `RowTermSpec`. -/
abbrev URowTerm := List ℕ × List ℕ
abbrev encURowTerm : URowTerm → List Bool := encCat (encList encNat) (encList encNat)

lemma splitEncURowTerm : HasPolySplitter encURowTerm :=
  (splitEncList splitEncNat).append (splitEncList splitEncNat)

def uRowTermOf {numWires m W : ℕ} (t : RowTermSpec numWires m W) : URowTerm :=
  (List.ofFn (fun b => (t.coeffWires b).1), List.ofFn (fun e => (t.alphaWires e).1))

lemma encURowTerm_of {numWires m W : ℕ} (t : RowTermSpec numWires m W) :
    encURowTerm (uRowTermOf t) = encRowTermSpec t := by
  unfold encURowTerm uRowTermOf encRowTermSpec encCat encFinFun
  have hmap : ∀ {k : ℕ} (f : Fin k → Fin numWires),
      encList (fun i : Fin numWires => encNat i.1) (List.ofFn f) =
      encList encNat (List.ofFn (fun j => (f j).1)) := by
    intro k f
    have h1 : List.ofFn (fun j => (f j).1) = (List.ofFn f).map Fin.val := by
      simp [List.map_ofFn]; rfl
    rw [h1]
    generalize List.ofFn f = l
    induction l with
    | nil => rfl
    | cons a t ih => simp [encList, ih]
  rw [hmap, hmap]

/-- Flat representation of `WeakRowSystem` matching `encodeWeakRowSystem` bit-for-bit. -/
abbrev UWeakRowSystem :=
  ℕ × List IntVec2 × (ℕ × ℕ × List RawGate) × ℕ × ℕ × ℕ × List (List URowTerm)

def uWeakRowSystemOf (S : WeakRowSystem) : UWeakRowSystem :=
  (S.m, List.ofFn S.vecs,
   (S.circuit.numInputs, S.circuit.numGates, (List.finRange S.circuit.numGates).map fun k => gateToRaw (S.circuit.gates k)),
   S.accWire.1, S.coeffWidth, S.k,
   List.ofFn fun j => (S.rowTerms j).map uRowTermOf)

def encUWeakRowSystem (u : UWeakRowSystem) : List Bool :=
  encNat u.1 ++ (encList encIntVec2 u.2.1 ++
  ((encNat u.2.2.1.1 ++ (encNat u.2.2.1.2.1 ++ encList encRawGate u.2.2.1.2.2)) ++
  (encNat u.2.2.2.1 ++ (encNat u.2.2.2.2.1 ++ (encNat u.2.2.2.2.2.1 ++
  encList (encList encURowTerm) u.2.2.2.2.2.2)))))

lemma encodeWeakRowSystem_eq_u (S : WeakRowSystem) :
    encodeWeakRowSystem S = encUWeakRowSystem (uWeakRowSystemOf S) := by
  unfold encodeWeakRowSystem encUWeakRowSystem uWeakRowSystemOf encFinFun
  dsimp only
  have hbc : encBoolCircuit S.circuit =
      encNat S.circuit.numInputs ++ encNat S.circuit.numGates ++
      encList encRawGate ((List.finRange S.circuit.numGates).map fun k => gateToRaw (S.circuit.gates k)) := by
    simpa [uCircOfBoolCircuit] using encBoolCircuit_eq_uCirc S.circuit
  have hrt : encList (encList encRowTermSpec) (List.ofFn S.rowTerms) =
      encList (encList encURowTerm) (List.ofFn fun j => (S.rowTerms j).map uRowTermOf) := by
    have h1 : List.ofFn (fun j => (S.rowTerms j).map uRowTermOf) =
        (List.ofFn S.rowTerms).map (fun r => r.map uRowTermOf) := by
      simp [List.map_ofFn]; rfl
    rw [h1]
    generalize List.ofFn S.rowTerms = rows
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, encList, ih]
      congr 2
      induction r with
      | nil => rfl
      | cons t ts iht => simp only [List.map_cons, encList, encURowTerm_of, iht]
  rw [hbc, hrt]
  simp only [List.append_assoc]

/-- Bounded `WeakRowSystem` subtype where `S.circuit.numInputs` is bounded by `P(|encodeWeakRowSystem S|)`. -/
abbrev BoundedWRS (P : Polynomial ℕ) :=
  { S : WeakRowSystem // S.circuit.numInputs ≤ P.eval (encodeWeakRowSystem S).length }

abbrev encBoundedWRS (P : Polynomial ℕ) : BoundedWRS P → List Bool :=
  fun x => encodeWeakRowSystem x.1

/-- Field extractors on `BoundedWRS P` via direct tail-splitting (no nested `prodMap`). -/
private def wrsTail1 (u : UWeakRowSystem) := u.2
private def wrsTail2 (u : UWeakRowSystem) := u.2.2
private def wrsTail3 (u : UWeakRowSystem) := u.2.2.2
private def wrsTail4 (u : UWeakRowSystem) := u.2.2.2.2
private def wrsTail5 (u : UWeakRowSystem) := u.2.2.2.2.2

private def encWRSTail5 (r : ℕ × List (List URowTerm)) : List Bool :=
  encNat r.1 ++ encList (encList encURowTerm) r.2
private def encWRSTail4 (r : ℕ × ℕ × List (List URowTerm)) : List Bool :=
  encNat r.1 ++ encWRSTail5 r.2
private def encWRSTail3 (r : ℕ × ℕ × ℕ × List (List URowTerm)) : List Bool :=
  encNat r.1 ++ encWRSTail4 r.2
private def encWRSCirc (c : ℕ × ℕ × List RawGate) : List Bool :=
  encNat c.1 ++ (encNat c.2.1 ++ encList encRawGate c.2.2)
private def encWRSTail2 (r : (ℕ × ℕ × List RawGate) × ℕ × ℕ × ℕ × List (List URowTerm)) : List Bool :=
  encWRSCirc r.1 ++ encWRSTail3 r.2
private def encWRSTail1 (r : List IntVec2 × (ℕ × ℕ × List RawGate) × ℕ × ℕ × ℕ × List (List URowTerm)) : List Bool :=
  encList encIntVec2 r.1 ++ encWRSTail2 r.2

private lemma wrs_raw_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encUWeakRowSystem (fun x => uWeakRowSystemOf x.1) :=
  PolyTM.reindex (fun x => encodeWeakRowSystem_eq_u x.1)

private lemma wrs_tail1_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encWRSTail1 (fun x => (uWeakRowSystemOf x.1).2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_raw_polyTM P) (splitEncNat.snd_concat (eb := encWRSTail1)))

private lemma wrs_tail2_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encWRSTail2 (fun x => (uWeakRowSystemOf x.1).2.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_tail1_polyTM P) ((splitEncList splitEncIntVec2).snd_concat (eb := encWRSTail2)))

private lemma splitEncWRSCirc : HasPolySplitter encWRSCirc :=
  HasPolySplitter.of_map (fun c : ℕ × ℕ × List RawGate => (c.1, (c.2.1, c.2.2)))
    (fun _ => rfl) (splitEncNat.append (splitEncNat.append (splitEncList splitEncRawGate)))

private lemma wrs_tail3_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encWRSTail3 (fun x => (uWeakRowSystemOf x.1).2.2.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_tail2_polyTM P) (splitEncWRSCirc.snd_concat (eb := encWRSTail3)))

private lemma wrs_tail4_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encWRSTail4 (fun x => (uWeakRowSystemOf x.1).2.2.2.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_tail3_polyTM P) (splitEncNat.snd_concat (eb := encWRSTail4)))

private lemma wrs_tail5_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encWRSTail5 (fun x => (uWeakRowSystemOf x.1).2.2.2.2.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_tail4_polyTM P) (splitEncNat.snd_concat (eb := encWRSTail5)))

lemma wrs_m_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedWRS P) encNat (fun x => x.1.m) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst) (wrs_raw_polyTM P) (splitEncNat.fst_concat (eb := encWRSTail1)))

lemma wrs_vecs_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encIntVec2) (fun x => List.ofFn x.1.vecs) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst) (wrs_tail1_polyTM P) ((splitEncList splitEncIntVec2).fst_concat (eb := encWRSTail2)))

lemma wrs_circ_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encUCirc (fun x => uCircOfBoolCircuit x.1.circuit) := by
  have hc : PolyTM (encBoundedWRS P) encWRSCirc (fun x => (uWeakRowSystemOf x.1).2.2.1) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := Prod.fst) (wrs_tail2_polyTM P) (splitEncWRSCirc.fst_concat (eb := encWRSTail3)))
  have h1 : PolyTM (encBoundedWRS P) encNat (fun x => x.1.circuit.numInputs) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := Prod.fst) hc (splitEncNat.fst_concat (eb := fun q : ℕ × List RawGate => encNat q.1 ++ encList encRawGate q.2)))
  have hrest : PolyTM (encBoundedWRS P) (fun q : ℕ × List RawGate => encNat q.1 ++ encList encRawGate q.2)
      (fun x => (x.1.circuit.numGates, (List.finRange x.1.circuit.numGates).map fun k => gateToRaw (x.1.circuit.gates k))) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := Prod.snd) hc (splitEncNat.snd_concat (eb := fun q : ℕ × List RawGate => encNat q.1 ++ encList encRawGate q.2)))
  have h2 : PolyTM (encBoundedWRS P) encNat (fun x => x.1.circuit.numGates) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := Prod.fst) hrest (splitEncNat.fst_concat (eb := encList encRawGate)))
  have h3 : PolyTM (encBoundedWRS P) (encList encRawGate)
      (fun x => ((List.finRange x.1.circuit.numGates).map fun k => gateToRaw (x.1.circuit.gates k)).reverse) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (PolyTM.comp (g := Prod.snd) hrest (splitEncNat.snd_concat (eb := encList encRawGate)))
        (PolyTM.listReverse splitEncRawGate))
  exact PolyTM.pair h1 (PolyTM.pair h2 h3)

lemma wrs_accWire_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedWRS P) encNat (fun x => x.1.accWire.1) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst) (wrs_tail3_polyTM P) (splitEncNat.fst_concat (eb := encWRSTail4)))

lemma wrs_coeffWidth_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedWRS P) encNat (fun x => x.1.coeffWidth) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst) (wrs_tail4_polyTM P) (splitEncNat.fst_concat (eb := encWRSTail5)))

lemma wrs_k_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedWRS P) encNat (fun x => x.1.k) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst) (wrs_tail5_polyTM P) (splitEncNat.fst_concat (eb := encList (encList encURowTerm))))

lemma wrs_rowTerms_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList (encList encURowTerm))
      (fun x => List.ofFn fun j => (x.1.rowTerms j).map uRowTermOf) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd) (wrs_tail5_polyTM P) (splitEncNat.snd_concat (eb := encList (encList encURowTerm))))

/-- Relate `Sized.bitSize S` to `(encodeWeakRowSystem S).length` for `x : BoundedWRS P`. -/
lemma encList_sum_ge {α : Type} (e : α → List Bool) (f : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, f a ≤ (e a).length) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

lemma wrs_bitSize_le (P : Polynomial ℕ) (x : BoundedWRS P) :
    Sized.bitSize x.1 ≤ (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 10).eval (encBoundedWRS P x).length := by
  set S := x.1
  set N := (encodeWeakRowSystem S).length
  have hlen_eq : N = (encNat S.m).length + (encFinFun encIntVec2 S.vecs).length +
      (encBoolCircuit S.circuit).length + (encNat S.accWire.1).length +
      (encNat S.coeffWidth).length + (encNat S.k).length +
      (encFinFun (encList encRowTermSpec) S.rowTerms).length := by
    simp only [N, encodeWeakRowSystem, List.length_append]
  have hm : S.m ≤ (encFinFun encIntVec2 S.vecs).length := by
    have := encList_length_ge encIntVec2 (List.ofFn S.vecs); simp [encFinFun] at this ⊢; omega
  have hk : S.k ≤ (encFinFun (encList encRowTermSpec) S.rowTerms).length := by
    have := encList_length_ge (encList encRowTermSpec) (List.ofFn S.rowTerms); simp [encFinFun] at this ⊢; omega
  have hgates : S.circuit.numGates ≤ (encBoolCircuit S.circuit).length := by
    have := encList_length_ge (fun k : Fin S.circuit.numGates => encGate (S.circuit.gates k)) (List.finRange S.circuit.numGates)
    simp only [encBoolCircuit, List.length_append, List.length_finRange] at this ⊢; omega
  have hcw : S.coeffWidth ≤ (encFinFun (encList encRowTermSpec) S.rowTerms).length := by
    have h0 : S.rowTerms ⟨0, S.hk⟩ ∈ List.ofFn S.rowTerms := List.mem_ofFn.mpr ⟨⟨0, S.hk⟩, rfl⟩
    have hne := S.rowNonempty ⟨0, S.hk⟩
    cases hr : S.rowTerms ⟨0, S.hk⟩ with
    | nil => rw [hr] at hne; simp at hne
    | cons t ts =>
      have ht_le : S.coeffWidth ≤ (encRowTermSpec t).length := by
        unfold encRowTermSpec encFinFun
        rw [List.length_append]
        have h1 := encList_length_ge (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.coeffWires)
        rw [List.length_ofFn] at h1
        change S.coeffWidth ≤ (encList (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.coeffWires)).length +
          (encList (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.alphaWires)).length
        omega
      have hrow_le : (encRowTermSpec t).length ≤ (encList encRowTermSpec (t :: ts)).length := by
        simp [encList]; omega
      have hmem_le : ∀ (y : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth))
          (rs : List (List (RowTermSpec S.circuit.numWires S.m S.coeffWidth))),
          y ∈ rs → (encList encRowTermSpec y).length ≤ (encList (encList encRowTermSpec) rs).length := by
        intro y rs; induction rs with
        | nil => intro h; cases h
        | cons a l ih =>
          intro h
          rw [encList, List.length_cons, List.length_append]
          rcases List.mem_cons.mp h with rfl | hl
          · omega
          · have := ih hl; omega
      rw [hr] at h0
      exact le_trans ht_le (le_trans hrow_le (hmem_le _ _ h0))
  have hvecs : (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) ≤ (encFinFun encIntVec2 S.vecs).length := by
    have hsum : (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) = ((List.ofFn S.vecs).map intVec2BitLen).sum := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum]
    apply encList_sum_ge
    intro u _
    unfold intVec2BitLen encIntVec2 intBitLen
    rw [List.length_append, encInt_length_eq, encInt_length_eq]
    have := natBitLen_le_encNat_length u.a.natAbs
    have := natBitLen_le_encNat_length u.b.natAbs
    omega
  have hrows : (∑ j : Fin S.k, (S.rowTerms j).length * (S.coeffWidth + S.m + 1)) ≤
      (encFinFun (encList encRowTermSpec) S.rowTerms).length := by
    have hsum : (∑ j : Fin S.k, (S.rowTerms j).length * (S.coeffWidth + S.m + 1)) =
        ((List.ofFn S.rowTerms).map fun r => r.length * (S.coeffWidth + S.m + 1)).sum := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum]
    apply encList_sum_ge
    suffices ∀ r : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth),
        r.length * (S.coeffWidth + S.m + 1) ≤ (encList encRowTermSpec r).length from
      fun r _ => this r
    intro r
    induction r with
    | nil => simp [encList]
    | cons t ts ih =>
      simp only [List.length_cons, encList, List.length_append]
      have ht : S.coeffWidth + S.m + 1 ≤ (encRowTermSpec t).length := by
        unfold encRowTermSpec encFinFun
        rw [List.length_append]
        have h1 := encList_length_ge (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.coeffWires)
        have h2 := encList_length_ge (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.alphaWires)
        rw [List.length_ofFn] at h1 h2
        change S.coeffWidth + S.m + 1 ≤
          (encList (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.coeffWires)).length +
          (encList (fun i : Fin S.circuit.numWires => encNat i.1) (List.ofFn t.alphaWires)).length
        omega
      have hmul : (ts.length + 1) * (S.coeffWidth + S.m + 1) =
          ts.length * (S.coeffWidth + S.m + 1) + (S.coeffWidth + S.m + 1) := by ring
      omega
  have hin : S.circuit.numInputs ≤ P.eval N := x.2
  show Sized.bitSize S ≤ (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 10).eval N
  simp only [Sized.bitSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- `PolyTM` for `IntVec2.normSq`, `IntVec2.quarterTurn`, `IntVec2.rotatedCoords`, `IntVec2.adjustParam`,
`IntVec2.angleAdjustVec`. -/
lemma intVec2_a_polyTM : PolyTM encIntVec2 encInt IntVec2.a :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst)
      (PolyTM.reindex (ea := encIntVec2) (eb := encCat encInt encInt) (f := fun u => (u.a, u.b)) (fun _ => rfl))
      (PolyTM.fst_cat (eb := encInt) splitEncInt))

lemma intVec2_b_polyTM : PolyTM encIntVec2 encInt IntVec2.b :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd)
      (PolyTM.reindex (ea := encIntVec2) (eb := encCat encInt encInt) (f := fun u => (u.a, u.b)) (fun _ => rfl))
      (PolyTM.snd_cat (eb := encInt) splitEncInt))

lemma intVec2_normSq_polyTM : PolyTM encIntVec2 encNat IntVec2.normSq := by
  have ha : PolyTM encIntVec2 encNat (fun u => u.a.natAbs) :=
    PolyTM.comp intVec2_a_polyTM PolyTM.intNatAbs
  have hb : PolyTM encIntVec2 encNat (fun u => u.b.natAbs) :=
    PolyTM.comp intVec2_b_polyTM PolyTM.intNatAbs
  exact PolyTM.of_eq (fun u => by simp [IntVec2.normSq, sq])
    (PolyTM.comp₂ (PolyTM.comp₂ ha ha PolyTM.natMul) (PolyTM.comp₂ hb hb PolyTM.natMul) PolyTM.natAdd)

lemma intVec2_angleAdjustVec_polyTM :
    PolyTM (encProd encIntVec2 encNat) encGaussianRat (fun p => p.1.angleAdjustVec p.2) := by
  let eIn := encProd encIntVec2 encNat
  have hu : PolyTM eIn encIntVec2 Prod.fst := PolyTM.fst
  have hM : PolyTM eIn encNat Prod.snd := PolyTM.snd
  have ha : PolyTM eIn encInt (fun p => p.1.a) := PolyTM.comp hu intVec2_a_polyTM
  have hb : PolyTM eIn encInt (fun p => p.1.b) := PolyTM.comp hu intVec2_b_polyTM
  have haAbs : PolyTM eIn encNat (fun p => p.1.a.natAbs) := PolyTM.comp ha PolyTM.intNatAbs
  have hbAbs : PolyTM eIn encNat (fun p => p.1.b.natAbs) := PolyTM.comp hb PolyTM.intNatAbs
  have hgeAB : PolyTM eIn encBool (fun p => decide (p.1.b.natAbs ≤ p.1.a.natAbs)) :=
    PolyTM.comp₂ hbAbs haAbs PolyTM.natBle
  have hgeA0 : PolyTM eIn encBool (fun p => decide ((0 : ℤ) ≤ p.1.a)) :=
    PolyTM.comp₂ (PolyTM.const eIn encInt 0) ha PolyTM.intBle
  have hgeB0 : PolyTM eIn encBool (fun p => decide ((0 : ℤ) ≤ p.1.b)) :=
    PolyTM.comp₂ (PolyTM.const eIn encInt 0) hb PolyTM.intBle
  have hQT : PolyTM eIn encGaussianRat (fun p => p.1.quarterTurn) :=
    PolyTM.of_eq (fun p => by
      unfold IntVec2.quarterTurn; simp only [ge_iff_le]
      by_cases h1 : p.1.b.natAbs ≤ p.1.a.natAbs <;> by_cases h2 : 0 ≤ p.1.a <;>
        by_cases h3 : 0 ≤ p.1.b <;> simp [h1, h2, h3])
      (PolyTM.ite hgeAB
        (PolyTM.ite hgeA0 (PolyTM.const eIn encGaussianRat 1) (PolyTM.const eIn encGaussianRat (-1)))
        (PolyTM.ite hgeB0 (PolyTM.const eIn encGaussianRat (-GaussianRat.I)) (PolyTM.const eIn encGaussianRat GaussianRat.I)))
  have hRot : PolyTM eIn (encProd encInt encInt) (fun p => p.1.rotatedCoords) :=
    PolyTM.of_eq (fun p => by
      unfold IntVec2.rotatedCoords; simp only [ge_iff_le]
      by_cases h1 : p.1.b.natAbs ≤ p.1.a.natAbs <;> by_cases h2 : 0 ≤ p.1.a <;>
        by_cases h3 : 0 ≤ p.1.b <;> simp [h1, h2, h3])
      (PolyTM.ite hgeAB
        (PolyTM.ite hgeA0 (PolyTM.pair ha hb) (PolyTM.pair (PolyTM.comp ha PolyTM.intNeg) (PolyTM.comp hb PolyTM.intNeg)))
        (PolyTM.ite hgeB0 (PolyTM.pair hb (PolyTM.comp ha PolyTM.intNeg)) (PolyTM.pair (PolyTM.comp hb PolyTM.intNeg) ha)))
  have hns : PolyTM eIn encNat (fun p => p.1.normSq) := PolyTM.comp hu intVec2_normSq_polyTM
  have hM2d : PolyTM eIn encNat (fun p => p.2 ^ 2 * p.1.normSq) :=
    PolyTM.of_eq (fun p => by simp [sq]) (PolyTM.comp₂ (PolyTM.comp₂ hM hM PolyTM.natMul) hns PolyTM.natMul)
  have hr : PolyTM eIn encRat (fun p => (Nat.sqrt (p.2 ^ 2 * p.1.normSq) : ℚ) / (p.2 : ℚ)) :=
    PolyTM.comp₂ (PolyTM.comp (PolyTM.comp hM2d PolyTM.natSqrt) PolyTM.ratOfNat)
      (PolyTM.comp hM PolyTM.ratOfNat) PolyTM.ratDiv
  have hParam : PolyTM eIn encRat (fun p => p.1.adjustParam p.2) :=
    PolyTM.of_eq (fun p => by unfold IntVec2.adjustParam; rfl)
      (PolyTM.comp₂
        (PolyTM.comp (PolyTM.comp (PolyTM.snd_of hRot) PolyTM.ratOfInt) PolyTM.ratNeg)
        (PolyTM.comp₂ hr (PolyTM.comp (PolyTM.fst_of hRot) PolyTM.ratOfInt) PolyTM.ratAdd)
        PolyTM.ratDiv)
  have hRotGR : PolyTM eIn encGaussianRat (fun p => p.1.angleAdjustRot p.2) :=
    PolyTM.of_eq (fun p => by unfold IntVec2.angleAdjustRot; rfl)
      (PolyTM.comp₂ (PolyTM.comp hParam PolyTM.gRatCayley) hQT PolyTM.gRatMul)
  have hToGR : PolyTM eIn encGaussianRat (fun p => p.1.toGaussianRat) := by
    have h := PolyTM.concat (PolyTM.comp ha PolyTM.ratOfInt) (PolyTM.comp hb PolyTM.ratOfInt)
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encGaussianRat, IntVec2.toGaussianRat] using m.outputsFun p⟩⟩
  exact PolyTM.of_eq (fun p => by unfold IntVec2.angleAdjustVec; rfl)
    (PolyTM.comp₂ hRotGR hToGR PolyTM.gRatMul)

/-- Flat representation of `SchedItem S`: `none` = checkpoint, `some (term, neg)` = term. -/
abbrev USchedItem := Option (URowTerm × Bool)
abbrev encUSchedItem : USchedItem → List Bool := encOption (encCat encURowTerm encBool)

lemma splitEncUSchedItem : HasPolySplitter encUSchedItem :=
  splitEncOption (splitEncURowTerm.append splitEncBool)

def uSchedItemOf {S : WeakRowSystem} : SchedItem S → USchedItem
  | .checkpoint _ => none
  | .term spec neg => some (uRowTermOf spec, neg)

def uFullSched (S : WeakRowSystem) : List USchedItem :=
  (fullSched S).map uSchedItemOf

lemma uFullSched_eq (S : WeakRowSystem) :
    uFullSched S =
      ((List.ofFn fun j : Fin S.k => (S.rowTerms j).map uRowTermOf).zipIdx).flatMap fun p =>
        let evals := p.1.map fun t => Option.some (t, false)
        if p.2 + 1 < S.k then evals ++ [Option.none] ++ p.1.map fun t => Option.some (t, true)
        else evals := by
  unfold uFullSched fullSched
  rw [List.map_flatMap]
  have hzip : (List.ofFn fun j : Fin S.k => (S.rowTerms j).map uRowTermOf).zipIdx =
      (List.finRange S.k).map fun j => ((S.rowTerms j).map uRowTermOf, j.1) := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i hi1 hi2
      simp only [List.getElem_zipIdx, List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Nat.zero_add]
      rfl
  rw [hzip, List.flatMap_map]
  congr 1
  funext j
  unfold rowSched
  dsimp only
  split_ifs <;> simp [uSchedItemOf, List.map_map, Function.comp_def]

lemma wrs_fullSched_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encUSchedItem) (fun x => uFullSched x.1) := by
  have hk := wrs_k_polyTM P
  have hrows := wrs_rowTerms_polyTM P
  have hzip : PolyTM (encBoundedWRS P) (encList (encCat (encList encURowTerm) encNat))
      (fun x => (List.ofFn fun j : Fin x.1.k => (x.1.rowTerms j).map uRowTermOf).zipIdx) :=
    PolyTM.comp hrows (PolyTM.listZipIdx (splitEncList splitEncURowTerm))
  let eElem := encCat (encList encURowTerm) encNat
  let eIn := encProd encNat eElem
  have hrow : PolyTM eIn (encList encURowTerm) (fun p => p.2.1) :=
    PolyTM.comp PolyTM.snd (PolyTM.fst_cat (splitEncList splitEncURowTerm))
  have hidx : PolyTM eIn encNat (fun p => p.2.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.snd_cat (splitEncList splitEncURowTerm))
  have mkMap (neg : Bool) : PolyTM eIn (encList encUSchedItem)
      (fun p => p.2.1.map fun t => Option.some (t, neg)) := by
    have hitem : PolyTM encURowTerm encUSchedItem (fun t => Option.some (t, neg)) :=
      PolyTM.comp (PolyTM.concat (PolyTM.id encURowTerm) (PolyTM.const encURowTerm encBool neg))
        (PolyTM.some (encCat encURowTerm encBool))
    exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hrow (PolyTM.listMap0 splitEncURowTerm hitem))
  have hevals := mkMap false
  have hresets := mkMap true
  have hcond : PolyTM eIn encBool (fun p => decide (p.2.2 + 1 < p.1)) :=
    PolyTM.comp₂ (PolyTM.comp hidx PolyTM.natSucc) PolyTM.fst PolyTM.natBlt
  have hstep : PolyTM eIn (encList encUSchedItem)
      (fun p => if p.2.2 + 1 < p.1 then
        (p.2.1.map fun t => Option.some (t, false)) ++ [Option.none] ++ (p.2.1.map fun t => Option.some (t, true))
        else p.2.1.map fun t => Option.some (t, false)) :=
    PolyTM.of_eq (fun p => by simp)
      (PolyTM.ite hcond
        (PolyTM.comp₂ (PolyTM.comp₂ hevals (PolyTM.const eIn (encList encUSchedItem) [Option.none])
          (PolyTM.listAppend encUSchedItem)) hresets (PolyTM.listAppend encUSchedItem))
        hevals)
  have hfm := PolyTM.listFlatMap (ea := encNat) (encA := eElem)
    (f := fun k p => if p.2 + 1 < k then
      (p.1.map fun t => Option.some (t, false)) ++ [Option.none] ++ (p.1.map fun t => Option.some (t, true))
      else p.1.map fun t => Option.some (t, false))
    ((splitEncList splitEncURowTerm).append splitEncNat) hstep
  have h := PolyTM.comp (PolyTM.pair hk hzip) hfm
  exact PolyTM.of_eq (fun x => (uFullSched_eq x.1).symm) h

lemma wrs_countTerms_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => countTerms (fullSched x.1)) := by
  have hfilt : PolyTM (encBoundedWRS P) (encList encUSchedItem)
      (fun x => (uFullSched x.1).filter Option.isSome) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (wrs_fullSched_polyTM P)
        (PolyTM.listFilter0 splitEncUSchedItem (PolyTM.isSome (encCat encURowTerm encBool))))
  refine PolyTM.of_eq (fun x => ?_) (PolyTM.comp hfilt (PolyTM.listLen splitEncUSchedItem))
  dsimp only [Function.comp_apply, uFullSched]
  induction fullSched x.1 with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | term _ _ => simp [countTerms, uSchedItemOf, ih]; omega
    | checkpoint _ => simp [countTerms, uSchedItemOf, ih]

lemma wrs_maxNormSq_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => maxNormSq x.1) := by
  have hmap : PolyTM (encBoundedWRS P) (encList encNat)
      (fun x => (List.ofFn x.1.vecs).map fun u => u.normSq + 1) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (wrs_vecs_polyTM P)
        (PolyTM.listMap0 splitEncIntVec2 (PolyTM.comp intVec2_normSq_polyTM PolyTM.natSucc)))
  refine PolyTM.of_eq (fun x => ?_) (PolyTM.comp hmap PolyTM.listSumNat)
  dsimp only [Function.comp_apply, maxNormSq]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma wrs_polyCoeff_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => polyCoeff x.1) := by
  let eW := encBoundedWRS P
  have hm := wrs_m_polyTM P
  have hcw := wrs_coeffWidth_polyTM P
  have hcirc := wrs_circ_polyTM P
  have hIn : PolyTM eW encNat (fun x => x.1.circuit.numInputs) := PolyTM.fst_of hcirc
  have hG : PolyTM eW encNat (fun x => x.1.circuit.numGates) := PolyTM.fst_of (PolyTM.snd_of hcirc)
  have hct := wrs_countTerms_polyTM P
  have hfsLen : PolyTM eW encNat (fun x => (fullSched x.1).length) :=
    PolyTM.of_eq (fun x => by simp [uFullSched]) (PolyTM.comp (wrs_fullSched_polyTM P) (PolyTM.listLen splitEncUSchedItem))
  have hmns5 : PolyTM eW encNat (fun x => (maxNormSq x.1 + 1) ^ 5) := by
    have h := PolyTM.comp (PolyTM.comp (wrs_maxNormSq_polyTM P) PolyTM.natSucc) PolyTM.natPow5
    exact PolyTM.of_eq (fun _ => rfl) h
  have hbaseLog : PolyTM eW encNat (fun x => Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) := by
    have h := PolyTM.comp (PolyTM.comp (PolyTM.comp hmns5 (PolyTM.natMulConst 2048)) PolyTM.natLog2) (PolyTM.natAddConst 6)
    exact PolyTM.of_eq (fun _ => rfl) h
  have hbl6 : PolyTM eW encNat (fun x => (Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) + 6) := by
    have h := PolyTM.comp hbaseLog (PolyTM.natAddConst 6)
    exact PolyTM.of_eq (fun _ => rfl) h
  have hL : PolyTM eW encNat (fun x => x.1.coeffWidth + 2 + x.1.m * ((Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) + 6)) := by
    have h := PolyTM.comp₂ (PolyTM.comp hcw (PolyTM.natAddConst 2)) (PolyTM.comp₂ hm hbl6 PolyTM.natMul) PolyTM.natAdd
    exact PolyTM.of_eq (fun _ => rfl) h
  have hT1 : PolyTM eW encNat (fun x => 26 * (x.1.coeffWidth + 2 + x.1.m * ((Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) + 6)) + 1) := by
    have h := PolyTM.comp (PolyTM.comp hL (PolyTM.natMulConst 26)) (PolyTM.natAddConst 1)
    exact PolyTM.of_eq (fun _ => rfl) h
  have hT2a : PolyTM eW encNat (fun x => 8 * ((Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) + 6) + 5) := by
    have h := PolyTM.comp (PolyTM.comp hbl6 (PolyTM.natMulConst 8)) (PolyTM.natAddConst 5)
    exact PolyTM.of_eq (fun _ => rfl) h
  have hT2b : PolyTM eW encNat (fun x => 46 * (x.1.coeffWidth + 2 + x.1.m * ((Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6) + 6)) + 2) := by
    have h := PolyTM.comp (PolyTM.comp hL (PolyTM.natMulConst 46)) (PolyTM.natAddConst 2)
    exact PolyTM.of_eq (fun _ => rfl) h
  have hT : PolyTM eW encNat (fun x =>
      let baseLog := Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6
      let L_coef := x.1.coeffWidth + 2 + x.1.m * (baseLog + 6)
      (26 * L_coef + 1) + x.1.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2))) := by
    have h := PolyTM.comp₂ hT1 (PolyTM.comp₂ hm (PolyTM.comp₂ hT2a hT2b PolyTM.natMul) PolyTM.natMul) PolyTM.natAdd
    exact PolyTM.of_eq (fun _ => rfl) h
  have hC : PolyTM eW encNat (fun x =>
      let baseLog := Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6
      let L_coef := x.1.coeffWidth + 2 + x.1.m * (baseLog + 6)
      let T_coef := (26 * L_coef + 1) + x.1.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2))
      x.1.circuit.numInputs + 2 * x.1.circuit.numGates + 2 * countTerms (fullSched x.1) * T_coef) := by
    have h := PolyTM.comp₂
      (PolyTM.comp₂ hIn (PolyTM.comp hG PolyTM.natMul2) PolyTM.natAdd)
      (PolyTM.comp₂ (PolyTM.comp hct PolyTM.natMul2) hT PolyTM.natMul)
      PolyTM.natAdd
    exact PolyTM.of_eq (fun _ => rfl) h
  have hO : PolyTM eW encNat (fun x =>
      let baseLog := Nat.log 2 (2048 * (maxNormSq x.1 + 1) ^ 5) + 6
      let L_coef := x.1.coeffWidth + 2 + x.1.m * (baseLog + 6)
      (fullSched x.1).length * (4 * x.1.m + 4 * L_coef + 1)) := by
    have h := PolyTM.comp₂ hfsLen
      (PolyTM.comp (PolyTM.comp₂ (PolyTM.comp hm (PolyTM.natMulConst 4))
        (PolyTM.comp hL (PolyTM.natMulConst 4)) PolyTM.natAdd) (PolyTM.natAddConst 1))
      PolyTM.natMul
    exact PolyTM.of_eq (fun _ => rfl) h
  have h := PolyTM.comp (PolyTM.comp₂ hC hO PolyTM.natAdd) (PolyTM.natAddConst 1)
  exact PolyTM.of_eq (fun _ => rfl) h

lemma wrs_chooseK_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => chooseK x.1) := by
  unfold chooseK
  have h1 := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (wrs_polyCoeff_polyTM P) PolyTM.natMul2) (PolyTM.natAddConst 2))
    (PolyTM.natMulConst (10 ^ 7))
  have hD := PolyTM.comp' h1 PolyTM.natPow4
  have h := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hD PolyTM.natLog2) (PolyTM.natAddConst 60)) PolyTM.natMul2
  exact h

lemma wrs_chooseM_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => chooseM x.1) := by
  refine PolyTM.of_eq (fun x => by rw [chooseM])
    (PolyTM.natPow_on (PolyTM.const (encBoundedWRS P) encNat 2) (wrs_chooseK_polyTM P)
      (Polynomial.C 550 * (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11)) (fun x => ?_))
  have h1 := chooseK_le x.1
  have h2 := wrs_bitSize_le P x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h2 ⊢
  omega

lemma wrs_factorBound_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => factorBound x.1 (chooseM x.1)) := by
  unfold factorBound
  have hM4 := PolyTM.comp' (PolyTM.comp' (wrs_chooseM_polyTM P) PolyTM.natPow4) (PolyTM.natMulConst 1024)
  have hmns5 := PolyTM.comp' (PolyTM.comp' (wrs_maxNormSq_polyTM P) PolyTM.natSucc) PolyTM.natPow5
  have h := PolyTM.comp₂ hM4 hmns5 PolyTM.natMul
  exact h

lemma wrs_bitWidth_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => bitWidth x.1 (chooseM x.1)) := by
  unfold bitWidth
  have hlog := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (wrs_factorBound_polyTM P) PolyTM.natMul2) PolyTM.natLog2)
    (PolyTM.natAddConst 2)
  have h := PolyTM.comp₂ (PolyTM.comp' (wrs_coeffWidth_polyTM P) (PolyTM.natAddConst 2))
    (PolyTM.comp₂ (wrs_m_polyTM P) hlog PolyTM.natMul) PolyTM.natAdd
  exact h

lemma wrs_adjVList_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encGaussianRat)
      (fun x => List.ofFn (adjV x.1 (chooseM x.1))) := by
  have h2M : PolyTM (encBoundedWRS P) encNat (fun x => 2 * chooseM x.1) :=
    PolyTM.comp (wrs_chooseM_polyTM P) PolyTM.natMul2
  have hfn : PolyTM (encProd encNat encIntVec2) encGaussianRat (fun p => p.2.angleAdjustVec p.1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp PolyTM.swap intVec2_angleAdjustVec_polyTM)
  have hmap := PolyTM.comp (PolyTM.pair h2M (wrs_vecs_polyTM P))
    (PolyTM.listMap (f := fun m u => u.angleAdjustVec m) splitEncIntVec2 hfn)
  refine PolyTM.of_eq (fun x => ?_) hmap
  simp [List.map_ofFn]; rfl

/-- Extract `(q.num, q.den)` from `encRat q`. -/
lemma rat_num_polyTM : PolyTM encRat encInt Rat.num :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst)
      (PolyTM.reindex (ea := encRat) (eb := encCat encInt encNat) (f := fun q => (q.num, q.den)) (fun _ => rfl))
      (PolyTM.fst_cat (eb := encNat) splitEncInt))

lemma rat_den_polyTM : PolyTM encRat encNat Rat.den :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd)
      (PolyTM.reindex (ea := encRat) (eb := encCat encInt encNat) (f := fun q => (q.num, q.den)) (fun _ => rfl))
      (PolyTM.snd_cat (eb := encNat) splitEncInt))

lemma gRat_re_polyTM : PolyTM encGaussianRat encRat GaussianRat.re :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.fst)
      (PolyTM.reindex (ea := encGaussianRat) (eb := encCat encRat encRat) (f := fun g => (g.re, g.im)) (fun _ => rfl))
      (PolyTM.fst_cat (eb := encRat) splitEncRat))

lemma gRat_im_polyTM : PolyTM encGaussianRat encRat GaussianRat.im :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (g := Prod.snd)
      (PolyTM.reindex (ea := encGaussianRat) (eb := encCat encRat encRat) (f := fun g => (g.re, g.im)) (fun _ => rfl))
      (PolyTM.snd_cat (eb := encRat) splitEncRat))

lemma wrs_adjFactors_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList (encCat (encCat encInt encInt) encNat))
      (fun x => List.ofFn fun e : Fin x.1.m => (adjHat x.1 (chooseM x.1) e, adjQ x.1 (chooseM x.1) e)) := by
  have hf : PolyTM encGaussianRat (encCat (encCat encInt encInt) encNat)
      (fun g => ((g.re.num * (g.im.den : ℤ), g.im.num * (g.re.den : ℤ)), g.re.den * g.im.den)) := by
    have hrn : PolyTM encGaussianRat encInt (fun g => g.re.num) := PolyTM.comp gRat_re_polyTM rat_num_polyTM
    have hrd : PolyTM encGaussianRat encNat (fun g => g.re.den) := PolyTM.comp gRat_re_polyTM rat_den_polyTM
    have hin : PolyTM encGaussianRat encInt (fun g => g.im.num) := PolyTM.comp gRat_im_polyTM rat_num_polyTM
    have hid : PolyTM encGaussianRat encNat (fun g => g.im.den) := PolyTM.comp gRat_im_polyTM rat_den_polyTM
    exact PolyTM.concat
      (PolyTM.concat (PolyTM.comp₂ hrn (PolyTM.comp hid PolyTM.intOfNat) PolyTM.intMul)
        (PolyTM.comp₂ hin (PolyTM.comp hrd PolyTM.intOfNat) PolyTM.intMul))
      (PolyTM.comp₂ hrd hid PolyTM.natMul)
  have hmap := PolyTM.comp (wrs_adjVList_polyTM P) (PolyTM.listMap0 splitEncGaussianRat hf)
  refine PolyTM.of_eq (fun x => ?_) hmap
  simp [List.map_ofFn, adjHat, adjQ]; rfl

lemma wrs_adjQProd_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => adjQProd x.1 (chooseM x.1)) := by
  have hqs : PolyTM (encBoundedWRS P) (encList encNat) (fun x => List.ofFn (adjQ x.1 (chooseM x.1))) := by
    have hmap := PolyTM.comp (wrs_adjFactors_polyTM P)
      (PolyTM.listMap0 ((splitEncInt.append splitEncInt).append splitEncNat)
        (PolyTM.snd_cat (splitEncInt.append splitEncInt)))
    refine PolyTM.of_eq (fun x => ?_) hmap
    simp [List.map_ofFn]; rfl
  refine PolyTM.of_eq (fun x => ?_) (PolyTM.comp hqs PolyTM.listProdNat)
  dsimp only [Function.comp_apply, adjQProd]
  rw [List.prod_ofFn]

lemma bitWidth_le_compileWeakRowSystem_n (S : WeakRowSystem) :
    bitWidth S (chooseM S) ≤ (compileWeakRowSystem S).n := by
  have haux : ∀ (C : BoolCircuit) (items : List (SchedItem S)),
      1 ≤ countTerms items →
      bitWidth S (chooseM S) ≤
        (buildOrigLevels S (chooseM S) 1 (compileSchedCircuit S (chooseM S) C items).1.numWires
          (compileSchedCircuit S (chooseM S) C items).2).length := by
    intro C items
    induction items generalizing C with
    | nil => simp [countTerms]
    | cons it rest ih =>
      intro hct
      cases it with
      | checkpoint j =>
        simp only [compileSchedCircuit, buildOrigLevels, List.length_cons]
        simp only [countTerms] at hct
        have := ih C hct
        omega
      | term spec neg =>
        simp only [compileSchedCircuit, buildOrigLevels, List.length_append, termBlockLevels_length]
        omega
  have h1 := haux S.circuit (fullSched S) (countTerms_fullSched_pos S)
  unfold compileWeakRowSystem compileWordAt
  dsimp only
  omega

lemma wrs_bitWidth_unary_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encUnary (fun x => bitWidth x.1 (chooseM x.1)) := by
  let Q : Polynomial ℕ := Polynomial.C (10 ^ 12) * (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11) ^ 7
  refine PolyTM.natToUnary (wrs_bitWidth_polyTM P) Q (fun x => ?_)
  have h1 := bitWidth_le_compileWeakRowSystem_n x.1
  have h2 := compileWeakRowSystem_n_le x.1
  have h3 := wrs_bitSize_le P x
  have hpow : (Sized.bitSize x.1 + 1) ^ 7 ≤
      ((P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11).eval (encBoundedWRS P x).length) ^ 7 := by
    apply Nat.pow_le_pow_left
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3 ⊢
    omega
  have hQ : Q.eval (encBoundedWRS P x).length =
      10 ^ 12 * ((P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11).eval (encBoundedWRS P x).length) ^ 7 := by
    simp [Q]
  rw [hQ]
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left _ hpow))

/-! #### Untyped `compileSchedCircuit` via flattened action fold -/

abbrev UCompiledItem := Option (URowTerm × List ℕ × List ℕ)

abbrev encUCompiledItem : UCompiledItem → List Bool :=
  encOption (encCat encURowTerm (encCat (encList encNat) (encList encNat)))

lemma splitEncUCompiledItem : HasPolySplitter encUCompiledItem :=
  splitEncOption (splitEncURowTerm.append ((splitEncList splitEncNat).append (splitEncList splitEncNat)))

def uCompiledItemOf {S : WeakRowSystem} {L : ℕ} : CompiledItem S L → UCompiledItem
  | .checkpoint _ => none
  | .term spec _ reW imW => some (uRowTermOf spec, List.ofFn reW, List.ofFn imW)

abbrev USchedAct := Option (Option (URowTerm × Bool) × Option UProdItem)

abbrev encUSchedAct : USchedAct → List Bool :=
  encOption (encCat (encOption (encCat encURowTerm encBool)) (encOption encUProdItem))

lemma splitEncUSchedAct : HasPolySplitter encUSchedAct :=
  splitEncOption ((splitEncOption (splitEncURowTerm.append splitEncBool)).append (splitEncOption splitEncUProdItem))

def uSchedActOfItem (adjF : List ((ℤ × ℤ) × ℕ)) : USchedItem → List USchedAct
  | none => [none]
  | some (spec, neg) =>
    [some (some (spec, neg), none)] ++
    (adjF.zipIdx.map fun p => some (none, some (p.1, spec.2.getD p.2 0))) ++
    [some (none, none)]

abbrev UCompState := (UCirc × List UCompiledItem) × (URowTerm × List ℕ × List ℕ)

abbrev encUCompState : UCompState → List Bool :=
  encCat (encCat encUCirc (encList encUCompiledItem))
    (encCat encURowTerm (encCat (encList encNat) (encList encNat)))

def uCompStep (L : ℕ) (st : UCompState) (act : USchedAct) : UCompState :=
  match act with
  | none => ((st.1.1, none :: st.1.2), st.2)
  | some (some (spec, neg), _) =>
    let r1 := uSignExtend st.1.1 L spec.1
    let r2 := if neg then r1 else uNeg r1.1 r1.2
    let r3 := uConstNat r2.1 L 0
    ((r3.1, st.1.2), (spec, r2.2, r3.2))
  | some (none, some pi) =>
    let r := uTermProdStep (st.1.1, st.2.2.1, st.2.2.2) pi
    ((r.1, st.1.2), (st.2.1, r.2.1, r.2.2))
  | some (none, none) =>
    ((st.1.1, some st.2 :: st.1.2), st.2)

lemma uCompStep_polyTM :
    PolyTM (encProd (encProd encUnary encUCompState) encUSchedAct) encUCompState
      (fun p => uCompStep p.1.1 p.1.2 p.2) := by
  let eIn := encProd (encProd encUnary encUCompState) encUSchedAct
  let eCur := encCat encURowTerm (encCat (encList encNat) (encList encNat))
  let eSt1 := encCat encUCirc (encList encUCompiledItem)
  let sSt1 : HasPolySplitter eSt1 := splitEncUCirc.append (splitEncList splitEncUCompiledItem)
  have hL : PolyTM eIn encUnary (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hSt : PolyTM eIn encUCompState (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hSt1 : PolyTM eIn eSt1 (fun p => p.1.2.1) := PolyTM.comp hSt (PolyTM.fst_cat sSt1)
  have hCur : PolyTM eIn eCur (fun p => p.1.2.2) := PolyTM.comp hSt (PolyTM.snd_cat sSt1)
  have hC : PolyTM eIn encUCirc (fun p => p.1.2.1.1) := PolyTM.comp hSt1 (PolyTM.fst_cat splitEncUCirc)
  have hItems : PolyTM eIn (encList encUCompiledItem) (fun p => p.1.2.1.2) :=
    PolyTM.comp hSt1 (PolyTM.snd_cat splitEncUCirc)
  have hCurSpec : PolyTM eIn encURowTerm (fun p => p.1.2.2.1) := PolyTM.comp hCur (PolyTM.fst_cat splitEncURowTerm)
  have hCurW : PolyTM eIn (encCat (encList encNat) (encList encNat)) (fun p => p.1.2.2.2) :=
    PolyTM.comp hCur (PolyTM.snd_cat splitEncURowTerm)
  have hCurRe : PolyTM eIn (encList encNat) (fun p => p.1.2.2.2.1) :=
    PolyTM.comp hCurW (PolyTM.fst_cat (splitEncList splitEncNat))
  have hCurIm : PolyTM eIn (encList encNat) (fun p => p.1.2.2.2.2) :=
    PolyTM.comp hCurW (PolyTM.snd_cat (splitEncList splitEncNat))
  have hAct : PolyTM eIn encUSchedAct (fun p => p.2) := PolyTM.snd
  let eInner := encCat (encOption (encCat encURowTerm encBool)) (encOption encUProdItem)
  let sInner1 : HasPolySplitter (encOption (encCat encURowTerm encBool)) :=
    splitEncOption (splitEncURowTerm.append splitEncBool)
  have hActSome : PolyTM eIn encBool (fun p => p.2.isSome) := PolyTM.comp hAct (PolyTM.isSome eInner)
  have hInner : PolyTM eIn eInner (fun p => p.2.getD (none, none)) :=
    PolyTM.comp hAct (PolyTM.optionGetD eInner (none, none))
  have hOpt1 : PolyTM eIn (encOption (encCat encURowTerm encBool)) (fun p => (p.2.getD (none, none)).1) :=
    PolyTM.comp hInner (PolyTM.fst_cat sInner1)
  have hOpt2 : PolyTM eIn (encOption encUProdItem) (fun p => (p.2.getD (none, none)).2) :=
    PolyTM.comp hInner (PolyTM.snd_cat sInner1)
  -- Case 1: act = none (checkpoint)
  have hBrNone : PolyTM eIn encUCompState (fun p => ((p.1.2.1.1, none :: p.1.2.1.2), p.1.2.2)) :=
    PolyTM.concat
      (PolyTM.concat hC (PolyTM.comp₂ (PolyTM.const eIn encUCompiledItem none) hItems (PolyTM.listCons encUCompiledItem)))
      hCur
  -- Case 2: act = some (some (spec, neg), _)
  have hOpt1Some : PolyTM eIn encBool (fun p => (p.2.getD (none, none)).1.isSome) :=
    PolyTM.comp hOpt1 (PolyTM.isSome (encCat encURowTerm encBool))
  have hSpecNeg : PolyTM eIn (encCat encURowTerm encBool) (fun p => (p.2.getD (none, none)).1.getD (([], []), false)) :=
    PolyTM.comp hOpt1 (PolyTM.optionGetD (encCat encURowTerm encBool) (([], []), false))
  have hSpec : PolyTM eIn encURowTerm (fun p => ((p.2.getD (none, none)).1.getD (([], []), false)).1) :=
    PolyTM.comp hSpecNeg (PolyTM.fst_cat splitEncURowTerm)
  have hSpecCoeff : PolyTM eIn (encList encNat) (fun p => ((p.2.getD (none, none)).1.getD (([], []), false)).1.1) :=
    PolyTM.comp hSpec (PolyTM.fst_cat (splitEncList splitEncNat))
  have hNeg : PolyTM eIn encBool (fun p => ((p.2.getD (none, none)).1.getD (([], []), false)).2) :=
    PolyTM.comp hSpecNeg (PolyTM.snd_cat splitEncURowTerm)
  have hr1 : PolyTM eIn (encProd encUCirc (encList encNat))
      (fun p => uSignExtend p.1.2.1.1 p.1.1 ((p.2.getD (none, none)).1.getD (([], []), false)).1.1) :=
    PolyTM.comp (PolyTM.pair hC (PolyTM.pair hL hSpecCoeff)) uSignExtend_polyTM
  have hr2 : PolyTM eIn (encProd encUCirc (encList encNat))
      (fun p =>
        let r1 := uSignExtend p.1.2.1.1 p.1.1 ((p.2.getD (none, none)).1.getD (([], []), false)).1.1
        if ((p.2.getD (none, none)).1.getD (([], []), false)).2 then r1 else uNeg r1.1 r1.2) :=
    PolyTM.ite hNeg hr1 (PolyTM.comp hr1 uNeg_polyTM)
  have hr3 : PolyTM eIn (encProd encUCirc (encList encNat))
      (fun p =>
        let r1 := uSignExtend p.1.2.1.1 p.1.1 ((p.2.getD (none, none)).1.getD (([], []), false)).1.1
        let r2 := if ((p.2.getD (none, none)).1.getD (([], []), false)).2 then r1 else uNeg r1.1 r1.2
        uConstNat r2.1 p.1.1 0) :=
    PolyTM.comp (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair hL (PolyTM.const eIn encNat 0))) uConstNat_polyTM
  have hBrStart : PolyTM eIn encUCompState (fun p =>
      let sn := (p.2.getD (none, none)).1.getD (([], []), false)
      let r1 := uSignExtend p.1.2.1.1 p.1.1 sn.1.1
      let r2 := if sn.2 then r1 else uNeg r1.1 r1.2
      let r3 := uConstNat r2.1 p.1.1 0
      ((r3.1, p.1.2.1.2), (sn.1, r2.2, r3.2))) :=
    PolyTM.concat (PolyTM.concat (PolyTM.fst_of hr3) hItems)
      (PolyTM.concat hSpec (PolyTM.concat (PolyTM.snd_of hr2) (PolyTM.snd_of hr3)))
  -- Case 3: act = some (none, some pi)
  have hOpt2Some : PolyTM eIn encBool (fun p => (p.2.getD (none, none)).2.isSome) :=
    PolyTM.comp hOpt2 (PolyTM.isSome encUProdItem)
  have hPi : PolyTM eIn encUProdItem (fun p => (p.2.getD (none, none)).2.getD (((0, 0), 0), 0)) :=
    PolyTM.comp hOpt2 (PolyTM.optionGetD encUProdItem (((0, 0), 0), 0))
  have hProd : PolyTM eIn (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (fun p => uTermProdStep (p.1.2.1.1, p.1.2.2.2.1, p.1.2.2.2.2) ((p.2.getD (none, none)).2.getD (((0, 0), 0), 0))) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hC (PolyTM.pair hCurRe hCurIm)) hPi) uTermProdStep_polyTM
  have hBrProd : PolyTM eIn encUCompState (fun p =>
      let r := uTermProdStep (p.1.2.1.1, p.1.2.2.2.1, p.1.2.2.2.2) ((p.2.getD (none, none)).2.getD (((0, 0), 0), 0))
      ((r.1, p.1.2.1.2), (p.1.2.2.1, r.2.1, r.2.2))) :=
    PolyTM.concat (PolyTM.concat (PolyTM.fst_of hProd) hItems)
      (PolyTM.concat hCurSpec (PolyTM.concat (PolyTM.fst_of (PolyTM.snd_of hProd)) (PolyTM.snd_of (PolyTM.snd_of hProd))))
  -- Case 4: act = some (none, none) (finish term)
  have hBrFinish : PolyTM eIn encUCompState (fun p => ((p.1.2.1.1, some p.1.2.2 :: p.1.2.1.2), p.1.2.2)) :=
    PolyTM.concat
      (PolyTM.concat hC (PolyTM.comp₂ (PolyTM.comp hCur (PolyTM.some eCur)) hItems (PolyTM.listCons encUCompiledItem)))
      hCur
  have hAll := PolyTM.ite hActSome (PolyTM.ite hOpt1Some hBrStart (PolyTM.ite hOpt2Some hBrProd hBrFinish)) hBrNone
  refine PolyTM.of_eq (fun p => ?_) hAll
  rcases p with ⟨⟨L, st⟩, act⟩
  rcases act with _ | ⟨o1, o2⟩
  · rfl
  · rcases o1 with _ | ⟨spec, neg⟩
    · rcases o2 with _ | pi <;> rfl
    · rfl

lemma uCompStep_foldl_eq (S : WeakRowSystem) (M : ℕ) (C : BoolCircuit)
    (items : List (SchedItem S)) (acc : List UCompiledItem) (cur : URowTerm × List ℕ × List ℕ) :
    let adjF := List.ofFn fun e : Fin S.m => (adjHat S M e, adjQ S M e)
    let res := ((items.map uSchedItemOf).flatMap (uSchedActOfItem adjF)).foldl
      (uCompStep (bitWidth S M)) ((uCircOfBoolCircuit C, acc), cur)
    res.1 = (uCircOfBoolCircuit (compileSchedCircuit S M C items).1,
      ((compileSchedCircuit S M C items).2.map uCompiledItemOf).reverse ++ acc) := by
  intro adjF
  induction items generalizing C acc cur with
  | nil => simp [compileSchedCircuit]
  | cons it rest ih =>
    cases it with
    | checkpoint j =>
      simp only [List.map_cons, uSchedItemOf, List.flatMap_cons, uSchedActOfItem,
        List.singleton_append, List.foldl_cons, uCompStep, compileSchedCircuit]
      rw [ih C (none :: acc) cur]
      simp [uCompiledItemOf]
    | term spec neg =>
      simp only [List.map_cons, uSchedItemOf, List.flatMap_cons, uSchedActOfItem,
        List.append_assoc, List.singleton_append, List.foldl_cons, List.foldl_append,
        compileSchedCircuit]
      -- Step 1: start term
      have hWL : S.coeffWidth ≤ bitWidth S M := by unfold bitWidth; omega
      have hstart : uCompStep (bitWidth S M) ((uCircOfBoolCircuit C, acc), cur)
          (some (some (uRowTermOf spec, neg), none)) =
          let r1 := cbSignExtend C S.coeffWidth (bitWidth S M) (fun b => (spec.coeffWires b).1)
          let r2 := if neg then r1 else cbNeg r1.1 (bitWidth S M) r1.2
          let r3 := cbConstNat r2.1 (bitWidth S M) 0
          ((uCircOfBoolCircuit r3.1, acc), (uRowTermOf spec, List.ofFn r2.2, List.ofFn r3.2)) := by
        unfold uCompStep uRowTermOf
        dsimp only
        rw [uSignExtend_eq C hWL (fun b => (spec.coeffWires b).1)]
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, uNeg_eq, uConstNat_eq]
        · simp only [↓reduceIte, uConstNat_eq]
      rw [hstart]
      dsimp only
      -- Step 2: product loop
      set r1 := cbSignExtend C S.coeffWidth (bitWidth S M) (fun b => (spec.coeffWires b).1)
      set r2 := if neg then r1 else cbNeg r1.1 (bitWidth S M) r1.2
      set r3 := cbConstNat r2.1 (bitWidth S M) 0
      have hitems_eq : (adjF.zipIdx.map fun p => (p.1, (uRowTermOf spec).2.getD p.2 0)) =
          List.ofFn fun e : Fin S.m => ((adjHat S M e, adjQ S M e), (spec.alphaWires e).1) := by
        apply List.ext_getElem
        · simp [adjF]
        · intro i h1 h2
          simp only [List.length_map, List.length_zipIdx, List.length_ofFn, adjF] at h1
          simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, adjF, uRowTermOf,
            zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1, ↓reduceDIte, Option.getD_some]
      have hloop : ∀ (pis : List UProdItem) (s : UCirc × List ℕ × List ℕ) (ac : List UCompiledItem) (sp : URowTerm),
          (pis.map fun pi => (some (none, some pi) : USchedAct)).foldl (uCompStep (bitWidth S M)) ((s.1, ac), (sp, s.2.1, s.2.2)) =
          let r := pis.foldl uTermProdStep s
          ((r.1, ac), (sp, r.2.1, r.2.2)) := by
        intro pis
        induction pis with
        | nil => intro s ac sp; rfl
        | cons pi rest ihp =>
          intro s ac sp
          simp only [List.map_cons, List.foldl_cons, uCompStep]
          exact ihp (uTermProdStep s pi) ac sp
      have hmap_rew : (adjF.zipIdx.map fun p => (some (none, some (p.1, (uRowTermOf spec).2.getD p.2 0)) : USchedAct)) =
          (adjF.zipIdx.map fun p => (p.1, (uRowTermOf spec).2.getD p.2 0)).map (fun pi => some (none, some pi)) := by
        simp [List.map_map]
      have hofFn : (List.ofFn fun e : Fin S.m => ((adjHat S M e, adjQ S M e), (spec.alphaWires e).1)) =
          ((List.finRange S.m).take S.m).map (fun e => ((adjHat S M e, adjQ S M e), (spec.alphaWires e).1)) := by
        rw [List.take_of_length_le (by simp), List.ofFn_eq_map]
      rw [hmap_rew, hitems_eq, hloop (s := (uCircOfBoolCircuit r3.1, List.ofFn r2.2, List.ofFn r3.2)),
        hofFn, uTermProdLoop_eq r3.1 (bitWidth S M) (adjHat S M) (adjQ S M)
          (fun e => (spec.alphaWires e).1) r2.2 r3.2 S.m le_rfl]
      -- Step 3: finish term + rest
      simp only [uCompStep]
      rw [ih]
      simp only [cbTermN, uCompiledItemOf, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      rfl

lemma uMulConstNat_gates_ge (c : UCirc) (x : List ℕ) (n : ℕ) :
    (uMulConstNat c x n).1.1 = c.1 ∧ c.2.1 ≤ (uMulConstNat c x n).1.2.1 := by
  unfold uMulConstNat; split_ifs
  · have h := uConstNat_enc_le c x.length 0; exact ⟨h.1, by omega⟩
  · suffices ∀ (bs : List Bool) (s : UCirc × List ℕ),
        (bs.foldl (uMulConstNatStep x) s).1.1 = s.1.1 ∧ s.1.2.1 ≤ (bs.foldl (uMulConstNatStep x) s).1.2.1
      from this _ (c, x)
    intro bs; induction bs with
    | nil => intro s; exact ⟨rfl, le_rfl⟩
    | cons b t ih =>
      intro s
      simp only [List.foldl_cons]
      have hs : (uMulConstNatStep x s b).1.1 = s.1.1 ∧ s.1.2.1 ≤ (uMulConstNatStep x s b).1.2.1 := by
        unfold uMulConstNatStep; dsimp only
        have h1 := uAdd_enc_le s.1 s.2 s.2
        split_ifs
        · have h2 := uAdd_enc_le (uAdd s.1 s.2 s.2).1 (uAdd s.1 s.2 s.2).2 x
          exact ⟨by omega, by omega⟩
        · exact ⟨h1.1, by omega⟩
      have hih := ih (uMulConstNatStep x s b)
      exact ⟨hih.1.trans hs.1, le_trans hs.2 hih.2⟩

lemma uMulConstInt_gates_ge (c : UCirc) (x : List ℕ) (z : ℤ) :
    (uMulConstInt c x z).1.1 = c.1 ∧ c.2.1 ≤ (uMulConstInt c x z).1.2.1 := by
  unfold uMulConstInt; dsimp only
  have h1 := uMulConstNat_gates_ge c x z.natAbs
  split_ifs
  · have h2 := uNeg_enc_le (uMulConstNat c x z.natAbs).1 (uMulConstNat c x z.natAbs).2
    exact ⟨by omega, by omega⟩
  · exact h1

lemma uMulGaussConst_gates_ge (c : UCirc) (xr xi : List ℕ) (a b : ℤ) :
    (uMulGaussConst c xr xi a b).1.1 = c.1 ∧ c.2.1 ≤ (uMulGaussConst c xr xi a b).1.2.1 := by
  unfold uMulGaussConst; dsimp only
  generalize hr1 : uMulConstInt c xr a = r1
  generalize hr2 : uMulConstInt r1.1 xi b = r2
  generalize hr3 : uSub r2.1 r1.2 r2.2 = r3
  generalize hr4 : uMulConstInt r3.1 xr b = r4
  generalize hr5 : uMulConstInt r4.1 xi a = r5
  generalize hr6 : uAdd r5.1 r4.2 r5.2 = r6
  have h1 := hr1 ▸ uMulConstInt_gates_ge c xr a
  have h2 := hr2 ▸ uMulConstInt_gates_ge r1.1 xi b
  have h3a := uNeg_enc_le r2.1 r2.2
  have h3b := uAdd_enc_le (uNeg r2.1 r2.2).1 r1.2 (uNeg r2.1 r2.2).2
  have h3 : r3.1.1 = r2.1.1 ∧ r2.1.2.1 ≤ r3.1.2.1 := by
    rw [← hr3]; unfold uSub; dsimp only; exact ⟨by omega, by omega⟩
  have h4 := hr4 ▸ uMulConstInt_gates_ge r3.1 xr b
  have h5 := hr5 ▸ uMulConstInt_gates_ge r4.1 xi a
  have h6 := hr6 ▸ uAdd_enc_le r5.1 r4.2 r5.2
  exact ⟨by omega, by omega⟩

lemma uCompStep_mono (L : ℕ) (st : UCompState) (act : USchedAct) :
    (uCompStep L st act).1.1.1 = st.1.1.1 ∧ st.1.1.2.1 ≤ (uCompStep L st act).1.1.2.1 := by
  unfold uCompStep
  rcases act with _ | ⟨o1, o2⟩
  · exact ⟨rfl, le_rfl⟩
  · rcases o1 with _ | ⟨spec, neg⟩
    · rcases o2 with _ | pi
      · exact ⟨rfl, le_rfl⟩
      · dsimp only [uTermProdStep]
        have h1 := uMulGaussConst_gates_ge st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)
        have h2 := uMulGaussConst_gates_ge (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
          st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0
        have h3 := uMuxVec_enc_le (uMulGaussConst (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
          st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0).1 pi.2
          (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).2.1
          (uMulGaussConst (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
            st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0).2.1
        have h4 := uMuxVec_enc_le (uMuxVec (uMulGaussConst (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
          st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0).1 pi.2
          (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).2.1
          (uMulGaussConst (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
            st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0).2.1).1 pi.2
          (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).2.2
          (uMulGaussConst (uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)).1
            st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0).2.2
        exact ⟨by omega, by omega⟩
    · dsimp only
      have hse : (uSignExtend st.1.1 L spec.1).1.1 = st.1.1.1 ∧ st.1.1.2.1 ≤ (uSignExtend st.1.1 L spec.1).1.2.1 := by
        unfold uSignExtend; split_ifs
        · have h := uConstNat_enc_le st.1.1 L 0; exact ⟨h.1, by omega⟩
        · exact ⟨rfl, le_rfl⟩
      set r1 := uSignExtend st.1.1 L spec.1
      have hr2 : (if neg then r1 else uNeg r1.1 r1.2).1.1 = r1.1.1 ∧
          r1.1.2.1 ≤ (if neg then r1 else uNeg r1.1 r1.2).1.2.1 := by
        split_ifs
        · exact ⟨rfl, le_rfl⟩
        · have h := uNeg_enc_le r1.1 r1.2; exact ⟨h.1, by omega⟩
      have hr3 := uConstNat_enc_le (if neg then r1 else uNeg r1.1 r1.2).1 L 0
      exact ⟨by omega, by omega⟩

lemma uCompStep_foldl_mono (L : ℕ) (acts : List USchedAct) (st : UCompState) :
    (acts.foldl (uCompStep L) st).1.1.1 = st.1.1.1 ∧
    st.1.1.2.1 ≤ (acts.foldl (uCompStep L) st).1.1.2.1 := by
  induction acts generalizing st with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have h1 := uCompStep_mono L st a
    have h2 := ih (uCompStep L st a)
    exact ⟨h2.1.trans h1.1, le_trans h1.2 h2.2⟩

/-- Invariant for `uCompStep` bounding intermediate state encodings. -/
def uCompInv (L maxSpecLen : ℕ) (st : UCompState) : Prop :=
  uCircWF st.1.1 ∧
  st.2.2.1.length ≤ L ∧
  st.2.2.2.length = st.2.2.1.length ∧
  (∀ w ∈ st.2.2.1, w < uNumWires st.1.1) ∧
  (∀ w ∈ st.2.2.2, w < uNumWires st.1.1) ∧
  (encURowTerm st.2.1).length ≤ maxSpecLen ∧
  (∀ it ∈ st.1.2, match it with
    | none => True
    | some (sp, reW, imW) =>
      (encURowTerm sp).length ≤ maxSpecLen ∧
      reW.length ≤ L ∧ imW.length ≤ L ∧
      (∀ w ∈ reW, w < uNumWires st.1.1) ∧
      (∀ w ∈ imW, w < uNumWires st.1.1))

lemma uCompStep_preserves_inv (L maxSpecLen : ℕ) (st : UCompState) (act : USchedAct)
    (hinv : uCompInv L maxSpecLen st)
    (hact : match act with
      | some (some (sp, _), _) =>
        sp.1.length ≤ L ∧ (encURowTerm sp).length ≤ maxSpecLen ∧ ∀ w ∈ sp.1, w < uNumWires st.1.1
      | _ => True) :
    uCompInv L maxSpecLen (uCompStep L st act) := by
  rcases hinv with ⟨hwf, hlen1, hlen2, hw1, hw2, hsp, hitems⟩
  have hmono_items : ∀ (c' : UCirc), uNumWires st.1.1 ≤ uNumWires c' →
      ∀ it ∈ st.1.2, match it with
        | none => True
        | some (sp, reW, imW) =>
          (encURowTerm sp).length ≤ maxSpecLen ∧
          reW.length ≤ L ∧ imW.length ≤ L ∧
          (∀ w ∈ reW, w < uNumWires c') ∧ (∀ w ∈ imW, w < uNumWires c') := by
    intro c' hc' it hit
    have h := hitems it hit
    rcases it with _ | ⟨sp, reW, imW⟩
    · trivial
    · exact ⟨h.1, h.2.1, h.2.2.1, fun w hw => lt_of_lt_of_le (h.2.2.2.1 w hw) hc',
        fun w hw => lt_of_lt_of_le (h.2.2.2.2 w hw) hc'⟩
  rcases act with _ | ⟨o1, o2⟩
  · refine ⟨hwf, hlen1, hlen2, hw1, hw2, hsp, fun it hit => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit'
    · trivial
    · exact hitems it hit'
  · rcases o1 with _ | ⟨spec, neg⟩
    · rcases o2 with _ | pi
      · refine ⟨hwf, hlen1, hlen2, hw1, hw2, hsp, fun it hit => ?_⟩
        rcases List.mem_cons.mp hit with rfl | hit'
        · exact ⟨hsp, hlen1, by rw [hlen2]; exact hlen1, hw1, hw2⟩
        · exact hitems it hit'
      · unfold uCompStep uTermProdStep; dsimp only
        generalize hr1 : uMulGaussConst st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2) = r1
        generalize hr0 : uMulGaussConst r1.1 st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0 = r0
        generalize hrmR : uMuxVec r0.1 pi.2 r1.2.1 r0.2.1 = rmR
        generalize hrmI : uMuxVec rmR.1 pi.2 r1.2.2 r0.2.2 = rmI
        have hwf1 : uCircWF r1.1 := hr1 ▸ uCircWF_uMulGaussConst _ _ _ _ _ hwf
        have hwf0 : uCircWF r0.1 := hr0 ▸ uCircWF_uMulGaussConst _ _ _ _ _ hwf1
        have hwfR : uCircWF rmR.1 := hrmR ▸ uCircWF_uMuxVec _ _ _ _ hwf0
        have hwfI : uCircWF rmI.1 := hrmI ▸ uCircWF_uMuxVec _ _ _ _ hwfR
        have hge1 := hr1 ▸ uMulGaussConst_gates_ge st.1.1 st.2.2.1 st.2.2.2 pi.1.1.1 (-pi.1.1.2)
        have hge0 := hr0 ▸ uMulGaussConst_gates_ge r1.1 st.2.2.1 st.2.2.2 (pi.1.2 : ℤ) 0
        have hgl1 := hr1 ▸ uMulGaussConst_gates_le st.1.1 st.2.2.1 st.2.2.2 hlen2 pi.1.1.1 (-pi.1.1.2)
        have hgl0 := hr0 ▸ uMulGaussConst_gates_le r1.1 st.2.2.1 st.2.2.2 hlen2 (pi.1.2 : ℤ) 0
        have hmR := hrmR ▸ uMuxVec_enc_le r0.1 pi.2 r1.2.1 r0.2.1
        have hmI := hrmI ▸ uMuxVec_enc_le rmR.1 pi.2 r1.2.2 r0.2.2
        have hnw_le : uNumWires st.1.1 ≤ uNumWires rmI.1 := by unfold uNumWires; omega
        have hnwR_le : uNumWires rmR.1 ≤ uNumWires rmI.1 := by unfold uNumWires; omega
        refine ⟨hwfI, ?_, ?_, ?_, ?_, hsp, hmono_items rmI.1 hnw_le⟩
        · dsimp only; omega
        · dsimp only; omega
        · intro w hw
          dsimp only at hw ⊢
          have := hmR.2.2.2.1 w hw
          unfold uNumWires at this hnwR_le ⊢; omega
        · intro w hw
          dsimp only at hw ⊢
          have := hmI.2.2.2.1 w hw
          unfold uNumWires at this ⊢; omega
    · rcases hact with ⟨hspLen, hspEnc, hspW⟩
      unfold uCompStep; dsimp only
      generalize hr1 : uSignExtend st.1.1 L spec.1 = r1
      have hwf1 : uCircWF r1.1 := hr1 ▸ uCircWF_uSignExtend _ _ _ hwf
      have hr1_spec : r1.1.1 = st.1.1.1 ∧ st.1.1.2.1 ≤ r1.1.2.1 ∧ r1.2.length = L ∧
          ∀ w ∈ r1.2, w < uNumWires r1.1 := by
        rw [← hr1]; unfold uSignExtend; split_ifs with h
        · have hc := uConstNat_enc_le st.1.1 L 0
          refine ⟨hc.1, by omega, hc.2.2.1, fun w hw => ?_⟩
          have := hc.2.2.2.1 w hw; unfold uNumWires at this ⊢; omega
        · refine ⟨rfl, le_rfl, ?_, fun w hw => ?_⟩
          · simp; omega
          · rcases List.mem_append.mp hw with hw1 | hw2
            · exact hspW w hw1
            · rw [List.mem_replicate] at hw2
              have hne : spec.1 ≠ [] := by intro he; simp [he] at h
              have hlt : spec.1.length - 1 < spec.1.length := by
                cases hsp1 : spec.1 with | nil => exact absurd hsp1 hne | cons _ _ => simp
              rw [hw2.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact hspW _ (List.getElem_mem hlt)
      generalize hr2 : (if neg then r1 else uNeg r1.1 r1.2) = r2
      have hwf2 : uCircWF r2.1 := by
        rw [← hr2]; split_ifs
        · exact hwf1
        · exact uCircWF_uNeg _ _ hwf1
      have hr2_spec : r2.1.1 = r1.1.1 ∧ r1.1.2.1 ≤ r2.1.2.1 ∧ r2.2.length = L ∧
          ∀ w ∈ r2.2, w < uNumWires r2.1 := by
        rw [← hr2]; split_ifs
        · exact ⟨rfl, le_rfl, hr1_spec.2.2.1, hr1_spec.2.2.2⟩
        · have hn := uNeg_enc_le r1.1 r1.2
          refine ⟨hn.1, by omega, by omega, fun w hw => ?_⟩
          have := hn.2.2.2.1 w hw; unfold uNumWires at this ⊢; omega
      generalize hr3 : uConstNat r2.1 L 0 = r3
      have hwf3 : uCircWF r3.1 := hr3 ▸ uCircWF_uConstNat _ _ _ hwf2
      have hc3 := hr3 ▸ uConstNat_enc_le r2.1 L 0
      have hnw_le : uNumWires st.1.1 ≤ uNumWires r3.1 := by unfold uNumWires; omega
      have hnw2_le : uNumWires r2.1 ≤ uNumWires r3.1 := by unfold uNumWires; omega
      refine ⟨hwf3, ?_, ?_, fun w hw => lt_of_lt_of_le (hr2_spec.2.2.2 w hw) hnw2_le,
        fun w hw => ?_, hspEnc, hmono_items r3.1 hnw_le⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; have := hc3.2.2.2.1 w hw; unfold uNumWires at this ⊢; omega

lemma uCompState_enc_le (L maxSpecLen N_w N_items : ℕ) (st : UCompState)
    (hinv : uCompInv L maxSpecLen st)
    (hNw : uNumWires st.1.1 ≤ N_w) (hNi : st.1.2.length ≤ N_items) :
    (encUCompState st).length ≤
      (4 * (N_w + 1) + 4 * (N_w + 1) + N_w * (4 * (N_w + 1) + 5) + 10) +
      (N_items * (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1) + 2) + 1) +
      (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1)) := by
  rcases hinv with ⟨hwf, hlen1, hlen2, hw1, hw2, hsp, hitems⟩
  have hbl : ∀ n, natBitLen n ≤ n + 1 := fun n => by
    unfold natBitLen; have := Nat.log_le_self 2 n; omega
  have hlen_top : (encUCompState st).length =
      (encUCirc st.1.1).length + (encList encUCompiledItem st.1.2).length +
      ((encURowTerm st.2.1).length + ((encList encNat st.2.2.1).length + (encList encNat st.2.2.2).length)) := by
    simp only [encUCompState, encCat, List.length_append]
  rw [hlen_top]
  have hc : (encUCirc st.1.1).length ≤ 4 * (N_w + 1) + 4 * (N_w + 1) + N_w * (4 * (N_w + 1) + 5) + 10 := by
    have h1 := encUCirc_of_uCircWF st.1.1 hwf
    have hbl1 : natBitLen st.1.1.1 ≤ N_w + 1 :=
      le_trans (hbl _) (by unfold uNumWires at hNw; omega)
    have hbl2 : natBitLen st.1.1.2.1 ≤ N_w + 1 :=
      le_trans (hbl _) (by unfold uNumWires at hNw; omega)
    have hbl3 : natBitLen (uNumWires st.1.1) ≤ N_w + 1 :=
      le_trans (hbl _) (by omega)
    have hg : st.1.1.2.1 ≤ N_w := by unfold uNumWires at hNw; omega
    have hmul : st.1.1.2.1 * (4 * natBitLen (uNumWires st.1.1) + 5) ≤ N_w * (4 * (N_w + 1) + 5) :=
      Nat.mul_le_mul hg (by omega)
    omega
  have hwl : ∀ (ws : List ℕ), ws.length ≤ L → (∀ w ∈ ws, w < uNumWires st.1.1) →
      (encList encNat ws).length ≤ L * (2 * N_w + 4) + 1 := by
    intro ws hwl_len hws
    have h1 := encList_length_le_of_forall encNat ws (2 * N_w + 3) (fun w hw => by
      have hlt := hws w hw
      have hle := encNat_length_le_linear w
      omega)
    have h2 : ws.length * (2 * N_w + 3 + 1) ≤ L * (2 * N_w + 4) := Nat.mul_le_mul hwl_len (by omega)
    omega
  have hit : (encList encUCompiledItem st.1.2).length ≤
      N_items * (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1) + 2) + 1 := by
    have h1 := encList_length_le_of_forall encUCompiledItem st.1.2
      (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1) + 1) (fun it hit => by
        have h := hitems it hit
        rcases it with _ | ⟨sp, reW, imW⟩
        · simp only [encUCompiledItem, encOption, List.length_singleton]; omega
        · have hlen_it : (encUCompiledItem (some (sp, reW, imW))).length =
              1 + (encURowTerm sp).length + (encList encNat reW).length + (encList encNat imW).length := by
            simp only [encUCompiledItem, encOption, encCat, List.length_cons, List.length_append]
            omega
          rw [hlen_it]
          have hre := hwl reW h.2.1 h.2.2.2.1
          have him := hwl imW h.2.2.1 h.2.2.2.2
          omega)
    have h2 : st.1.2.length * (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1) + 1 + 1) ≤
        N_items * (maxSpecLen + 2 * (L * (2 * N_w + 4) + 1) + 2) :=
      Nat.mul_le_mul hNi (by omega)
    omega
  have hre0 := hwl st.2.2.1 hlen1 hw1
  have him0 := hwl st.2.2.2 (by omega) hw2
  omega

lemma wrs_schedActions_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encUSchedAct)
      (fun x => (uFullSched x.1).flatMap
        (uSchedActOfItem (List.ofFn fun e : Fin x.1.m => (adjHat x.1 (chooseM x.1) e, adjQ x.1 (chooseM x.1) e)))) := by
  let eF := encCat (encCat encInt encInt) encNat
  let sF : HasPolySplitter eF := (splitEncInt.append splitEncInt).append splitEncNat
  let eEnv := encList eF
  let eStepIn := encProd eEnv encUSchedItem
  have hAdjF : PolyTM eStepIn eEnv (fun p => p.1) := PolyTM.fst
  have hIt : PolyTM eStepIn encUSchedItem (fun p => p.2) := PolyTM.snd
  have hSome : PolyTM eStepIn encBool (fun p => p.2.isSome) :=
    PolyTM.comp hIt (PolyTM.isSome (encCat encURowTerm encBool))
  have hSN : PolyTM eStepIn (encCat encURowTerm encBool) (fun p => p.2.getD (([], []), false)) :=
    PolyTM.comp hIt (PolyTM.optionGetD (encCat encURowTerm encBool) (([], []), false))
  have hSpec : PolyTM eStepIn encURowTerm (fun p => (p.2.getD (([], []), false)).1) :=
    PolyTM.comp hSN (PolyTM.fst_cat splitEncURowTerm)
  have hAlphas : PolyTM eStepIn (encList encNat) (fun p => (p.2.getD (([], []), false)).1.2) :=
    PolyTM.comp hSpec (PolyTM.snd_cat (splitEncList splitEncNat))
  have hStart : PolyTM eStepIn (encList encUSchedAct)
      (fun p => [some (some (p.2.getD (([], []), false)), none)]) :=
    PolyTM.comp₂
      (PolyTM.comp
        (PolyTM.concat (PolyTM.comp hSN (PolyTM.some (encCat encURowTerm encBool)))
          (PolyTM.const eStepIn (encOption encUProdItem) none))
        (PolyTM.some (encCat (encOption (encCat encURowTerm encBool)) (encOption encUProdItem))))
      (PolyTM.const eStepIn (encList encUSchedAct) [])
      (PolyTM.listCons encUSchedAct)
  have hAdjZip : PolyTM eStepIn (encList (encCat eF encNat)) (fun p => p.1.zipIdx) :=
    PolyTM.comp hAdjF (PolyTM.listZipIdx sF)
  have hMapStep : PolyTM (encProd (encList encNat) (encCat eF encNat)) encUSchedAct
      (fun q => some (none, some (q.2.1, q.1.getD q.2.2 0))) := by
    have hf : PolyTM (encProd (encList encNat) (encCat eF encNat)) eF (fun q => q.2.1) :=
      PolyTM.comp PolyTM.snd (PolyTM.fst_cat sF)
    have hi : PolyTM (encProd (encList encNat) (encCat eF encNat)) encNat (fun q => q.2.2) :=
      PolyTM.comp PolyTM.snd (PolyTM.snd_cat sF)
    have hw : PolyTM (encProd (encList encNat) (encCat eF encNat)) encNat (fun q => q.1.getD q.2.2 0) :=
      PolyTM.comp₂ PolyTM.fst hi (PolyTM.listGetD splitEncNat 0)
    exact PolyTM.comp
      (PolyTM.concat
        (PolyTM.const (encProd (encList encNat) (encCat eF encNat)) (encOption (encCat encURowTerm encBool)) none)
        (PolyTM.comp (PolyTM.concat hf hw) (PolyTM.some encUProdItem)))
      (PolyTM.some (encCat (encOption (encCat encURowTerm encBool)) (encOption encUProdItem)))
  have hMid : PolyTM eStepIn (encList encUSchedAct)
      (fun p => p.1.zipIdx.map fun q => some (none, some (q.1, (p.2.getD (([], []), false)).1.2.getD q.2 0))) :=
    PolyTM.comp (PolyTM.pair hAlphas hAdjZip)
      (PolyTM.listMap (f := fun ws q => some (none, some (q.1, ws.getD q.2 0))) (sF.append splitEncNat) hMapStep)
  have hEnd : PolyTM eStepIn (encList encUSchedAct) (fun _ => [some (none, none)]) :=
    PolyTM.const eStepIn (encList encUSchedAct) [some (none, none)]
  have hBrSome : PolyTM eStepIn (encList encUSchedAct)
      (fun p => [some (some (p.2.getD (([], []), false)), none)] ++
        (p.1.zipIdx.map fun q => some (none, some (q.1, (p.2.getD (([], []), false)).1.2.getD q.2 0))) ++
        [some (none, none)]) :=
    PolyTM.comp₂ (PolyTM.comp₂ hStart hMid (PolyTM.listAppend encUSchedAct)) hEnd (PolyTM.listAppend encUSchedAct)
  have hBrNone : PolyTM eStepIn (encList encUSchedAct) (fun _ => [none]) :=
    PolyTM.const eStepIn (encList encUSchedAct) [none]
  have hStep : PolyTM eStepIn (encList encUSchedAct) (fun p => uSchedActOfItem p.1 p.2) := by
    refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hSome hBrSome hBrNone)
    rcases p with ⟨adjF, it⟩
    rcases it with _ | ⟨spec, neg⟩ <;> rfl
  have hfm := PolyTM.listFlatMap (ea := eEnv) (encA := encUSchedItem)
    (f := fun adjF it => uSchedActOfItem adjF it) splitEncUSchedItem hStep
  have h := PolyTM.comp (PolyTM.pair (wrs_adjFactors_polyTM P) (wrs_fullSched_polyTM P)) hfm
  exact PolyTM.of_eq (fun _ => rfl) h

lemma compileWeakRowSystem_n_eq (S : WeakRowSystem) :
    (compileWeakRowSystem S).n =
      circuitCodeAuxCount (compileSchedCircuit S (chooseM S) S.circuit (fullSched S)).1 +
      (buildOrigLevels S (chooseM S) 1 (compileSchedCircuit S (chooseM S) S.circuit (fullSched S)).1.numWires
        (compileSchedCircuit S (chooseM S) S.circuit (fullSched S)).2).length := rfl

private noncomputable def wrsPolyM0 (P : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (2 * 10 ^ 12) * (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11) ^ 7 + Polynomial.X + Polynomial.C 100

private lemma wrs_M0_bound (P : Polynomial ℕ) (x : BoundedWRS P) :
    (compileWeakRowSystem x.1).n + chooseK x.1 + (encBoundedWRS P x).length + 100 ≤
      (wrsPolyM0 P).eval (encBoundedWRS P x).length := by
  have h1 := compileWeakRowSystem_n_le x.1
  have hK := chooseK_le x.1
  have h3 := wrs_bitSize_le P x
  have hpow : (Sized.bitSize x.1 + 1) ^ 7 ≤
      (P.eval (encBoundedWRS P x).length + 10 * (encBoundedWRS P x).length + 11) ^ 7 := by
    apply Nat.pow_le_pow_left
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3
    omega
  have hK_le : chooseK x.1 ≤ 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 := by
    have h1a : Sized.bitSize x.1 + 1 ≤ (Sized.bitSize x.1 + 1) ^ 7 := Nat.le_self_pow (by norm_num) _
    calc chooseK x.1 ≤ 550 * (Sized.bitSize x.1 + 1) := hK
      _ ≤ 10 ^ 12 * (Sized.bitSize x.1 + 1) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 := Nat.mul_le_mul_left _ h1a
  have hsum : (compileWeakRowSystem x.1).n + chooseK x.1 ≤ 2 * 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 := by
    have := Nat.add_le_add h1 hK_le
    rwa [show 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 + 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 =
      2 * 10 ^ 12 * (Sized.bitSize x.1 + 1) ^ 7 by ring] at this
  have hQ : (wrsPolyM0 P).eval (encBoundedWRS P x).length =
      2 * 10 ^ 12 * (P.eval (encBoundedWRS P x).length + 10 * (encBoundedWRS P x).length + 11) ^ 7 +
        (encBoundedWRS P x).length + 100 := by
    simp [wrsPolyM0]
  rw [hQ]
  exact Nat.add_le_add_right (Nat.add_le_add_right (le_trans hsum (Nat.mul_le_mul_left (2 * 10 ^ 12) hpow)) _) 100

private lemma wrs_compileSchedCircuit_bound_at (S : WeakRowSystem) (M : ℕ) (hM : 4 ≤ M) (k : ℕ) :
    let L := bitWidth S M
    let adjF := List.ofFn fun e : Fin S.m => (adjHat S M e, adjQ S M e)
    let acts := (uFullSched S).flatMap (uSchedActOfItem adjF)
    let init : UCompState := ((uCircOfBoolCircuit S.circuit, []), (([], []), [], []))
    let st_k := (acts.take k).foldl (uCompStep L) init
    let N_w := (compileWordAt S M hM).n
    let Xlen := (encodeWeakRowSystem S).length
    (encUCompState st_k).length ≤
      (4 * (N_w + 1) + 4 * (N_w + 1) + N_w * (4 * (N_w + 1) + 5) + 10) +
      (N_w * (Xlen + 2 * (L * (2 * N_w + 4) + 1) + 2) + 1) +
      (Xlen + 2 * (L * (2 * N_w + 4) + 1)) := by
  intro L adjF acts init st_k N_w Xlen
  have hact_all : ∀ act ∈ acts, ∀ (c : UCirc), uNumWires (uCircOfBoolCircuit S.circuit) ≤ uNumWires c →
      match act with
      | some (some (sp, _), _) =>
        sp.1.length ≤ L ∧ (encURowTerm sp).length ≤ Xlen ∧ ∀ w ∈ sp.1, w < uNumWires c
      | _ => True := by
    intro act hact c hc
    simp only [acts, uFullSched, List.mem_flatMap, List.mem_map] at hact
    rcases hact with ⟨_, ⟨it, hit, rfl⟩, hact_it⟩
    cases it with
    | checkpoint j =>
      simp only [uSchedItemOf, uSchedActOfItem, List.mem_singleton] at hact_it
      subst hact_it; trivial
    | term spec neg =>
      simp only [uSchedItemOf, uSchedActOfItem, List.mem_append, List.mem_singleton, List.mem_map] at hact_it
      rcases hact_it with (rfl | ⟨_, _, rfl⟩) | rfl
      · refine ⟨?_, ?_, ?_⟩
        · simp [uRowTermOf, L, bitWidth]; omega
        · have hmem_row : ∃ j : Fin S.k, spec ∈ S.rowTerms j := by
            unfold fullSched at hit
            simp only [List.mem_flatMap, List.mem_finRange, true_and] at hit
            rcases hit with ⟨j, hj⟩
            unfold rowSched at hj
            split_ifs at hj
            · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hj
              rcases hj with (⟨t, ht, heq⟩ | hne) | ⟨t, ht, heq⟩
              · cases heq; exact ⟨j, ht⟩
              · cases hne
              · cases heq; exact ⟨j, ht⟩
            · simp only [List.mem_map] at hj
              rcases hj with ⟨t, ht, heq⟩
              cases heq; exact ⟨j, ht⟩
          rcases hmem_row with ⟨j, hj⟩
          have h1 : (encURowTerm (uRowTermOf spec)).length ≤
              (encList encURowTerm ((S.rowTerms j).map uRowTermOf)).length := by
            have hmem : uRowTermOf spec ∈ (S.rowTerms j).map uRowTermOf := List.mem_map_of_mem hj
            have hle := encList_mem_length_le encURowTerm hmem
            omega
          have h2 : (encList encURowTerm ((S.rowTerms j).map uRowTermOf)).length ≤
              (encList (encList encURowTerm) (List.ofFn fun j' => (S.rowTerms j').map uRowTermOf)).length := by
            have hmem : (S.rowTerms j).map uRowTermOf ∈ List.ofFn (fun j' => (S.rowTerms j').map uRowTermOf) := by
              rw [List.mem_ofFn]; exact ⟨j, rfl⟩
            have hle := encList_mem_length_le (encList encURowTerm) hmem
            omega
          have h3 : (encList (encList encURowTerm) (List.ofFn fun j' => (S.rowTerms j').map uRowTermOf)).length ≤ Xlen := by
            change _ ≤ (encodeWeakRowSystem S).length
            rw [encodeWeakRowSystem_eq_u]
            unfold encUWeakRowSystem uWeakRowSystemOf
            simp only [List.length_append]
            omega
          omega
        · intro w hw
          simp only [uRowTermOf, List.mem_ofFn] at hw
          rcases hw with ⟨b, rfl⟩
          have hlt : (spec.coeffWires b).1 < uNumWires (uCircOfBoolCircuit S.circuit) := by
            simp [uNumWires, uCircOfBoolCircuit, BoolCircuit.numWires, (spec.coeffWires b).2]
          exact lt_of_lt_of_le hlt hc
      · trivial
      · trivial
  have hinv_k : uCompInv L Xlen st_k := by
    have hinit_inv : uCompInv L Xlen init := by
      refine ⟨uCircWF_ofBoolCircuit S.circuit, by simp [init], rfl, by simp [init], by simp [init], ?_, by simp [init]⟩
      have hlen_ge : 2 ≤ Xlen := by
        change 2 ≤ (encodeWeakRowSystem S).length
        rw [encodeWeakRowSystem_eq_u]; unfold encUWeakRowSystem uWeakRowSystemOf; simp only [List.length_append]
        have h1 : 1 ≤ (encNat S.m).length := by unfold encNat; simp
        have h2 : 1 ≤ (encNat S.accWire.1).length := by unfold encNat; simp
        omega
      simpa [init, encURowTerm, encCat, encList] using hlen_ge
    suffices ∀ (pref : List USchedAct), (∀ a ∈ pref, a ∈ acts) →
        uCompInv L Xlen (pref.foldl (uCompStep L) init) ∧
        uNumWires (uCircOfBoolCircuit S.circuit) ≤ uNumWires (pref.foldl (uCompStep L) init).1.1 by
      exact (this (acts.take k) (fun a ha => List.mem_of_mem_take ha)).1
    intro pref hpref
    induction pref using List.reverseRecOn with
    | nil => exact ⟨hinit_inv, le_rfl⟩
    | append_singleton xs a ih =>
      have hxs : ∀ y ∈ xs, y ∈ acts := fun y hy => hpref y (List.mem_append_left _ hy)
      have ha : a ∈ acts := hpref a (List.mem_append_right _ (List.mem_singleton_self a))
      rcases ih hxs with ⟨hinv_xs, hnw_xs⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmono := uCompStep_mono L (xs.foldl (uCompStep L) init) a
      refine ⟨uCompStep_preserves_inv L Xlen _ a hinv_xs (hact_all a ha _ hnw_xs), ?_⟩
      unfold uNumWires at hnw_xs ⊢; omega
  set st_f := acts.foldl (uCompStep L) init
  have hNw_k : uNumWires st_k.1.1 ≤ N_w := by
    have hsplit : acts = acts.take k ++ acts.drop k := (List.take_append_drop k acts).symm
    have hstf : st_f = (acts.drop k).foldl (uCompStep L) st_k := by
      dsimp only [st_f, st_k]; conv_lhs => rw [hsplit]; rw [List.foldl_append]
    have hmono := uCompStep_foldl_mono L (acts.drop k) st_k
    rw [← hstf] at hmono
    have heq := uCompStep_foldl_eq S M S.circuit (fullSched S) [] (([], []), [], [])
    have hf1 : st_f.1.1 = uCircOfBoolCircuit (compileSchedCircuit S M S.circuit (fullSched S)).1 := by
      simpa [st_f, acts, uFullSched, adjF, init, L] using congrArg Prod.fst heq
    have hnw_f : uNumWires st_f.1.1 ≤ N_w := by
      rw [hf1]
      unfold uNumWires uCircOfBoolCircuit N_w compileWordAt circuitCodeAuxCount
      dsimp only
      omega
    unfold uNumWires at hnw_f ⊢; omega
  have hNi_k : st_k.1.2.length ≤ N_w := by
    have hlen_step : ∀ (st : UCompState) (a : USchedAct), st.1.2.length ≤ (uCompStep L st a).1.2.length := by
      intro st a; unfold uCompStep
      rcases a with _ | ⟨o1, o2⟩
      · simp
      · rcases o1 with _ | _
        · rcases o2 with _ | _ <;> simp
        · simp
    have hlen_fold : ∀ (l : List USchedAct) (st : UCompState), st.1.2.length ≤ (l.foldl (uCompStep L) st).1.2.length := by
      intro l; induction l with
      | nil => intro st; exact le_rfl
      | cons a t ih => intro st; simp only [List.foldl_cons]; exact le_trans (hlen_step st a) (ih _)
    have hsplit : acts = acts.take k ++ acts.drop k := (List.take_append_drop k acts).symm
    have hstf : st_f = (acts.drop k).foldl (uCompStep L) st_k := by
      dsimp only [st_f, st_k]; conv_lhs => rw [hsplit]; rw [List.foldl_append]
    have hle_f : st_k.1.2.length ≤ st_f.1.2.length := by rw [hstf]; exact hlen_fold _ _
    have heq := uCompStep_foldl_eq S M S.circuit (fullSched S) [] (([], []), [], [])
    have hf2 : st_f.1.2.length = (fullSched S).length := by
      have := congrArg (fun p => p.2.length) heq
      simpa [st_f, acts, uFullSched, adjF, init, L, compileSchedCircuit_length] using this
    have hfs_le_Nw : (fullSched S).length ≤ N_w := by
      have haux : ∀ (C : BoolCircuit) (items : List (SchedItem S)),
          items.length ≤ (buildOrigLevels S M 1 (compileSchedCircuit S M C items).1.numWires
            (compileSchedCircuit S M C items).2).length := by
        intro C items; induction items generalizing C with
        | nil => simp [compileSchedCircuit, buildOrigLevels]
        | cons it rest ih =>
          cases it with
          | checkpoint _ => simp only [compileSchedCircuit, buildOrigLevels, List.length_cons]; have := ih C; omega
          | term spec neg =>
            simp only [compileSchedCircuit, buildOrigLevels, List.length_append, termBlockLevels_length, List.length_cons]
            have := ih (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1
            have := S.hm; omega
      have h1 := haux S.circuit (fullSched S)
      unfold N_w compileWordAt; dsimp only; omega
    omega
  exact uCompState_enc_le L Xlen N_w N_w st_k hinv_k hNw_k hNi_k

lemma wrs_compileSchedCircuit_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encCat encUCirc (encList encUCompiledItem))
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        (uCircOfBoolCircuit r.1, r.2.map uCompiledItemOf)) := by
  let eW := encBoundedWRS P
  let eRes := encCat encUCirc (encList encUCompiledItem)
  let sRes : HasPolySplitter eRes := splitEncUCirc.append (splitEncList splitEncUCompiledItem)
  have hInit : PolyTM eW encUCompState
      (fun x => ((uCircOfBoolCircuit x.1.circuit, []), (([], []), [], []))) :=
    PolyTM.concat
      (PolyTM.concat (wrs_circ_polyTM P) (PolyTM.const eW (encList encUCompiledItem) []))
      (PolyTM.const eW (encCat encURowTerm (encCat (encList encNat) (encList encNat))) (([], []), [], []))
  let B : Polynomial ℕ := Polynomial.C 60 * (wrsPolyM0 P) ^ 3 + Polynomial.C 30
  have hStepR : PolyTM (encProd encUnary (encProd encUCompState encUSchedAct)) encUCompState
      (fun p => uCompStep p.1 p.2.1 p.2.2) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.fst_of PolyTM.snd)) (PolyTM.snd_of PolyTM.snd))
      uCompStep_polyTM
  have hFold := PolyTM.listFoldl_on (ea := encUnary) (es := encUCompState) (encA := encUSchedAct)
    (eg := eW) splitEncUSchedAct
    (wrs_bitWidth_unary_polyTM P) hInit (wrs_schedActions_polyTM P) hStepR B (fun x k _ => ?_)
  · have h1 := PolyTM.comp' hFold (PolyTM.fst_cat sRes)
    have hC := PolyTM.comp' h1 (PolyTM.fst_cat splitEncUCirc)
    have hItems := PolyTM.comp' (PolyTM.comp' h1 (PolyTM.snd_cat splitEncUCirc)) (PolyTM.listReverse splitEncUCompiledItem)
    have hProj := PolyTM.concat hC hItems
    refine PolyTM.of_eq (fun x => ?_) hProj
    have heq := uCompStep_foldl_eq x.1 (chooseM x.1) x.1.circuit (fullSched x.1) [] (([], []), [], [])
    dsimp only [uFullSched] at heq ⊢
    rw [heq]
    simp
  · have henc := wrs_compileSchedCircuit_bound_at x.1 (chooseM x.1) (chooseM_ge_four x.1) k
    dsimp only at henc
    set N_w := (compileWeakRowSystem x.1).n
    set Xlen := (encBoundedWRS P x).length
    set L := bitWidth x.1 (chooseM x.1)
    set M0 := (wrsPolyM0 P).eval Xlen
    have hL_le : L ≤ N_w := bitWidth_le_compileWeakRowSystem_n x.1
    have hM_ge : N_w + Xlen + 1 ≤ M0 := by
      have h := wrs_M0_bound P x; dsimp only [M0, Xlen, N_w] at *; omega
    have hM0_pos : 1 ≤ M0 := by omega
    have hNw_M : N_w ≤ M0 := by omega
    have hX_M : Xlen ≤ M0 := by omega
    have hL_M : L ≤ M0 := by omega
    have hB_eq : B.eval Xlen = 60 * M0 ^ 3 + 30 := by simp [B, M0]
    change _ ≤ B.eval Xlen
    rw [hB_eq]
    have hsq : M0 ≤ M0 ^ 2 := by nlinarith [pow_two M0]
    have hcu : M0 ^ 2 ≤ M0 ^ 3 := by nlinarith [pow_succ M0 2]
    calc _ ≤ (4 * (N_w + 1) + 4 * (N_w + 1) + N_w * (4 * (N_w + 1) + 5) + 10) +
          (N_w * (Xlen + 2 * (L * (2 * N_w + 4) + 1) + 2) + 1) +
          (Xlen + 2 * (L * (2 * N_w + 4) + 1)) := henc
      _ ≤ (4 * (M0 + 1) + 4 * (M0 + 1) + M0 * (4 * (M0 + 1) + 5) + 10) +
          (M0 * (M0 + 2 * (M0 * (2 * M0 + 4) + 1) + 2) + 1) +
          (M0 + 2 * (M0 * (2 * M0 + 4) + 1)) := by gcongr
      _ ≤ 60 * M0 ^ 3 + 30 := by nlinarith [pow_two M0, pow_succ M0 2]

/-! #### Piece B: `origLevels`, `circuitAffineEqs`, `tau0`, `tau`, and `compileWeakRowSystem_polyTM_of_bound` -/

lemma gRatMk_polyTM : PolyTM (encProd encRat encRat) encGaussianRat (fun p => ⟨p.1, p.2⟩) :=
  PolyTM.comp' (PolyTM.prod_to_cat (ea := encRat) (eb := encRat))
    (PolyTM.reindex (ea := encCat encRat encRat) (eb := encGaussianRat) (f := fun p => ⟨p.1, p.2⟩) (fun _ => rfl))

lemma wrs_Cext_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encUCirc
      (fun x => uCircOfBoolCircuit (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1) := by
  have h := PolyTM.comp' (wrs_compileSchedCircuit_polyTM P) (PolyTM.fst_cat splitEncUCirc)
  exact h

lemma wrs_cItems_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encUCompiledItem)
      (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).2.map uCompiledItemOf) := by
  have h := PolyTM.comp' (wrs_compileSchedCircuit_polyTM P) (PolyTM.snd_cat splitEncUCirc)
  exact h

lemma wrs_nAux_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat
      (fun x => circuitCodeAuxCount (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1) := by
  have hC := wrs_Cext_polyTM P
  have hIn : PolyTM (encBoundedWRS P) encNat
      (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numInputs) :=
    PolyTM.fst_of hC
  have hG : PolyTM (encBoundedWRS P) encNat
      (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numGates) :=
    PolyTM.fst_of (PolyTM.snd_of hC)
  have h := PolyTM.comp₂ hIn (PolyTM.comp' hG PolyTM.natMul2) PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => by unfold circuitCodeAuxCount; omega) h

lemma wrs_n0_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        (buildOrigLevels x.1 (chooseM x.1) 1 r.1.numWires r.2).length) := by
  have hTermLen : PolyTM (encBoundedWRS P) encNat (fun x => 4 * x.1.m + 4 * bitWidth x.1 (chooseM x.1)) :=
    PolyTM.comp₂ (PolyTM.comp' (wrs_m_polyTM P) (PolyTM.natMulConst 4))
      (PolyTM.comp' (wrs_bitWidth_polyTM P) (PolyTM.natMulConst 4)) PolyTM.natAdd
  have hStep : PolyTM (encProd encNat encUCompiledItem) encNat (fun p => if p.2.isSome then p.1 else 1) :=
    PolyTM.ite (PolyTM.comp' PolyTM.snd (PolyTM.isSome (encCat encURowTerm (encCat (encList encNat) (encList encNat)))))
      PolyTM.fst (PolyTM.const (encProd encNat encUCompiledItem) encNat 1)
  have hLens := PolyTM.comp' (PolyTM.pair hTermLen (wrs_cItems_polyTM P))
    (PolyTM.listMap (f := fun tl it => if it.isSome then tl else 1) splitEncUCompiledItem hStep)
  have hSum := PolyTM.comp' hLens PolyTM.listSumNat
  refine PolyTM.of_eq (fun x => ?_) hSum
  dsimp only
  generalize (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).2 = cItems
  generalize (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numWires = nw
  induction cItems with
  | nil => simp [buildOrigLevels]
  | cons it rest ih =>
    cases it with
    | checkpoint _ =>
      simp only [List.map_cons, uCompiledItemOf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, buildOrigLevels, List.length_cons, ih]
      omega
    | term spec _ reW imW =>
      simp only [List.map_cons, uCompiledItemOf, Option.isSome_some, ↓reduceIte, List.sum_cons,
        buildOrigLevels, List.length_append, termBlockLevels_length, ih]

lemma wrs_n_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat (fun x => (compileWeakRowSystem x.1).n) := by
  have h := PolyTM.comp₂ (wrs_nAux_polyTM P) (wrs_n0_polyTM P) PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => rfl) h

lemma wrs_T_off_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat
      (fun x => 2 ^ (bitWidth x.1 (chooseM x.1) + 2) * countTerms (fullSched x.1) *
        (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))) := by
  let Q : Polynomial ℕ :=
    Polynomial.C (10 ^ 12) * (P + Polynomial.C 10 * Polynomial.X + Polynomial.C 11) ^ 7 + Polynomial.C 2
  have hL2 := PolyTM.comp' (wrs_bitWidth_polyTM P) (PolyTM.natAddConst 2)
  have hPow : PolyTM (encBoundedWRS P) encNat (fun x => 2 ^ (bitWidth x.1 (chooseM x.1) + 2)) := by
    refine PolyTM.natPow_on (PolyTM.const (encBoundedWRS P) encNat 2) hL2 Q (fun x => ?_)
    have h1 := bitWidth_le_compileWeakRowSystem_n x.1
    have h2 := compileWeakRowSystem_n_le x.1
    have h3 := wrs_bitSize_le P x
    have hpow : (Sized.bitSize x.1 + 1) ^ 7 ≤
        (P.eval (encBoundedWRS P x).length + 10 * (encBoundedWRS P x).length + 11) ^ 7 := by
      apply Nat.pow_le_pow_left
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h3
      omega
    have hQ : Q.eval (encBoundedWRS P x).length =
        10 ^ 12 * (P.eval (encBoundedWRS P x).length + 10 * (encBoundedWRS P x).length + 11) ^ 7 + 2 := by
      simp [Q]
    rw [hQ]
    exact Nat.add_le_add_right (le_trans h1 (le_trans h2 (Nat.mul_le_mul_left (10 ^ 12) hpow))) 2
  have hLam := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (wrs_n_polyTM P) PolyTM.natMul2) (PolyTM.natAddConst 2))
    (PolyTM.natMulConst (10 ^ 7))
  exact PolyTM.comp₂ (PolyTM.comp₂ hPow (wrs_countTerms_polyTM P) PolyTM.natMul) hLam PolyTM.natMul

private noncomputable def wrsPolyDW (P : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 50 * (wrsPolyM0 P) ^ 2 + Polynomial.C 200 * (wrsPolyM0 P) + Polynomial.C 200

private lemma wrs_digitWeights_bound_at (S : WeakRowSystem) (M : ℕ) (hM : 4 ≤ M)
    (N_w M0 k : ℕ) (hNw_eq : N_w = (compileWordAt S M hM).n)
    (hL_le : bitWidth S M ≤ N_w) (hNw_M0 : N_w + 1 ≤ M0) (hk : k ≤ bitWidth S M) :
    let L := bitWidth S M
    let Q := adjQProd S M
    let T_off : ℕ := 2 ^ (L + 2) * countTerms (fullSched S) * (10 ^ 7 * (2 * N_w + 2))
    let r := (List.range k).foldl (fun (st : ℕ × List ℚ) β =>
      let q := (st.1 : ℚ) / ((Q : ℚ) * (T_off : ℚ))
      let w := if β + 1 < L then q else -q
      (2 * st.1, w :: st.2)) (1, [])
    (encNat r.1).length + (encList encRat r.2).length ≤ 50 * M0 ^ 2 + 200 * M0 + 200 := by
  intro L Q T_off r
  have hStepInv : ∀ (m : ℕ),
      let r0 := (List.range m).foldl (fun (st : ℕ × List ℚ) β =>
        let q := (st.1 : ℚ) / ((Q : ℚ) * (T_off : ℚ))
        let w := if β + 1 < L then q else -q
        (2 * st.1, w :: st.2)) (1, [])
      r0.1 = 2 ^ m ∧
      r0.2.reverse = (List.range m).map (fun β =>
        if β + 1 < L then (2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ))
        else -((2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ)))) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      rw [h1]
      refine ⟨by rw [pow_succ, mul_comm], ?_⟩
      rw [List.reverse_cons, h2, List.map_append, List.map_singleton]
      simp
  rcases hStepInv k with ⟨hpow2_eq, hrev_eq⟩
  have hQ_pos : 0 < Q := adjQProd_pos S M
  have hT_pos : 0 < T_off := by
    have hpow_pos : 0 < 2 ^ (L + 2) := Nat.pos_of_ne_zero (by positivity)
    have hct : 0 < countTerms (fullSched S) := countTerms_fullSched_pos S
    have hlam_pos : 0 < 10 ^ 7 * (2 * N_w + 2) := by omega
    unfold T_off
    exact Nat.mul_pos (Nat.mul_pos hpow_pos hct) hlam_pos
  have hblQ : natBitLen Q ≤ L + 1 := by
    have hQ_lt : Q < 2 ^ (S.m * (Nat.log 2 (2 * factorBound S M) + 2)) := by
      have h1 : ∀ e : Fin S.m, adjQ S M e < 2 ^ (Nat.log 2 (2 * factorBound S M) + 2) := fun e => by
        have hle : adjQ S M e ≤ factorBound S M := (adj_factor_bound S hM e).2.2
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * factorBound S M)
        have hpow : 2 ^ (Nat.log 2 (2 * factorBound S M) + 1) ≤ 2 ^ (Nat.log 2 (2 * factorBound S M) + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      unfold Q adjQProd
      set b := Nat.log 2 (2 * factorBound S M) + 2
      have hprod : ∏ e : Fin S.m, adjQ S M e ≤ ∏ _e : Fin S.m, (2 ^ b - 1) := by
        apply Finset.prod_le_prod'
        intro e _; have := h1 e; omega
      have hlt_pow : (2 ^ b - 1) ^ S.m < (2 ^ b) ^ S.m := by
        apply Nat.pow_lt_pow_left
        · have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
          omega
        · have := S.hm; omega
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      rw [← pow_mul, mul_comm] at hlt_pow
      omega
    have hle : S.m * (Nat.log 2 (2 * factorBound S M) + 2) ≤ L := by
      unfold L bitWidth; omega
    have hQ_lt2 : Q < 2 ^ L := lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by norm_num) hle)
    have hL_pos : 1 ≤ L := by unfold L bitWidth; omega
    have := natBitLen_le_of_lt_two_pow hL_pos hQ_lt2
    omega
  have hblT : natBitLen T_off ≤ 4 * M0 + 40 := by
    have hct_le : countTerms (fullSched S) ≤ N_w := by
      have h1 : countTerms (fullSched S) ≤ (fullSched S).length := by
        generalize fullSched S = sch
        induction sch with
        | nil => simp [countTerms]
        | cons it rest ih => cases it <;> simp [countTerms] <;> omega
      have h2 : (fullSched S).length ≤ N_w := by
        have haux : ∀ (C : BoolCircuit) (sch : List (SchedItem S)),
            sch.length ≤ (buildOrigLevels S M 1 (compileSchedCircuit S M C sch).1.numWires (compileSchedCircuit S M C sch).2).length := by
          intro C sch; induction sch generalizing C with
          | nil => simp [compileSchedCircuit, buildOrigLevels]
          | cons it rest ih =>
            cases it with
            | checkpoint _ => simp only [compileSchedCircuit, buildOrigLevels, List.length_cons]; have := ih C; omega
            | term spec neg =>
              simp only [compileSchedCircuit, buildOrigLevels, List.length_append, termBlockLevels_length, List.length_cons]
              have := ih (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1
              have := S.hm; omega
        have h2a := haux S.circuit (fullSched S)
        have hnw_def : (compileWordAt S M hM).n =
            circuitCodeAuxCount (compileSchedCircuit S M S.circuit (fullSched S)).1 +
            (buildOrigLevels S M 1 (compileSchedCircuit S M S.circuit (fullSched S)).1.numWires
              (compileSchedCircuit S M S.circuit (fullSched S)).2).length := rfl
        omega
      omega
    have hbl_ct : natBitLen (countTerms (fullSched S)) ≤ M0 := by
      unfold natBitLen; have := Nat.log_le_self 2 (countTerms (fullSched S)); omega
    have hbl_lam : natBitLen (10 ^ 7 * (2 * N_w + 2)) ≤ 2 * M0 + 30 := by
      have hlt : 10 ^ 7 * (2 * N_w + 2) < 2 ^ (2 * M0 + 30) := by
        have h10 : 10 ^ 7 < 2 ^ 24 := by norm_num
        have h2n : 2 * N_w + 2 < 2 ^ (2 * M0 + 6) := by
          have hlt2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * N_w + 2)
          have hlog2 := Nat.log_le_self 2 (2 * N_w + 2)
          exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc 10 ^ 7 * (2 * N_w + 2) < 2 ^ 24 * 2 ^ (2 * M0 + 6) := Nat.mul_lt_mul_of_lt_of_lt h10 h2n
          _ = 2 ^ (2 * M0 + 30) := by rw [← Nat.pow_add]; ring_nf
      exact natBitLen_le_of_lt_two_pow (by omega) hlt
    have hlt_T : T_off < 2 ^ (L + 2 + natBitLen (countTerms (fullSched S)) + natBitLen (10 ^ 7 * (2 * N_w + 2))) := by
      have h1 : countTerms (fullSched S) < 2 ^ natBitLen (countTerms (fullSched S)) := by
        unfold natBitLen; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
      have h2 : 10 ^ 7 * (2 * N_w + 2) < 2 ^ natBitLen (10 ^ 7 * (2 * N_w + 2)) := by
        unfold natBitLen; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
      unfold T_off
      calc 2 ^ (L + 2) * countTerms (fullSched S) * (10 ^ 7 * (2 * N_w + 2))
          < 2 ^ (L + 2) * 2 ^ natBitLen (countTerms (fullSched S)) * 2 ^ natBitLen (10 ^ 7 * (2 * N_w + 2)) := by
            apply Nat.mul_lt_mul_of_lt_of_lt
            · exact Nat.mul_lt_mul_of_pos_left h1 (Nat.pos_of_ne_zero (by positivity))
            · exact h2
        _ = 2 ^ (L + 2 + natBitLen (countTerms (fullSched S)) + natBitLen (10 ^ 7 * (2 * N_w + 2))) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
    have hle := natBitLen_le_of_lt_two_pow (by omega) hlt_T
    omega
  have hpow2_enc : (encNat r.1).length ≤ 2 * M0 + 4 := by
    dsimp only [r]; rw [hpow2_eq]
    have h1 := encNat_length_le (2 ^ k)
    rw [natBitLen_two_pow] at h1
    omega
  have hws_enc : (encList encRat r.2).length ≤ k * (16 * M0 + 120) + 1 := by
    dsimp only [r]
    rw [← encList_length_reverse, hrev_eq]
    have h1 := encList_length_le_of_forall encRat
      ((List.range k).map fun β => if β + 1 < L then (2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ))
          else -((2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ)))) (16 * M0 + 119) (fun w hw => by
      rw [List.mem_map] at hw
      rcases hw with ⟨β, hβ, rfl⟩
      rw [List.mem_range] at hβ
      have hdw_eq : (if β + 1 < L then (2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ))
          else -((2 : ℚ) ^ β / ((Q : ℚ) * (T_off : ℚ)))) = digitWeight Q T_off L ⟨β, by omega⟩ := by
        unfold digitWeight; split_ifs <;> ring
      rw [hdw_eq]
      have hbl := digitWeight_bitLen_le Q T_off L hQ_pos hT_pos ⟨β, by omega⟩
      have hrat := encRat_length_le (digitWeight Q T_off L ⟨β, by omega⟩)
      omega)
    rw [List.length_map, List.length_range] at h1
    omega
  have hk_M0 : k ≤ M0 := by omega
  have hmul : k * (16 * M0 + 120) ≤ M0 * (16 * M0 + 120) := Nat.mul_le_mul_right _ hk_M0
  nlinarith [pow_two M0]

private lemma digitWeights_loop_polyTM {γ : Type} {eg : γ → List Bool}
    {fL : γ → ℕ} {fDen : γ → ℚ}
    (hL : PolyTM eg encNat fL) (hDen : PolyTM eg encRat fDen)
    (PL B : Polynomial ℕ) (hPL : ∀ x, fL x ≤ PL.eval (eg x).length)
    (hB : ∀ x k, k ≤ fL x →
      let r := (List.range k).foldl (fun (st : ℕ × List ℚ) β =>
        let q := (st.1 : ℚ) / fDen x; (2 * st.1, (if β + 1 < fL x then q else -q) :: st.2)) (1, [])
      (encNat r.1).length + (encList encRat r.2).length ≤ B.eval (eg x).length) :
    PolyTM eg (encList encRat)
      (fun x => (List.range (fL x)).map fun β =>
        if β + 1 < fL x then ((2 : ℚ) ^ β) / fDen x else -(((2 : ℚ) ^ β) / fDen x)) := by
  let eEnv := encCat encNat encRat
  let eSt := encCat encNat (encList encRat)
  have hEnv : PolyTM eg eEnv (fun x => (fL x, fDen x)) := PolyTM.concat hL hDen
  have hInit : PolyTM eg eSt (fun _ => (1, [])) := PolyTM.const eg eSt (1, [])
  let step : (ℕ × ℚ) → (ℕ × List ℚ) → ℕ → (ℕ × List ℚ) := fun env st β =>
    let q : ℚ := (st.1 : ℚ) / env.2
    let w : ℚ := if β + 1 < env.1 then q else -q
    (2 * st.1, w :: st.2)
  have hStep : PolyTM (encProd eEnv (encProd eSt encNat)) eSt (fun p => step p.1 p.2.1 p.2.2) := by
    let eIn := encProd eEnv (encProd eSt encNat)
    have hL' : PolyTM eIn encNat (fun p => p.1.1) := PolyTM.comp' PolyTM.fst (PolyTM.fst_cat splitEncNat)
    have hden' : PolyTM eIn encRat (fun p => p.1.2) := PolyTM.comp' PolyTM.fst (PolyTM.snd_cat splitEncNat)
    have hst : PolyTM eIn eSt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
    have hpow2 : PolyTM eIn encNat (fun p => p.2.1.1) := PolyTM.comp' hst (PolyTM.fst_cat splitEncNat)
    have hws : PolyTM eIn (encList encRat) (fun p => p.2.1.2) := PolyTM.comp' hst (PolyTM.snd_cat splitEncNat)
    have hbeta : PolyTM eIn encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
    have hq : PolyTM eIn encRat (fun p => (p.2.1.1 : ℚ) / p.1.2) :=
      PolyTM.comp₂ (PolyTM.comp' hpow2 PolyTM.ratOfNat) hden' PolyTM.ratDiv
    have hcond : PolyTM eIn encBool (fun p => decide (p.2.2 + 1 < p.1.1)) :=
      PolyTM.comp₂ (PolyTM.comp' hbeta PolyTM.natSucc) hL' PolyTM.natBlt
    have hw : PolyTM eIn encRat (fun p => if p.2.2 + 1 < p.1.1 then (p.2.1.1 : ℚ) / p.1.2 else -((p.2.1.1 : ℚ) / p.1.2)) :=
      PolyTM.of_eq (fun p => by simp) (PolyTM.ite hcond hq (PolyTM.comp' hq PolyTM.ratNeg))
    exact PolyTM.concat (PolyTM.comp' hpow2 PolyTM.natMul2) (PolyTM.comp₂ hw hws (PolyTM.listCons encRat))
  have hStepInv : ∀ (L : ℕ) (den : ℚ) (k : ℕ),
      let r := (List.range k).foldl (step (L, den)) (1, [])
      r.1 = 2 ^ k ∧
      r.2.reverse = (List.range k).map (fun β => if β + 1 < L then ((2 : ℚ) ^ β) / den else -(((2 : ℚ) ^ β) / den)) := by
    intro L den k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rcases ih with ⟨h1, h2⟩
      rw [h1]
      refine ⟨by ring, ?_⟩
      rw [List.reverse_cons, h2, List.map_append, List.map_singleton]
      push_cast; rfl
  have hLoop := PolyTM.natLoop_on hEnv hInit hL PL hPL hStep B (fun x k hk => by
    dsimp only [eSt, encCat, step]
    rw [List.length_append]
    exact hB x k hk)
  have hRes := PolyTM.comp' (PolyTM.comp' hLoop (PolyTM.snd_cat splitEncNat)) (PolyTM.listReverse splitEncRat)
  exact PolyTM.of_eq (fun x => (hStepInv (fL x) (fDen x) (fL x)).2) hRes

lemma wrs_digitWeights_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encRat)
      (fun x =>
        let L := bitWidth x.1 (chooseM x.1)
        let Q := adjQProd x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        List.ofFn (digitWeight Q T_off L)) := by
  let eW := encBoundedWRS P
  have hDen : PolyTM eW encRat
      (fun x => (adjQProd x.1 (chooseM x.1) : ℚ) *
        ((2 ^ (bitWidth x.1 (chooseM x.1) + 2) * countTerms (fullSched x.1) *
          (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2)) : ℕ) : ℚ)) :=
    PolyTM.comp₂ (PolyTM.comp' (wrs_adjQProd_polyTM P) PolyTM.ratOfNat)
      (PolyTM.comp' (wrs_T_off_polyTM P) PolyTM.ratOfNat) PolyTM.ratMul
  have hLoop := digitWeights_loop_polyTM (wrs_bitWidth_polyTM P) hDen (wrsPolyM0 P) (wrsPolyDW P)
    (fun x => by
      have h1 := bitWidth_le_compileWeakRowSystem_n x.1
      have h2 := wrs_M0_bound P x
      omega)
    (fun x k hk => by
      have h1 := bitWidth_le_compileWeakRowSystem_n x.1
      have h2 := wrs_M0_bound P x
      have hbd := wrs_digitWeights_bound_at x.1 (chooseM x.1) (chooseM_ge_four x.1)
        (compileWeakRowSystem x.1).n ((wrsPolyM0 P).eval (encBoundedWRS P x).length) k
        rfl h1 (by omega) hk
      have hB : (wrsPolyDW P).eval (encBoundedWRS P x).length =
          50 * ((wrsPolyM0 P).eval (encBoundedWRS P x).length) ^ 2 +
          200 * (wrsPolyM0 P).eval (encBoundedWRS P x).length + 200 := by
        unfold wrsPolyDW; simp
      rw [hB]
      exact hbd)
  refine PolyTM.of_eq (fun x => ?_) hLoop
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, digitWeight]
    split_ifs
    · rfl
    · exact (neg_div _ _).symm

/-! #### Untyped `origLevels` and `circuitAffineEqs` -/

abbrev URatMotion := GaussianRat × GaussianRat
abbrev encURatMotion : URatMotion → List Bool := encCat encGaussianRat encGaussianRat
lemma splitEncURatMotion : HasPolySplitter encURatMotion :=
  splitEncGaussianRat.append splitEncGaussianRat

abbrev UWireAssign := Option (Option ℕ)
abbrev encUWireAssign : UWireAssign → List Bool := encOption (encOption encNat)
lemma splitEncUWireAssign : HasPolySplitter encUWireAssign :=
  splitEncOption (splitEncOption splitEncNat)

def uWireAssignOf {numWires : ℕ} : WireAssign numWires → UWireAssign
  | .unassigned => none
  | .fixedZero => some none
  | .wire idx => some (some idx.1)

def mkUWireAssign (numWires w : ℕ) : UWireAssign :=
  if w < numWires then some (some w) else none

lemma mkUWireAssign_eq (numWires w : ℕ) :
    mkUWireAssign numWires w = uWireAssignOf (mkWireAssign numWires w) := by
  unfold mkUWireAssign mkWireAssign; split_ifs <;> rfl

abbrev ULevelSpec := (URatMotion × URatMotion) × (UWireAssign × Bool)
abbrev encULevelSpec : ULevelSpec → List Bool :=
  encCat (encCat encURatMotion encURatMotion) (encCat encUWireAssign encBool)
lemma splitEncULevelSpec : HasPolySplitter encULevelSpec :=
  (splitEncURatMotion.append splitEncURatMotion).append (splitEncUWireAssign.append splitEncBool)

def uLevelSpecOf {numWires : ℕ} (lvl : LevelSpec numWires) : ULevelSpec :=
  (((lvl.fwdFalse.v, lvl.fwdFalse.d), (lvl.fwdTrue.v, lvl.fwdTrue.d)),
    (uWireAssignOf lvl.assign, lvl.isMarked))

def uBuildOrigLevelsItem (adjVs adjVConjs : List GaussianRat) (dWeights : List ℚ)
    (numWires : ℕ) (it : UCompiledItem) : List ULevelSpec :=
  match it with
  | none => [(((1, 0), (1, 0)), (some none, true))]
  | some (spec, reW, imW) =>
    let turnLvls := adjVs.zipIdx.map fun p =>
      (((1, 0), (p.1, 0)), (mkUWireAssign numWires (spec.2.getD p.2 0), false))
    let reLvls := dWeights.zipIdx.map fun p =>
      (((1, 0), (1, ⟨p.1, 0⟩)), (mkUWireAssign numWires (reW.getD p.2 0), false))
    let imLvls := dWeights.zipIdx.map fun p =>
      (((1, 0), (1, ⟨0, p.1⟩)), (mkUWireAssign numWires (imW.getD p.2 0), false))
    let unturnLvls := adjVConjs.zipIdx.map fun p =>
      (((1, 0), (p.1, 0)), (mkUWireAssign numWires (spec.2.getD p.2 0), false))
    let mTurnLvls := adjVConjs.zipIdx.map fun p =>
      (((1, 0), (p.1, 0)), (mkUWireAssign numWires (spec.2.getD p.2 0), false))
    let mMidHalf := dWeights.map fun _ => (((1, 0), (1, 0)), (none, false))
    let mUnturnLvls := adjVs.zipIdx.map fun p =>
      (((1, 0), (p.1, 0)), (mkUWireAssign numWires (spec.2.getD p.2 0), false))
    turnLvls ++ reLvls ++ imLvls ++ unturnLvls ++ (mTurnLvls ++ (mMidHalf ++ mMidHalf) ++ mUnturnLvls)

lemma uBuildOrigLevelsItem_eq (S : WeakRowSystem) (M T_off numWires : ℕ)
    (it : CompiledItem S (bitWidth S M)) :
    let adjVs := List.ofFn (adjV S M)
    let adjVConjs := adjVs.map GaussianRat.conj
    let dWeights := List.ofFn (digitWeight (adjQProd S M) T_off (bitWidth S M))
    uBuildOrigLevelsItem adjVs adjVConjs dWeights numWires (uCompiledItemOf it) =
      match it with
      | .checkpoint _ => [uLevelSpecOf (numWires := numWires) ⟨idMotion, idMotion, .fixedZero, true⟩]
      | .term spec _ reW imW => (termBlockLevels S M T_off numWires spec reW imW).map uLevelSpecOf := by
  intro adjVs adjVConjs dWeights
  cases it with
  | checkpoint _ => rfl
  | term spec neg reW imW =>
    unfold uCompiledItemOf uBuildOrigLevelsItem termBlockLevels compBlockLevels mirrorBlockLevels
    simp only [List.map_append]
    have hTurn : ∀ (vs : List GaussianRat) (f : Fin S.m → GaussianRat)
        (hvs : vs = List.ofFn f),
        (vs.zipIdx.map fun p => ((((1 : GaussianRat), (0 : GaussianRat)), (p.1, (0 : GaussianRat))), (mkUWireAssign numWires ((List.ofFn fun e : Fin S.m => (spec.alphaWires e).1).getD p.2 0), false))) =
        (List.finRange S.m).map fun e =>
          ((((1 : GaussianRat), (0 : GaussianRat)), (f e, (0 : GaussianRat))), (uWireAssignOf (mkWireAssign numWires (spec.alphaWires e).1), false)) := by
      intro vs f hvs; subst hvs
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_map, List.length_zipIdx, List.length_ofFn] at h1
        simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, List.getElem_finRange,
          zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1, ↓reduceDIte, Option.getD_some,
          mkUWireAssign_eq, Fin.cast_mk]
    have hAdjConjs : adjVConjs = List.ofFn (fun e => (adjV S M e).conj) := by
      simp [adjVConjs, adjVs, List.map_ofFn]; rfl
    have hReIm : ∀ (ws : Fin (bitWidth S M) → ℕ) (mkD : ℚ → GaussianRat),
        (dWeights.zipIdx.map fun p => ((((1 : GaussianRat), (0 : GaussianRat)), ((1 : GaussianRat), mkD p.1)), (mkUWireAssign numWires ((List.ofFn ws).getD p.2 0), false))) =
        (List.finRange (bitWidth S M)).map fun β =>
          ((((1 : GaussianRat), (0 : GaussianRat)), ((1 : GaussianRat), mkD (digitWeight (adjQProd S M) T_off (bitWidth S M) β))),
            (uWireAssignOf (mkWireAssign numWires (ws β)), false)) := by
      intro ws mkD
      apply List.ext_getElem
      · simp [dWeights]
      · intro i h1 h2
        simp only [List.length_map, List.length_zipIdx, List.length_ofFn, dWeights] at h1
        simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, List.getElem_finRange,
          zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1, ↓reduceDIte, Option.getD_some,
          mkUWireAssign_eq, dWeights, Fin.cast_mk]
    have hMid : (dWeights.map fun _ => (((1, 0), (1, 0)), (none, false))) ++
        (dWeights.map fun _ => (((1, 0), (1, 0)), (none, false))) =
        (List.replicate (2 * bitWidth S M) (⟨idMotion, idMotion, .unassigned, false⟩ : LevelSpec numWires)).map uLevelSpecOf := by
      rw [List.map_replicate, two_mul, List.replicate_add]
      have h1 : (dWeights.map fun _ => (((1, 0), (1, 0)), (none, false))) =
          List.replicate (bitWidth S M) (uLevelSpecOf (numWires := numWires) ⟨idMotion, idMotion, .unassigned, false⟩) := by
        apply List.ext_getElem
        · simp [dWeights]
        · intro i h1 h2; simp [uLevelSpecOf, uWireAssignOf, idMotion]
      rw [h1]
    simp only [uRowTermOf]
    have ht1 : (adjVs.zipIdx.map fun p => (((1, 0), (p.1, 0)), (mkUWireAssign numWires ((List.ofFn fun e : Fin S.m => (spec.alphaWires e).1).getD p.2 0), false))) =
        ((List.finRange S.m).map fun e => (⟨idMotion, adjVMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩ : LevelSpec numWires)).map uLevelSpecOf :=
      (hTurn adjVs (adjV S M) rfl).trans (by simp [List.map_map, uLevelSpecOf, adjVMotion, idMotion])
    have ht2 : (adjVConjs.zipIdx.map fun p => (((1, 0), (p.1, 0)), (mkUWireAssign numWires ((List.ofFn fun e : Fin S.m => (spec.alphaWires e).1).getD p.2 0), false))) =
        ((List.finRange S.m).map fun e => (⟨idMotion, adjVConjMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩ : LevelSpec numWires)).map uLevelSpecOf :=
      (hTurn adjVConjs (fun e => (adjV S M e).conj) hAdjConjs).trans (by simp [List.map_map, uLevelSpecOf, adjVConjMotion, idMotion])
    have hr1 : (dWeights.zipIdx.map fun p => ((((1 : GaussianRat), (0 : GaussianRat)), ((1 : GaussianRat), (⟨p.1, 0⟩ : GaussianRat))), (mkUWireAssign numWires ((List.ofFn reW).getD p.2 0), false))) =
        ((List.finRange (bitWidth S M)).map fun β => (⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨digitWeight (adjQProd S M) T_off (bitWidth S M) β, 0⟩⟩, mkWireAssign numWires (reW β), false⟩ : LevelSpec numWires)).map uLevelSpecOf :=
      (hReIm reW (fun q => ⟨q, 0⟩)).trans (by simp [List.map_map, uLevelSpecOf, idMotion])
    have hi1 : (dWeights.zipIdx.map fun p => ((((1 : GaussianRat), (0 : GaussianRat)), ((1 : GaussianRat), (⟨0, p.1⟩ : GaussianRat))), (mkUWireAssign numWires ((List.ofFn imW).getD p.2 0), false))) =
        ((List.finRange (bitWidth S M)).map fun β => (⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight (adjQProd S M) T_off (bitWidth S M) β⟩⟩, mkWireAssign numWires (imW β), false⟩ : LevelSpec numWires)).map uLevelSpecOf :=
      (hReIm imW (fun q => ⟨0, q⟩)).trans (by simp [List.map_map, uLevelSpecOf, idMotion])
    exact congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ht1 hr1) hi1) ht2)
      (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ht2 hMid) ht1)

lemma wrs_origLevels_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encULevelSpec)
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        (buildOrigLevels x.1 (chooseM x.1) T_off r.1.numWires r.2).map uLevelSpecOf) := by
  let eW := encBoundedWRS P
  let eEnv := encCat (encCat (encList encGaussianRat) (encList encGaussianRat)) (encCat (encList encRat) encNat)
  let sEnv1 : HasPolySplitter (encCat (encList encGaussianRat) (encList encGaussianRat)) :=
    (splitEncList splitEncGaussianRat).append (splitEncList splitEncGaussianRat)
  have hAdjVs := wrs_adjVList_polyTM P
  have hAdjConjs : PolyTM eW (encList encGaussianRat)
      (fun x => (List.ofFn (adjV x.1 (chooseM x.1))).map GaussianRat.conj) :=
    PolyTM.comp' hAdjVs (PolyTM.listMap0 splitEncGaussianRat PolyTM.gRatConj)
  have hNumWires : PolyTM eW encNat
      (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numWires) :=
    PolyTM.comp₂ (PolyTM.fst_of (wrs_Cext_polyTM P)) (PolyTM.fst_of (PolyTM.snd_of (wrs_Cext_polyTM P))) PolyTM.natAdd
  have hEnv : PolyTM eW eEnv
      (fun x => ((List.ofFn (adjV x.1 (chooseM x.1)), (List.ofFn (adjV x.1 (chooseM x.1))).map GaussianRat.conj),
        (List.ofFn (digitWeight (adjQProd x.1 (chooseM x.1))
          (2 ^ (bitWidth x.1 (chooseM x.1) + 2) * countTerms (fullSched x.1) *
            (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2)))
          (bitWidth x.1 (chooseM x.1))),
         (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numWires))) :=
    PolyTM.concat (PolyTM.concat hAdjVs hAdjConjs) (PolyTM.concat (wrs_digitWeights_polyTM P) hNumWires)
  -- Helper: `mkUWireAssign` is `PolyTM`
  have hMkWA : PolyTM (encProd encNat encNat) encUWireAssign (fun p => mkUWireAssign p.1 p.2) := by
    have hcond : PolyTM (encProd encNat encNat) encBool (fun p => decide (p.2 < p.1)) :=
      PolyTM.comp₂ PolyTM.snd PolyTM.fst PolyTM.natBlt
    have hT : PolyTM (encProd encNat encNat) encUWireAssign (fun p => some (some p.2)) :=
      PolyTM.comp' (PolyTM.comp' PolyTM.snd (PolyTM.some encNat)) (PolyTM.some (encOption encNat))
    have hF : PolyTM (encProd encNat encNat) encUWireAssign (fun _ => none) :=
      PolyTM.const (encProd encNat encNat) encUWireAssign none
    exact PolyTM.of_eq (fun p => by unfold mkUWireAssign; simp) (PolyTM.ite hcond hT hF)
  -- Step function for `listFlatMap` over `uCItems`
  let eStepIn := encProd eEnv encUCompiledItem
  have hEnv1 : PolyTM eStepIn (encCat (encList encGaussianRat) (encList encGaussianRat)) (fun p => p.1.1) :=
    PolyTM.comp' PolyTM.fst (PolyTM.fst_cat sEnv1)
  have hEnv2 : PolyTM eStepIn (encCat (encList encRat) encNat) (fun p => p.1.2) :=
    PolyTM.comp' PolyTM.fst (PolyTM.snd_cat sEnv1)
  have hVs : PolyTM eStepIn (encList encGaussianRat) (fun p => p.1.1.1) :=
    PolyTM.comp' hEnv1 (PolyTM.fst_cat (splitEncList splitEncGaussianRat))
  have hVCs : PolyTM eStepIn (encList encGaussianRat) (fun p => p.1.1.2) :=
    PolyTM.comp' hEnv1 (PolyTM.snd_cat (splitEncList splitEncGaussianRat))
  have hDWs : PolyTM eStepIn (encList encRat) (fun p => p.1.2.1) :=
    PolyTM.comp' hEnv2 (PolyTM.fst_cat (splitEncList splitEncRat))
  have hNW : PolyTM eStepIn encNat (fun p => p.1.2.2) :=
    PolyTM.comp' hEnv2 (PolyTM.snd_cat (splitEncList splitEncRat))
  let eTerm := encCat encURowTerm (encCat (encList encNat) (encList encNat))
  have hIsSome : PolyTM eStepIn encBool (fun p => p.2.isSome) :=
    PolyTM.comp' PolyTM.snd (PolyTM.isSome eTerm)
  have hTerm : PolyTM eStepIn eTerm (fun p => p.2.getD (([], []), [], [])) :=
    PolyTM.comp' PolyTM.snd (PolyTM.optionGetD eTerm (([], []), [], []))
  have hSpec : PolyTM eStepIn encURowTerm (fun p => (p.2.getD (([], []), [], [])).1) :=
    PolyTM.comp' hTerm (PolyTM.fst_cat splitEncURowTerm)
  have hAlphas : PolyTM eStepIn (encList encNat) (fun p => (p.2.getD (([], []), [], [])).1.2) :=
    PolyTM.comp' hSpec (PolyTM.snd_cat (splitEncList splitEncNat))
  have hWires : PolyTM eStepIn (encCat (encList encNat) (encList encNat)) (fun p => (p.2.getD (([], []), [], [])).2) :=
    PolyTM.comp' hTerm (PolyTM.snd_cat splitEncURowTerm)
  have hReW : PolyTM eStepIn (encList encNat) (fun p => (p.2.getD (([], []), [], [])).2.1) :=
    PolyTM.comp' hWires (PolyTM.fst_cat (splitEncList splitEncNat))
  have hImW : PolyTM eStepIn (encList encNat) (fun p => (p.2.getD (([], []), [], [])).2.2) :=
    PolyTM.comp' hWires (PolyTM.snd_cat (splitEncList splitEncNat))
  -- Map helper for turn/unturn levels
  have hMapTurn : PolyTM (encProd (encCat encNat (encList encNat)) (encCat encGaussianRat encNat)) encULevelSpec
      (fun q => (((1, 0), (q.2.1, 0)), (mkUWireAssign q.1.1 (q.1.2.getD q.2.2 0), false))) := by
    let eQ := encProd (encCat encNat (encList encNat)) (encCat encGaussianRat encNat)
    have hnw : PolyTM eQ encNat (fun q => q.1.1) := PolyTM.comp' PolyTM.fst (PolyTM.fst_cat splitEncNat)
    have hws : PolyTM eQ (encList encNat) (fun q => q.1.2) := PolyTM.comp' PolyTM.fst (PolyTM.snd_cat splitEncNat)
    have hv : PolyTM eQ encGaussianRat (fun q => q.2.1) := PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncGaussianRat)
    have hi : PolyTM eQ encNat (fun q => q.2.2) := PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncGaussianRat)
    have hw : PolyTM eQ encNat (fun q => q.1.2.getD q.2.2 0) := PolyTM.comp₂ hws hi (PolyTM.listGetD splitEncNat 0)
    exact PolyTM.concat
      (PolyTM.concat (PolyTM.const eQ encURatMotion (1, 0)) (PolyTM.concat hv (PolyTM.const eQ encGaussianRat 0)))
      (PolyTM.concat (PolyTM.comp₂ hnw hw hMkWA) (PolyTM.const eQ encBool false))
  -- Map helper for re / im levels
  have hMapRe : PolyTM (encProd (encCat encNat (encList encNat)) (encCat encRat encNat)) encULevelSpec
      (fun q => (((1, 0), (1, ⟨q.2.1, 0⟩)), (mkUWireAssign q.1.1 (q.1.2.getD q.2.2 0), false))) := by
    let eQ := encProd (encCat encNat (encList encNat)) (encCat encRat encNat)
    have hnw : PolyTM eQ encNat (fun q => q.1.1) := PolyTM.comp' PolyTM.fst (PolyTM.fst_cat splitEncNat)
    have hws : PolyTM eQ (encList encNat) (fun q => q.1.2) := PolyTM.comp' PolyTM.fst (PolyTM.snd_cat splitEncNat)
    have hdw : PolyTM eQ encRat (fun q => q.2.1) := PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncRat)
    have hi : PolyTM eQ encNat (fun q => q.2.2) := PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncRat)
    have hw : PolyTM eQ encNat (fun q => q.1.2.getD q.2.2 0) := PolyTM.comp₂ hws hi (PolyTM.listGetD splitEncNat 0)
    have hd : PolyTM eQ encGaussianRat (fun q => ⟨q.2.1, 0⟩) :=
      PolyTM.comp₂ hdw (PolyTM.const eQ encRat 0) gRatMk_polyTM
    exact PolyTM.concat
      (PolyTM.concat (PolyTM.const eQ encURatMotion (1, 0)) (PolyTM.concat (PolyTM.const eQ encGaussianRat 1) hd))
      (PolyTM.concat (PolyTM.comp₂ hnw hw hMkWA) (PolyTM.const eQ encBool false))
  have hMapIm : PolyTM (encProd (encCat encNat (encList encNat)) (encCat encRat encNat)) encULevelSpec
      (fun q => (((1, 0), (1, ⟨0, q.2.1⟩)), (mkUWireAssign q.1.1 (q.1.2.getD q.2.2 0), false))) := by
    let eQ := encProd (encCat encNat (encList encNat)) (encCat encRat encNat)
    have hnw : PolyTM eQ encNat (fun q => q.1.1) := PolyTM.comp' PolyTM.fst (PolyTM.fst_cat splitEncNat)
    have hws : PolyTM eQ (encList encNat) (fun q => q.1.2) := PolyTM.comp' PolyTM.fst (PolyTM.snd_cat splitEncNat)
    have hdw : PolyTM eQ encRat (fun q => q.2.1) := PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncRat)
    have hi : PolyTM eQ encNat (fun q => q.2.2) := PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncRat)
    have hw : PolyTM eQ encNat (fun q => q.1.2.getD q.2.2 0) := PolyTM.comp₂ hws hi (PolyTM.listGetD splitEncNat 0)
    have hd : PolyTM eQ encGaussianRat (fun q => ⟨0, q.2.1⟩) :=
      PolyTM.comp₂ (PolyTM.const eQ encRat 0) hdw gRatMk_polyTM
    exact PolyTM.concat
      (PolyTM.concat (PolyTM.const eQ encURatMotion (1, 0)) (PolyTM.concat (PolyTM.const eQ encGaussianRat 1) hd))
      (PolyTM.concat (PolyTM.comp₂ hnw hw hMkWA) (PolyTM.const eQ encBool false))
  have hVsZip : PolyTM eStepIn (encList (encCat encGaussianRat encNat)) (fun p => p.1.1.1.zipIdx) :=
    PolyTM.comp' hVs (PolyTM.listZipIdx splitEncGaussianRat)
  have hVCsZip : PolyTM eStepIn (encList (encCat encGaussianRat encNat)) (fun p => p.1.1.2.zipIdx) :=
    PolyTM.comp' hVCs (PolyTM.listZipIdx splitEncGaussianRat)
  have hDWsZip : PolyTM eStepIn (encList (encCat encRat encNat)) (fun p => p.1.2.1.zipIdx) :=
    PolyTM.comp' hDWs (PolyTM.listZipIdx splitEncRat)
  have hTurnLvls := PolyTM.comp' (PolyTM.pair (PolyTM.concat hNW hAlphas) hVsZip)
    (PolyTM.listMap (f := fun (nwWs : ℕ × List ℕ) q => (((1, 0), (q.1, 0)), (mkUWireAssign nwWs.1 (nwWs.2.getD q.2 0), false)))
      (splitEncGaussianRat.append splitEncNat) hMapTurn)
  have hUnturnLvls := PolyTM.comp' (PolyTM.pair (PolyTM.concat hNW hAlphas) hVCsZip)
    (PolyTM.listMap (f := fun (nwWs : ℕ × List ℕ) q => (((1, 0), (q.1, 0)), (mkUWireAssign nwWs.1 (nwWs.2.getD q.2 0), false)))
      (splitEncGaussianRat.append splitEncNat) hMapTurn)
  have hReLvls := PolyTM.comp' (PolyTM.pair (PolyTM.concat hNW hReW) hDWsZip)
    (PolyTM.listMap (f := fun (nwWs : ℕ × List ℕ) q => (((1, 0), (1, (⟨q.1, 0⟩ : GaussianRat))), (mkUWireAssign nwWs.1 (nwWs.2.getD q.2 0), false)))
      (splitEncRat.append splitEncNat) hMapRe)
  have hImLvls := PolyTM.comp' (PolyTM.pair (PolyTM.concat hNW hImW) hDWsZip)
    (PolyTM.listMap (f := fun (nwWs : ℕ × List ℕ) q => (((1, 0), (1, (⟨0, q.1⟩ : GaussianRat))), (mkUWireAssign nwWs.1 (nwWs.2.getD q.2 0), false)))
      (splitEncRat.append splitEncNat) hMapIm)
  have hMidHalf : PolyTM eStepIn (encList encULevelSpec)
      (fun p => p.1.2.1.map fun _ => (((1, 0), (1, 0)), (none, false))) :=
    PolyTM.comp' hDWs (PolyTM.listMap0 splitEncRat (PolyTM.const encRat encULevelSpec (((1, 0), (1, 0)), (none, false))))
  have hApp := PolyTM.listAppend encULevelSpec
  have hCompBlock := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ hTurnLvls hReLvls hApp) hImLvls hApp) hUnturnLvls hApp
  have hMirrBlock := PolyTM.comp₂ (PolyTM.comp₂ hUnturnLvls (PolyTM.comp₂ hMidHalf hMidHalf hApp) hApp) hTurnLvls hApp
  have hBrSome := PolyTM.comp₂ hCompBlock hMirrBlock hApp
  have hBrNone : PolyTM eStepIn (encList encULevelSpec) (fun _ => [(((1, 0), (1, 0)), (some none, true))]) :=
    PolyTM.const eStepIn (encList encULevelSpec) [(((1, 0), (1, 0)), (some none, true))]
  have hStep : PolyTM eStepIn (encList encULevelSpec)
      (fun p => uBuildOrigLevelsItem p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
    refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hIsSome hBrSome hBrNone)
    rcases p with ⟨⟨⟨vs, vcs⟩, ⟨dws, nw⟩⟩, it⟩
    rcases it with _ | ⟨spec, reW, imW⟩ <;> rfl
  have hFM := PolyTM.comp' (PolyTM.pair hEnv (wrs_cItems_polyTM P))
    (PolyTM.listFlatMap (ea := eEnv) (encA := encUCompiledItem)
      (f := fun env it => uBuildOrigLevelsItem env.1.1 env.1.2 env.2.1 env.2.2 it)
      splitEncUCompiledItem hStep)
  refine PolyTM.of_eq (fun x => ?_) hFM
  dsimp only
  set r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
  set L := bitWidth x.1 (chooseM x.1)
  set T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
  have hgen : ∀ (cItems : List (CompiledItem x.1 (bitWidth x.1 (chooseM x.1)))) (nw : ℕ),
      (cItems.map uCompiledItemOf).flatMap
        (uBuildOrigLevelsItem (List.ofFn (adjV x.1 (chooseM x.1)))
          ((List.ofFn (adjV x.1 (chooseM x.1))).map GaussianRat.conj)
          (List.ofFn (digitWeight (adjQProd x.1 (chooseM x.1)) T_off L)) nw) =
      (buildOrigLevels x.1 (chooseM x.1) T_off nw cItems).map uLevelSpecOf := by
    intro cItems nw
    induction cItems with
    | nil => rfl
    | cons it rest ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      rw [uBuildOrigLevelsItem_eq x.1 (chooseM x.1) T_off nw it]
      cases it with
      | checkpoint _ => simp [buildOrigLevels]
      | term spec _ reW imW => simp [buildOrigLevels, List.map_append]
  exact hgen _ _

/-! #### `RawGate` field extractors, `UAffineEq`, `wrs_eqs_polyTM` -/

def rawGateIsConst : RawGate → Bool
  | .const _ => true
  | _ => false

def rawGateIsNot : RawGate → Bool
  | .not _ => true
  | _ => false

def rawGateConstVal : RawGate → Bool
  | .const b => b
  | _ => false

def rawGateSrc1 : RawGate → ℕ
  | .const _ => 0
  | .not s => s
  | .and s₁ _ => s₁

def rawGateSrc2 : RawGate → ℕ
  | .and _ s₂ => s₂
  | _ => 0

lemma rawGateIsConst_polyTM : PolyTM encRawGate encBool rawGateIsConst := by
  have h := PolyTM.comp'
    (PolyTM.comp' (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
      (PolyTM.headD false))
    PolyTM.bnot
  refine PolyTM.of_eq (fun g => ?_) h
  cases g <;> rfl

lemma rawGateIsNot_polyTM : PolyTM encRawGate encBool rawGateIsNot := by
  have hb0 := PolyTM.comp'
    (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
    (PolyTM.headD false)
  have hb1 := PolyTM.comp'
    (PolyTM.comp' (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
      PolyTM.tail)
    (PolyTM.headD false)
  have h := PolyTM.comp₂ hb0 (PolyTM.comp' hb1 PolyTM.bnot) PolyTM.band
  refine PolyTM.of_eq (fun g => ?_) h
  cases g <;> rfl

lemma rawGateConstVal_polyTM : PolyTM encRawGate encBool rawGateConstVal := by
  have hb1 := PolyTM.comp'
    (PolyTM.comp' (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
      PolyTM.tail)
    (PolyTM.headD false)
  have h := PolyTM.ite rawGateIsConst_polyTM hb1 (PolyTM.const encRawGate encBool false)
  refine PolyTM.of_eq (fun g => ?_) h
  cases g <;> rfl

lemma rawGateSrc1_polyTM : PolyTM encRawGate encNat rawGateSrc1 := by
  have htail2 : PolyTM encRawGate _root_.id (fun g => (encRawGate g).tail.tail) :=
    PolyTM.comp' (PolyTM.comp' (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
      PolyTM.tail) PolyTM.tail
  let f : RawGate → ℕ × List Bool
    | .const _ => (0, [])
    | .not s => (s, [])
    | .and s₁ s₂ => (s₁, encNat s₂)
  have h1 : PolyTM encRawGate (encCat encNat _root_.id) f := by
    have hite := PolyTM.ite rawGateIsConst_polyTM (PolyTM.const encRawGate _root_.id (encNat 0)) htail2
    obtain ⟨m⟩ := hite
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => by
      have hm := m.outputsFun g
      cases g with
      | const b => simpa [rawGateIsConst, f, encCat] using hm
      | not s => simpa [rawGateIsConst, encRawGate, f, encCat] using hm
      | and s₁ s₂ => simpa [rawGateIsConst, encRawGate, f, encCat] using hm⟩⟩
  have h2 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := _root_.id))
  exact PolyTM.of_eq (fun g => by cases g <;> rfl) h2

lemma rawGateSrc2_polyTM : PolyTM encRawGate encNat rawGateSrc2 := by
  have htail2 : PolyTM encRawGate _root_.id (fun g => (encRawGate g).tail.tail) :=
    PolyTM.comp' (PolyTM.comp' (PolyTM.reindex (ea := encRawGate) (eb := _root_.id) (f := encRawGate) (fun _ => rfl))
      PolyTM.tail) PolyTM.tail
  let f : RawGate → ℕ × ℕ
    | .and s₁ s₂ => (s₁, s₂)
    | _ => (0, 0)
  have hIsAnd : PolyTM encRawGate encBool (fun g => match g with | .and _ _ => true | _ => false) := by
    have h := PolyTM.comp₂ (PolyTM.comp' rawGateIsConst_polyTM PolyTM.bnot)
      (PolyTM.comp' rawGateIsNot_polyTM PolyTM.bnot) PolyTM.band
    exact PolyTM.of_eq (fun g => by cases g <;> rfl) h
  have h1 : PolyTM encRawGate (encCat encNat encNat) f := by
    have hite := PolyTM.ite hIsAnd htail2 (PolyTM.const encRawGate _root_.id (encNat 0 ++ encNat 0))
    obtain ⟨m⟩ := hite
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => by
      have hm := m.outputsFun g
      cases g with
      | const b => simpa [f, encCat] using hm
      | not s => simpa [f, encCat] using hm
      | and s₁ s₂ => simpa [encRawGate, f, encCat] using hm⟩⟩
  have h2 := PolyTM.comp' h1 (splitEncNat.snd_concat (eb := encNat))
  exact PolyTM.of_eq (fun g => by cases g <;> rfl) h2

abbrev UAffineEq := ℤ × List (ℕ × ℤ)
abbrev encUAffineEq : UAffineEq → List Bool := encCat encInt (encList (encCat encNat encInt))
lemma splitEncUAffineEq : HasPolySplitter encUAffineEq :=
  splitEncInt.append (splitEncList (splitEncNat.append splitEncInt))

def uAffineEqOf {n : ℕ} (eq : AffineEq n) : UAffineEq :=
  (eq.const, eq.coeffs.map fun p => (p.1.1, p.2))

def uAffineEqL1Norm (eq : UAffineEq) : ℕ :=
  eq.1.natAbs + (eq.2.map fun p => p.2.natAbs).sum

lemma uAffineEqL1Norm_eq {n : ℕ} (eq : AffineEq n) :
    uAffineEqL1Norm (uAffineEqOf eq) = eq.l1Norm := by
  unfold uAffineEqL1Norm uAffineEqOf AffineEq.l1Norm
  simp [List.map_map]; rfl

def uAffineEqCoeffOf (eq : UAffineEq) (i : ℕ) : ℤ :=
  (eq.2.map fun p => if p.1 == i then p.2 else 0).sum

lemma uAffineEqCoeffOf_eq {n : ℕ} (eq : AffineEq n) (i : Fin n) :
    uAffineEqCoeffOf (uAffineEqOf eq) i.1 = eq.coeffOf i := by
  unfold uAffineEqCoeffOf uAffineEqOf AffineEq.coeffOf
  dsimp only
  induction eq.coeffs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : p.1 = i
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]
    · have hne : (p.1.1 == i.1) = false := beq_false_of_ne (fun heq => h (Fin.ext heq))
      have hne' : (p.1 == i) = false := beq_false_of_ne h
      simp only [hne, hne', Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih]

lemma wrs_eqs_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encUAffineEq)
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let C_ext := r.1
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        let origLevels := buildOrigLevels x.1 (chooseM x.1) T_off C_ext.numWires r.2
        let n₀ := (buildOrigLevels x.1 (chooseM x.1) 1 C_ext.numWires r.2).length
        have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep x.1 (chooseM x.1) T_off 1 C_ext.numWires r.2
        let assign : Fin n₀ → WireAssign C_ext.numWires := fun i => (origLevels[i.1]'(by omega)).assign
        let accExt : Fin C_ext.numWires :=
          ⟨x.1.accWire.1, by
            rcases compileSchedCircuit_spec x.1 (chooseM_ge_four x.1) x.1.circuit le_rfl (fullSched x.1) with ⟨hext, _, _⟩
            exact hext.lt_numWires x.1.accWire.2⟩
        (circuitAffineEqs C_ext accExt assign).map uAffineEqOf) := by
  let eW := encBoundedWRS P
  have hC := wrs_Cext_polyTM P
  have hIn : PolyTM eW encNat (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numInputs) :=
    PolyTM.fst_of hC
  have hG : PolyTM eW encNat (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numGates) :=
    PolyTM.fst_of (PolyTM.snd_of hC)
  have hNW : PolyTM eW encNat (fun x => (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1.numWires) :=
    PolyTM.comp₂ hIn hG PolyTM.natAdd
  have hGatesFwd : PolyTM eW (encList encRawGate)
      (fun x => (uCircOfBoolCircuit (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1).2.2.reverse) :=
    PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of hC)) (PolyTM.listReverse splitEncRawGate)
  -- 1. gateEqs
  have hGateStep : PolyTM (encProd (encCat encNat encNat) (encCat encRawGate encNat)) encUAffineEq
      (fun p =>
        let numIn := p.1.1; let numW := p.1.2; let g := p.2.1; let k := p.2.2
        let wOut := numIn + k; let wChk := numW + k
        match g with
        | .const c => (-(if c then (1 : ℤ) else 0), [(wOut, 1)])
        | .not s => (-1, [(s, 1), (wOut, 1)])
        | .and s₁ s₂ => (0, [(s₁, 1), (s₂, 1), (wOut, -2), (wChk, -1)])) := by
    let eQ := encProd (encCat encNat encNat) (encCat encRawGate encNat)
    let eTerm := encCat encNat encInt
    have hNI : PolyTM eQ encNat (fun p => p.1.1) := PolyTM.comp' PolyTM.fst (PolyTM.fst_cat splitEncNat)
    have hNW' : PolyTM eQ encNat (fun p => p.1.2) := PolyTM.comp' PolyTM.fst (PolyTM.snd_cat splitEncNat)
    have hg : PolyTM eQ encRawGate (fun p => p.2.1) := PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncRawGate)
    have hk : PolyTM eQ encNat (fun p => p.2.2) := PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncRawGate)
    have hwOut : PolyTM eQ encNat (fun p => p.1.1 + p.2.2) := PolyTM.comp₂ hNI hk PolyTM.natAdd
    have hwChk : PolyTM eQ encNat (fun p => p.1.2 + p.2.2) := PolyTM.comp₂ hNW' hk PolyTM.natAdd
    have hs1 : PolyTM eQ encNat (fun p => rawGateSrc1 p.2.1) := PolyTM.comp' hg rawGateSrc1_polyTM
    have hs2 : PolyTM eQ encNat (fun p => rawGateSrc2 p.2.1) := PolyTM.comp' hg rawGateSrc2_polyTM
    have hNil : PolyTM eQ (encList eTerm) (fun _ => []) := PolyTM.const eQ (encList eTerm) []
    have hCons := PolyTM.listCons eTerm
    -- Const branch
    have hConstC : PolyTM eQ encInt (fun p => if rawGateConstVal p.2.1 then (-1 : ℤ) else 0) :=
      PolyTM.ite (PolyTM.comp' hg rawGateConstVal_polyTM) (PolyTM.const eQ encInt (-1)) (PolyTM.const eQ encInt 0)
    have hBrConst : PolyTM eQ encUAffineEq (fun p => (if rawGateConstVal p.2.1 then (-1 : ℤ) else 0, [(p.1.1 + p.2.2, 1)])) :=
      PolyTM.concat hConstC (PolyTM.comp₂ (PolyTM.concat hwOut (PolyTM.const eQ encInt 1)) hNil hCons)
    -- Not branch
    have hBrNot : PolyTM eQ encUAffineEq (fun p => (-1, [(rawGateSrc1 p.2.1, 1), (p.1.1 + p.2.2, 1)])) :=
      PolyTM.concat (PolyTM.const eQ encInt (-1))
        (PolyTM.comp₂ (PolyTM.concat hs1 (PolyTM.const eQ encInt 1))
          (PolyTM.comp₂ (PolyTM.concat hwOut (PolyTM.const eQ encInt 1)) hNil hCons) hCons)
    -- And branch
    have hBrAnd : PolyTM eQ encUAffineEq
        (fun p => (0, [(rawGateSrc1 p.2.1, 1), (rawGateSrc2 p.2.1, 1), (p.1.1 + p.2.2, -2), (p.1.2 + p.2.2, -1)])) :=
      PolyTM.concat (PolyTM.const eQ encInt 0)
        (PolyTM.comp₂ (PolyTM.concat hs1 (PolyTM.const eQ encInt 1))
          (PolyTM.comp₂ (PolyTM.concat hs2 (PolyTM.const eQ encInt 1))
            (PolyTM.comp₂ (PolyTM.concat hwOut (PolyTM.const eQ encInt (-2)))
              (PolyTM.comp₂ (PolyTM.concat hwChk (PolyTM.const eQ encInt (-1))) hNil hCons) hCons) hCons) hCons)
    have hAll := PolyTM.ite (PolyTM.comp' hg rawGateIsConst_polyTM) hBrConst
      (PolyTM.ite (PolyTM.comp' hg rawGateIsNot_polyTM) hBrNot hBrAnd)
    refine PolyTM.of_eq (fun p => ?_) hAll
    rcases p with ⟨⟨ni, nw⟩, ⟨g, k⟩⟩
    cases g with
    | const c => cases c <;> rfl
    | not s => rfl
    | and s₁ s₂ => rfl
  have hGateEqs := PolyTM.comp'
    (PolyTM.pair (PolyTM.concat hIn hNW) (PolyTM.comp' hGatesFwd (PolyTM.listZipIdx splitEncRawGate)))
    (PolyTM.listMap (f := fun (env : ℕ × ℕ) gk =>
        let numIn := env.1; let numW := env.2; let g := gk.1; let k := gk.2
        match g with
        | .const c => (-(if c then (1 : ℤ) else 0), [(numIn + k, 1)])
        | .not s => (-1, [(s, 1), (numIn + k, 1)])
        | .and s₁ s₂ => (0, [(s₁, 1), (s₂, 1), (numIn + k, -2), (numW + k, -1)]))
      (splitEncRawGate.append splitEncNat) hGateStep)
  -- 2. accEq
  have hAccEq : PolyTM eW (encList encUAffineEq) (fun x => [(-1, [(x.1.accWire.1, 1)])]) :=
    PolyTM.comp₂
      (PolyTM.concat (PolyTM.const eW encInt (-1))
        (PolyTM.comp₂ (PolyTM.concat (wrs_accWire_polyTM P) (PolyTM.const eW encInt 1))
          (PolyTM.const eW (encList (encCat encNat encInt)) []) (PolyTM.listCons (encCat encNat encInt))))
      (PolyTM.const eW (encList encUAffineEq) []) (PolyTM.listCons encUAffineEq)
  -- 3. assignEqs
  have hAssignStep : PolyTM (encProd encNat (encCat encULevelSpec encNat)) (encList encUAffineEq)
      (fun p =>
        let wOrig := p.1 + p.2.2
        match p.2.1.2.1 with
        | none => []
        | some none => [(0, [(wOrig, 1)])]
        | some (some idx) => [(0, [(wOrig, 1), (idx, -1)])]) := by
    let eQ := encProd encNat (encCat encULevelSpec encNat)
    let eTerm := encCat encNat encInt
    have hnAux : PolyTM eQ encNat (fun p => p.1) := PolyTM.fst
    have hlvl : PolyTM eQ encULevelSpec (fun p => p.2.1) := PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncULevelSpec)
    have hi : PolyTM eQ encNat (fun p => p.2.2) := PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncULevelSpec)
    have hwOrig : PolyTM eQ encNat (fun p => p.1 + p.2.2) := PolyTM.comp₂ hnAux hi PolyTM.natAdd
    have hwa : PolyTM eQ encUWireAssign (fun p => p.2.1.2.1) :=
      PolyTM.comp' (PolyTM.comp' hlvl (PolyTM.snd_cat (splitEncURatMotion.append splitEncURatMotion)))
        (PolyTM.fst_cat splitEncUWireAssign)
    have hIsSome1 : PolyTM eQ encBool (fun p => p.2.1.2.1.isSome) :=
      PolyTM.comp' hwa (PolyTM.isSome (encOption encNat))
    have hInner : PolyTM eQ (encOption encNat) (fun p => p.2.1.2.1.getD none) :=
      PolyTM.comp' hwa (PolyTM.optionGetD (encOption encNat) none)
    have hIsSome2 : PolyTM eQ encBool (fun p => (p.2.1.2.1.getD none).isSome) :=
      PolyTM.comp' hInner (PolyTM.isSome encNat)
    have hIdx : PolyTM eQ encNat (fun p => (p.2.1.2.1.getD none).getD 0) :=
      PolyTM.comp' hInner (PolyTM.optionGetD encNat 0)
    have hNilT : PolyTM eQ (encList eTerm) (fun _ => []) := PolyTM.const eQ (encList eTerm) []
    have hNilE : PolyTM eQ (encList encUAffineEq) (fun _ => []) := PolyTM.const eQ (encList encUAffineEq) []
    have hConsT := PolyTM.listCons eTerm
    have hConsE := PolyTM.listCons encUAffineEq
    have hBrFixed : PolyTM eQ (encList encUAffineEq) (fun p => [(0, [(p.1 + p.2.2, 1)])]) :=
      PolyTM.comp₂
        (PolyTM.concat (PolyTM.const eQ encInt 0)
          (PolyTM.comp₂ (PolyTM.concat hwOrig (PolyTM.const eQ encInt 1)) hNilT hConsT))
        hNilE hConsE
    have hBrWire : PolyTM eQ (encList encUAffineEq) (fun p => [(0, [(p.1 + p.2.2, 1), ((p.2.1.2.1.getD none).getD 0, -1)])]) :=
      PolyTM.comp₂
        (PolyTM.concat (PolyTM.const eQ encInt 0)
          (PolyTM.comp₂ (PolyTM.concat hwOrig (PolyTM.const eQ encInt 1))
            (PolyTM.comp₂ (PolyTM.concat hIdx (PolyTM.const eQ encInt (-1))) hNilT hConsT) hConsT))
        hNilE hConsE
    have hAll := PolyTM.ite hIsSome1 (PolyTM.ite hIsSome2 hBrWire hBrFixed) hNilE
    refine PolyTM.of_eq (fun p => ?_) hAll
    rcases p with ⟨na, ⟨⟨m, ⟨wa, mk⟩⟩, i⟩⟩
    rcases wa with _ | (_ | idx) <;> rfl
  have hAssignEqs := PolyTM.comp'
    (PolyTM.pair (wrs_nAux_polyTM P) (PolyTM.comp' (wrs_origLevels_polyTM P) (PolyTM.listZipIdx splitEncULevelSpec)))
    (PolyTM.listFlatMap (ea := encNat) (encA := encCat encULevelSpec encNat) (encB := encUAffineEq)
      (f := fun (na : ℕ) (li : ULevelSpec × ℕ) =>
        let wOrig := na + li.2
        match li.1.2.1 with
        | none => []
        | some none => [(0, [(wOrig, 1)])]
        | some (some idx) => [(0, [(wOrig, 1), (idx, -1)])])
      (splitEncULevelSpec.append splitEncNat) hAssignStep)
  have hApp := PolyTM.listAppend encUAffineEq
  have hAll := PolyTM.comp₂ (PolyTM.comp₂ hGateEqs hAccEq hApp) hAssignEqs hApp
  refine PolyTM.of_eq (fun x => ?_) hAll
  dsimp only [circuitAffineEqs]
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    · -- gateEqs
      set C_ext := (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1
      have hrev : (uCircOfBoolCircuit C_ext).2.2.reverse =
          (List.finRange C_ext.numGates).map fun k => gateToRaw (C_ext.gates k) := by
        simp [uCircOfBoolCircuit]
      rw [hrev]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_map, List.length_zipIdx, List.length_finRange] at h1
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add,
          uAffineEqOf, BoolCircuit.numWires]
        have hfr : (List.finRange C_ext.numGates)[i]'(by simp; omega) = ⟨i, h1⟩ := by ext; simp
        rw [hfr]
        cases C_ext.gates ⟨i, h1⟩ <;> simp [gateToRaw]
  · -- assignEqs
    let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
    let C_ext := r.1
    let L := bitWidth x.1 (chooseM x.1)
    let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
    let origLevels := buildOrigLevels x.1 (chooseM x.1) T_off C_ext.numWires r.2
    let n₀ := (buildOrigLevels x.1 (chooseM x.1) 1 C_ext.numWires r.2).length
    have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep x.1 (chooseM x.1) T_off 1 C_ext.numWires r.2
    rw [List.map_flatMap]
    have hzip : (origLevels.map uLevelSpecOf).zipIdx =
        (List.finRange n₀).map fun i => (uLevelSpecOf (origLevels[i.1]'(by omega)), i.1) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.length_zipIdx, List.length_map] at h1
        simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Fin.val_cast, zero_add]
    change ((origLevels.map uLevelSpecOf).zipIdx).flatMap _ = _
    rw [hzip, List.flatMap_map]
    congr 1; funext i
    dsimp only [Function.comp_apply, uLevelSpecOf]
    cases (origLevels[i.1]'(by omega)).assign <;> simp [uWireAssignOf, uAffineEqOf]

lemma wrs_scale_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encNat
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let C_ext := r.1
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        let origLevels := buildOrigLevels x.1 (chooseM x.1) T_off C_ext.numWires r.2
        let n₀ := (buildOrigLevels x.1 (chooseM x.1) 1 C_ext.numWires r.2).length
        have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep x.1 (chooseM x.1) T_off 1 C_ext.numWires r.2
        let assign : Fin n₀ → WireAssign C_ext.numWires := fun i => (origLevels[i.1]'(by omega)).assign
        let accExt : Fin C_ext.numWires :=
          ⟨x.1.accWire.1, by
            rcases compileSchedCircuit_spec x.1 (chooseM_ge_four x.1) x.1.circuit le_rfl (fullSched x.1) with ⟨hext, _, _⟩
            exact hext.lt_numWires x.1.accWire.2⟩
        affineEqsScale (circuitAffineEqs C_ext accExt assign)) := by
  have hNorm : PolyTM encUAffineEq encNat uAffineEqL1Norm := by
    unfold uAffineEqL1Norm
    have hc : PolyTM encUAffineEq encNat (fun eq => eq.1.natAbs) :=
      PolyTM.comp' (PolyTM.fst_cat splitEncInt) PolyTM.intNatAbs
    have ht : PolyTM encUAffineEq encNat (fun eq => (eq.2.map fun p => p.2.natAbs).sum) :=
      PolyTM.comp'
        (PolyTM.comp' (PolyTM.snd_cat splitEncInt)
          (PolyTM.listMap0 (splitEncNat.append splitEncInt) (PolyTM.comp' (PolyTM.snd_cat splitEncNat) PolyTM.intNatAbs)))
        PolyTM.listSumNat
    have h := PolyTM.comp₂ hc ht PolyTM.natAdd
    exact h
  have h := PolyTM.comp'
    (PolyTM.comp' (PolyTM.comp' (wrs_eqs_polyTM P) (PolyTM.listMap0 splitEncUAffineEq hNorm)) PolyTM.listSumNat)
    (PolyTM.natAddConst 1)
  refine PolyTM.of_eq (fun x => ?_) h
  dsimp only [affineEqsScale]
  rw [List.map_map, add_comm]
  congr 2
  apply List.map_congr_left
  intro eq _
  exact uAffineEqL1Norm_eq eq

lemma wrs_delta_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encRat
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let C_ext := r.1
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        let origLevels := buildOrigLevels x.1 (chooseM x.1) T_off C_ext.numWires r.2
        let n₀ := (buildOrigLevels x.1 (chooseM x.1) 1 C_ext.numWires r.2).length
        have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep x.1 (chooseM x.1) T_off 1 C_ext.numWires r.2
        let assign : Fin n₀ → WireAssign C_ext.numWires := fun i => (origLevels[i.1]'(by omega)).assign
        let accExt : Fin C_ext.numWires :=
          ⟨x.1.accWire.1, by
            rcases compileSchedCircuit_spec x.1 (chooseM_ge_four x.1) x.1.circuit le_rfl (fullSched x.1) with ⟨hext, _, _⟩
            exact hext.lt_numWires x.1.accWire.2⟩
        affineEqsDelta (circuitAffineEqs C_ext accExt assign) (chooseM x.1)) := by
  have h4M : PolyTM (encBoundedWRS P) encRat (fun x => 4 * (chooseM x.1 : ℚ)) :=
    PolyTM.comp₂ (PolyTM.const (encBoundedWRS P) encRat 4) (PolyTM.comp' (wrs_chooseM_polyTM P) PolyTM.ratOfNat) PolyTM.ratMul
  have hDen := PolyTM.comp₂ h4M (PolyTM.comp' (wrs_scale_polyTM P) PolyTM.ratOfNat) PolyTM.ratMul
  exact PolyTM.comp₂ (PolyTM.const (encBoundedWRS P) encRat 1) hDen PolyTM.ratDiv

/-! #### `uZpowUnitSmall`, `wrs_cayleys_polyTM`, `wrs_tau0_polyTM`, `wrs_taus_polyTM`, and `compileWeakRowSystem_polyTM_of_bound` -/

lemma gRat_mul_assoc (a b c : GaussianRat) : a * b * c = a * (b * c) := by
  rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩; rcases c with ⟨cr, ci⟩
  change GaussianRat.mk ((ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci)
      ((ar * br - ai * bi) * ci + (ar * bi + ai * br) * cr) =
    GaussianRat.mk (ar * (br * cr - bi * ci) - ai * (br * ci + bi * cr))
      (ar * (br * ci + bi * cr) + ai * (br * cr - bi * ci))
  congr 1 <;> ring

lemma gRat_one_mul (a : GaussianRat) : (1 : GaussianRat) * a = a := by
  rcases a with ⟨ar, ai⟩
  change GaussianRat.mk (1 * ar - 0 * ai) (1 * ai + 0 * ar) = ⟨ar, ai⟩
  congr 1 <;> ring

lemma gRat_mul_one (a : GaussianRat) : a * (1 : GaussianRat) = a := by
  rcases a with ⟨ar, ai⟩
  change GaussianRat.mk (ar * 1 - ai * 0) (ar * 0 + ai * 1) = ⟨ar, ai⟩
  congr 1 <;> ring

lemma gRat_foldl_mul_eq_listProd (l : List GaussianRat) (acc : GaussianRat) :
    l.foldl (· * ·) acc = acc * GaussianRat.listProd l := by
  induction l generalizing acc with
  | nil => simp [GaussianRat.listProd, gRat_mul_one]
  | cons g gs ih =>
    simp only [List.foldl_cons, GaussianRat.listProd, ih, gRat_mul_assoc]

def uZpowUnitSmall (g : GaussianRat) (z : ℤ) : GaussianRat :=
  if z == 0 then 1
  else if z == 1 then g
  else if z == -1 then g.conj
  else if z == 2 then g * g
  else if z == -2 then g.conj * g.conj
  else if z == 3 then g * (g * g)
  else if z == -3 then g.conj * (g.conj * g.conj)
  else 1

lemma natBitLen_mul_le' (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  have ha : a < 2 ^ natBitLen a := by unfold natBitLen; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have hb : b < 2 ^ natBitLen b := by unfold natBitLen; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  have hlt : a * b < 2 ^ (natBitLen a + natBitLen b) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hpos : 1 ≤ natBitLen a + natBitLen b := by have := natBitLen_pos a; omega
  exact natBitLen_le_of_lt_two_pow hpos hlt

lemma uZpowUnitSmall_eq (g : GaussianRat) (z : ℤ) (hz : z.natAbs ≤ 3) :
    uZpowUnitSmall g z = g.zpowUnit z := by
  have hcases : z = 0 ∨ z = 1 ∨ z = Int.negSucc 0 ∨ z = 2 ∨ z = Int.negSucc 1 ∨ z = 3 ∨ z = Int.negSucc 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [uZpowUnitSmall, GaussianRat.zpowUnit, GaussianRat.npow, gRat_one_mul, gRat_mul_assoc]

lemma uZpowUnitSmall_polyTM :
    PolyTM (encProd encGaussianRat encInt) encGaussianRat (fun p => uZpowUnitSmall p.1 p.2) := by
  let eIn := encProd encGaussianRat encInt
  have hg : PolyTM eIn encGaussianRat (fun p => p.1) := PolyTM.fst
  have hz : PolyTM eIn encInt (fun p => p.2) := PolyTM.snd
  have hgc : PolyTM eIn encGaussianRat (fun p => p.1.conj) := PolyTM.comp' hg PolyTM.gRatConj
  have hg2 : PolyTM eIn encGaussianRat (fun p => p.1 * p.1) := PolyTM.comp₂ hg hg PolyTM.gRatMul
  have hgc2 : PolyTM eIn encGaussianRat (fun p => p.1.conj * p.1.conj) := PolyTM.comp₂ hgc hgc PolyTM.gRatMul
  have hg3 : PolyTM eIn encGaussianRat (fun p => p.1 * (p.1 * p.1)) := PolyTM.comp₂ hg hg2 PolyTM.gRatMul
  have hgc3 : PolyTM eIn encGaussianRat (fun p => p.1.conj * (p.1.conj * p.1.conj)) := PolyTM.comp₂ hgc hgc2 PolyTM.gRatMul
  have h1 : PolyTM eIn encGaussianRat (fun _ => 1) := PolyTM.const eIn encGaussianRat 1
  have hEq (c : ℤ) : PolyTM eIn encBool (fun p => p.2 == c) := by
    have h := PolyTM.comp₂ hz (PolyTM.const eIn encInt c) PolyTM.intBeq
    exact h
  exact PolyTM.ite (hEq 0) h1
    (PolyTM.ite (hEq 1) hg
      (PolyTM.ite (hEq (-1)) hgc
        (PolyTM.ite (hEq 2) hg2
          (PolyTM.ite (hEq (-2)) hgc2
            (PolyTM.ite (hEq 3) hg3
              (PolyTM.ite (hEq (-3)) hgc3 h1))))))

lemma circuitAffineEqs_const_coeff_le_three (C : BoolCircuit) (accWire : Fin (C.numInputs + C.numGates))
    {n₀ : ℕ} (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates)) :
    ∀ eq ∈ circuitAffineEqs C accWire assign,
      eq.const.natAbs ≤ 3 ∧ ∀ i, (eq.coeffOf i).natAbs ≤ 3 := by
  intro eq heq
  have hl1 : eq.l1Norm ≤ 5 := circuitAffineEqs_l1Norm_le C accWire assign eq heq
  unfold circuitAffineEqs at heq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at heq
  rcases heq with (⟨k, rfl⟩ | rfl) | ⟨j, hj⟩
  · cases C.gates k with
    | const c =>
      refine ⟨by cases c <;> simp, fun i => ?_⟩
      unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
      split_ifs <;> simp
    | not s =>
      refine ⟨by simp, fun i => ?_⟩
      unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
      split_ifs <;> simp
    | and s₁ s₂ =>
      refine ⟨by simp, fun i => ?_⟩
      unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
      by_cases h1 : ((⟨s₁.1, by simp [circuitCodeAuxCount]; omega⟩ : Fin (circuitCodeAuxCount C + n₀)) == i) <;>
      by_cases h2 : ((⟨s₂.1, by simp [circuitCodeAuxCount]; omega⟩ : Fin (circuitCodeAuxCount C + n₀)) == i) <;>
      by_cases h3 : ((⟨C.numInputs + k.1, by simp [circuitCodeAuxCount]; omega⟩ : Fin (circuitCodeAuxCount C + n₀)) == i) <;>
      by_cases h4 : ((⟨C.numInputs + C.numGates + k.1, by simp [circuitCodeAuxCount]; omega⟩ : Fin (circuitCodeAuxCount C + n₀)) == i) <;>
      simp only [h1, h2, h3, h4, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;>
      (try simp only [beq_iff_eq, Fin.ext_iff] at h1 h2 h3 h4) <;>
      (try (have := s₁.2; have := s₂.2; have := k.2; omega)) <;>
      simp
  · refine ⟨by simp, fun i => ?_⟩
    unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  · cases ha : assign j with
    | unassigned => simp [ha] at hj
    | fixedZero =>
      simp only [ha, List.mem_singleton] at hj; subst hj
      refine ⟨by simp, fun i => ?_⟩
      unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
      split_ifs <;> simp
    | wire idx =>
      simp only [ha, List.mem_singleton] at hj; subst hj
      refine ⟨by simp, fun i => ?_⟩
      unfold AffineEq.coeffOf; simp only [List.filter_cons, List.filter_nil]
      split_ifs <;> simp

lemma affineEqs_sublist_bitLen_le {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (hM : 1 ≤ M)
    (l : List (AffineEq n × ℕ)) (z : AffineEq n → ℤ)
    (hl : ∀ p ∈ l, (z p.1).natAbs ≤ 5 ∧ p.2 < eqs.length) :
    let δ := affineEqsDelta eqs M
    let g := GaussianRat.listProd <|
      l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (z eq)
    gaussianRatBitLen g ≤
      4 * (l.length * (10 * (natBitLen (4 * M * affineEqsScale eqs) + 4 * eqs.length + 2) + 2) + 1) + 2 := by
  intro δ g
  have hunit : g.normSq = 1 := by
    apply GaussianRat.listProd_normSq
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨eq, h⟩, _, rfl⟩
    exact GaussianRat.normSq_zpowUnit (GaussianRat.normSq_cayley _) _
  set S0 := 4 * M * affineEqsScale eqs
  have hS0_pos : 0 < S0 := by
    have hs : 1 ≤ affineEqsScale eqs := by unfold affineEqsScale; omega
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hM) hs
  have hden : ∃ D : ℕ, HasCommonDen g D ∧
      natBitLen D ≤ l.length * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 := by
    clear hunit
    induction l with
    | nil => exact ⟨1, hasCommonDen_one, by simp [natBitLen]⟩
    | cons p ps ih =>
      rcases hl p (List.mem_cons_self ..) with ⟨hzp, hhp⟩
      rcases ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) with ⟨D₂, hD₂, hbl₂⟩
      set qh := S0 * 16 ^ p.2
      have hqh_pos : 0 < qh := Nat.mul_pos hS0_pos (by positivity)
      have hdiv_eq : δ / (16 : ℚ) ^ p.2 = 1 / (qh : ℚ) := by
        unfold δ affineEqsDelta; dsimp only [qh, S0]; push_cast; ring
      have hcd1 : HasCommonDen ((GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)).zpowUnit (z p.1))
          ((qh ^ 2 + 1) ^ (z p.1).natAbs) := by
        rw [hdiv_eq]
        exact hasCommonDen_zpowUnit (hasCommonDen_cayley_unit_inv qh hqh_pos) (z p.1)
      refine ⟨(qh ^ 2 + 1) ^ (z p.1).natAbs * D₂, hasCommonDen_mul hcd1 hD₂, ?_⟩
      have hbl_qh : natBitLen qh ≤ natBitLen S0 + 4 * eqs.length + 1 := by
        have h1 := natBitLen_mul_le' S0 (16 ^ p.2)
        have h16 : 16 ^ p.2 = 2 ^ (4 * p.2) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        rw [h16, natBitLen_two_pow] at h1
        dsimp only [qh]; rw [h16]; omega
      have hbl_sq1 : natBitLen (qh ^ 2 + 1) ≤ 2 * (natBitLen S0 + 4 * eqs.length + 2) := by
        have h1 := natBitLen_add_le' (qh ^ 2) 1
        have h2 := natBitLen_mul_le' qh qh
        rw [← pow_two] at h2
        have h1bl : natBitLen 1 = 1 := by simp [natBitLen]
        omega
      have hbl_pow : natBitLen ((qh ^ 2 + 1) ^ (z p.1).natAbs) ≤
          10 * (natBitLen S0 + 4 * eqs.length + 2) + 1 := by
        have h1 := natBitLen_pow_le (qh ^ 2 + 1) (z p.1).natAbs
        have h2 : (z p.1).natAbs * natBitLen (qh ^ 2 + 1) ≤
            5 * (2 * (natBitLen S0 + 4 * eqs.length + 2)) := Nat.mul_le_mul hzp hbl_sq1
        omega
      have hmul := natBitLen_mul_le' ((qh ^ 2 + 1) ^ (z p.1).natAbs) D₂
      simp only [List.length_cons]
      have hring : (ps.length + 1) * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 =
          ps.length * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 +
          (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) := by ring
      omega
  rcases hden with ⟨D, hD, hblD⟩
  have hgb := gaussianRatBitLen_unit_of_hasCommonDen hunit hD
  omega

/-- Shorthand for the equation list of `compileWeakRowSystem S`. -/
private def wrsEqs (S : WeakRowSystem) : List (AffineEq (compileWeakRowSystem S).n) :=
  let M := chooseM S
  let r := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := r.1
  let L := bitWidth S M
  let T_off := 2 ^ (L + 2) * countTerms (fullSched S) * (10 ^ 7 * (2 * (compileWeakRowSystem S).n + 2))
  let origLevels := buildOrigLevels S M T_off C_ext.numWires r.2
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires r.2).length
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires r.2
  let assign : Fin n₀ → WireAssign C_ext.numWires := fun i => (origLevels[i.1]'(by omega)).assign
  let accExt : Fin C_ext.numWires :=
    ⟨S.accWire.1, by
      rcases compileSchedCircuit_spec S (chooseM_ge_four S) S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
      exact hext.lt_numWires S.accWire.2⟩
  circuitAffineEqs C_ext accExt assign

private lemma wrsEqs_bounds (S : WeakRowSystem) :
    (wrsEqs S).length ≤ (compileWeakRowSystem S).n + 1 ∧
    natBitLen (4 * chooseM S * affineEqsScale (wrsEqs S)) ≤
      chooseK S + 6 * (compileWeakRowSystem S).n + 20 := by
  set r := compileSchedCircuit S (chooseM S) S.circuit (fullSched S)
  set C_ext := r.1
  set n₀ := (buildOrigLevels S (chooseM S) 1 C_ext.numWires r.2).length
  have hlen_le : (wrsEqs S).length ≤ (compileWeakRowSystem S).n + 1 := by
    have h1 : (wrsEqs S).length ≤ C_ext.numGates + 1 + n₀ := by
      unfold wrsEqs
      exact circuitAffineEqs_length_le _ _ _
    have hn_eq := compileWeakRowSystem_n_eq S
    unfold circuitCodeAuxCount at hn_eq
    change (compileWeakRowSystem S).n = C_ext.numInputs + C_ext.numGates + C_ext.numGates + n₀ at hn_eq
    omega
  refine ⟨hlen_le, ?_⟩
  have hsc : affineEqsScale (wrsEqs S) ≤ 1 + 6 * (wrsEqs S).length := by
    unfold affineEqsScale
    have hsum : ((wrsEqs S).map AffineEq.l1Norm).sum ≤ (wrsEqs S).length * 6 := by
      have hall : ∀ eq ∈ wrsEqs S, eq.l1Norm ≤ 6 := fun eq heq => by
        unfold wrsEqs at heq; exact le_trans (circuitAffineEqs_l1Norm_le _ _ _ _ heq) (by omega)
      generalize wrsEqs S = l at hall ⊢
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hall e (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        omega
    omega
  have hbl_sc : natBitLen (affineEqsScale (wrsEqs S)) ≤ 6 * (compileWeakRowSystem S).n + 10 := by
    unfold natBitLen
    have := Nat.log_le_self 2 (affineEqsScale (wrsEqs S))
    omega
  have hbl_4M : natBitLen (4 * chooseM S) ≤ chooseK S + 5 := by
    have h1 := natBitLen_mul_le' 4 (chooseM S)
    have h4 : natBitLen 4 = 3 := by decide
    have hM : natBitLen (chooseM S) = chooseK S + 1 := by unfold chooseM; exact natBitLen_two_pow _
    omega
  have hmul := natBitLen_mul_le' (4 * chooseM S) (affineEqsScale (wrsEqs S))
  omega

private lemma wrs_gaussProd_enc_le (P : Polynomial ℕ) (x : BoundedWRS P)
    (l : List (AffineEq (compileWeakRowSystem x.1).n × ℕ))
    (z : AffineEq (compileWeakRowSystem x.1).n → ℤ)
    (hl_len : l.length ≤ (wrsEqs x.1).length)
    (hl : ∀ p ∈ l, (z p.1).natAbs ≤ 5 ∧ p.2 < (wrsEqs x.1).length) :
    let δ := affineEqsDelta (wrsEqs x.1) (chooseM x.1)
    let g := GaussianRat.listProd <|
      l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (z eq)
    (encGaussianRat g).length ≤ 1000 * ((wrsPolyM0 P).eval (encBoundedWRS P x).length) ^ 2 + 10000 := by
  intro δ g
  have hM : 1 ≤ chooseM x.1 := le_trans (by norm_num) (chooseM_ge_four x.1)
  have hgb := affineEqs_sublist_bitLen_le (wrsEqs x.1) (chooseM x.1) hM l z hl
  have henc := encGaussianRat_length_le g
  rcases wrsEqs_bounds x.1 with ⟨heqLen, hblS0⟩
  have hM0 := wrs_M0_bound P x
  set M0 := (wrsPolyM0 P).eval (encBoundedWRS P x).length
  have h1 : l.length ≤ M0 := by omega
  have h2 : natBitLen (4 * chooseM x.1 * affineEqsScale (wrsEqs x.1)) + 4 * (wrsEqs x.1).length + 2 ≤ 12 * M0 := by
    omega
  have hmul : l.length * (10 * (natBitLen (4 * chooseM x.1 * affineEqsScale (wrsEqs x.1)) + 4 * (wrsEqs x.1).length + 2) + 2) ≤
      M0 * (10 * (12 * M0) + 2) := Nat.mul_le_mul h1 (by omega)
  have hM0_pos : 100 ≤ M0 := by omega
  nlinarith [pow_two M0]

lemma wrs_cayleys_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encGaussianRat)
      (fun x =>
        let eqs := wrsEqs x.1
        let δ := affineEqsDelta eqs (chooseM x.1)
        eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)) := by
  let eW := encBoundedWRS P
  let eSt := encCat encNat (encList encGaussianRat)
  let step : ℚ → (ℕ × List GaussianRat) → UAffineEq → (ℕ × List GaussianRat) := fun δ st _ =>
    let g := GaussianRat.cayley (δ / (st.1 : ℚ))
    (16 * st.1, g :: st.2)
  have hStep : PolyTM (encProd encRat (encProd eSt encUAffineEq)) eSt (fun p => step p.1 p.2.1 p.2.2) := by
    let eIn := encProd encRat (encProd eSt encUAffineEq)
    have hδ : PolyTM eIn encRat (fun p => p.1) := PolyTM.fst
    have hst : PolyTM eIn eSt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
    have hp16 : PolyTM eIn encNat (fun p => p.2.1.1) := PolyTM.comp' hst (PolyTM.fst_cat splitEncNat)
    have hcs : PolyTM eIn (encList encGaussianRat) (fun p => p.2.1.2) := PolyTM.comp' hst (PolyTM.snd_cat splitEncNat)
    have hg : PolyTM eIn encGaussianRat (fun p => GaussianRat.cayley (p.1 / (p.2.1.1 : ℚ))) :=
      PolyTM.comp' (PolyTM.comp₂ hδ (PolyTM.comp' hp16 PolyTM.ratOfNat) PolyTM.ratDiv) PolyTM.gRatCayley
    exact PolyTM.concat (PolyTM.comp' hp16 (PolyTM.natMulConst 16)) (PolyTM.comp₂ hg hcs (PolyTM.listCons encGaussianRat))
  have hStepInv : ∀ (δ : ℚ) (l : List UAffineEq),
      let r := l.foldl (step δ) (1, [])
      r.1 = 16 ^ l.length ∧
      r.2.reverse = l.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h) := by
    intro δ l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rcases ih with ⟨h1, h2⟩
      rw [h1]
      refine ⟨by simp [pow_succ, mul_comm], ?_⟩
      have hza : (xs ++ [a]).zipIdx = xs.zipIdx ++ [(a, xs.length)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_zipIdx, List.length_append, List.length_singleton] at h1
          by_cases hi : i < xs.length
          · rw [List.getElem_append_left (by simp; omega)]
            simp [List.getElem_append_left hi]
          · have hie : i = xs.length := by omega
            subst hie
            rw [List.getElem_append_right (by simp)]
            simp
      rw [List.reverse_cons, h2, hza]
      simp [List.map_append]
  let B : Polynomial ℕ := Polynomial.C 3000 * (wrsPolyM0 P) ^ 3 + Polynomial.C 20000 * (wrsPolyM0 P) + Polynomial.C 20000
  have hFold := PolyTM.listFoldl_on (ea := encRat) (es := eSt) (encA := encUAffineEq) (eg := eW)
    splitEncUAffineEq (wrs_delta_polyTM P) (PolyTM.const eW eSt (1, [])) (wrs_eqs_polyTM P) hStep B (fun x k hk => ?_)
  · have hRev := PolyTM.comp' (PolyTM.comp' hFold (PolyTM.snd_cat splitEncNat)) (PolyTM.listReverse splitEncGaussianRat)
    refine PolyTM.of_eq (fun x => ?_) hRev
    change (((wrsEqs x.1).map uAffineEqOf).foldl (step (affineEqsDelta (wrsEqs x.1) (chooseM x.1))) (1, [])).2.reverse = _
    rw [(hStepInv (affineEqsDelta (wrsEqs x.1) (chooseM x.1)) ((wrsEqs x.1).map uAffineEqOf)).2]
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  · -- Intermediate state size bound at step `k ≤ eqs.length`
    set S := x.1
    set eqs := wrsEqs S
    set δ := affineEqsDelta eqs (chooseM S)
    set M0 := (wrsPolyM0 P).eval (encBoundedWRS P x).length
    have hM0 := wrs_M0_bound P x
    rcases wrsEqs_bounds S with ⟨heqLen, _⟩
    set pref := ((eqs.map uAffineEqOf).take k)
    have hpref_len : pref.length ≤ eqs.length := by simp [pref]
    set r := pref.foldl (step δ) (1, [])
    rcases hStepInv δ pref with ⟨hp16, hrev⟩
    have hp16_enc : (encNat r.1).length ≤ 8 * M0 + 4 := by
      dsimp only [r]; rw [hp16]
      have h16 : 16 ^ pref.length = 2 ^ (4 * pref.length) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [h16]
      have h1 := encNat_length_le (2 ^ (4 * pref.length))
      rw [natBitLen_two_pow] at h1
      have hpl : pref.length ≤ M0 := by dsimp only [M0, eqs, S] at *; omega
      omega
    have hcs_enc : (encList encGaussianRat r.2).length ≤ M0 * (1000 * M0 ^ 2 + 10001) + 1 := by
      dsimp only [r]; rw [← encList_length_reverse, hrev]
      have h1 := encList_length_le_of_forall encGaussianRat
        (pref.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)) (1000 * M0 ^ 2 + 10000) (fun g hg => by
        rw [List.mem_map] at hg
        rcases hg with ⟨⟨_, h⟩, hmem, rfl⟩
        have hh_lt : h < eqs.length := by
          rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
          simp only [List.length_zipIdx] at hi
          simp only [List.getElem_zipIdx, zero_add] at heq
          have hi2 : i = h := congrArg Prod.snd heq
          omega
        have hsingleton := wrs_gaussProd_enc_le P x [(eqs[h]'hh_lt, h)] (fun _ => 1)
          (by change 1 ≤ eqs.length; omega)
          (fun p hp => by simp at hp; subst hp; exact ⟨by decide, hh_lt⟩)
        simpa [GaussianRat.listProd, GaussianRat.zpowUnit, GaussianRat.npow, gRat_mul_one, gRat_one_mul, δ, eqs, S] using hsingleton)
      rw [List.length_map, List.length_zipIdx] at h1
      have hpl : pref.length ≤ M0 := by
        have h1' : pref.length ≤ (wrsEqs x.1).length := hpref_len
        have h2' : (wrsEqs x.1).length ≤ (compileWeakRowSystem x.1).n + 1 := heqLen
        have h3' : (compileWeakRowSystem x.1).n + chooseK x.1 + (encBoundedWRS P x).length + 100 ≤ M0 := hM0
        omega
      have hmul : pref.length * (1000 * M0 ^ 2 + 10000 + 1) ≤ M0 * (1000 * M0 ^ 2 + 10001) :=
        Nat.mul_le_mul hpl (by omega)
      have hadd : 1000 * M0 ^ 2 + 10000 + 1 = 1000 * M0 ^ 2 + 10001 := by ring
      have h1' : (encList encGaussianRat (pref.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h))).length ≤
          pref.length * (1000 * M0 ^ 2 + 10000 + 1) + 1 := h1
      nlinarith [h1', hmul, hadd]
    have hlen_st : (eSt r).length = (encNat r.1).length + (encList encGaussianRat r.2).length := by
      simp [eSt, encCat]
    have hB : B.eval (encBoundedWRS P x).length = 3000 * M0 ^ 3 + 20000 * M0 + 20000 := by simp [B, M0]
    change (eSt r).length ≤ B.eval (encBoundedWRS P x).length
    rw [hlen_st, hB]
    have hM0_pos : 100 ≤ M0 := by omega
    nlinarith [pow_two M0, pow_succ M0 2]

lemma wrs_tau0_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encGaussianRat (fun x => (compileWeakRowSystem x.1).tau0) := by
  let eW := encBoundedWRS P
  let eItem := encCat encInt encGaussianRat
  let sItem : HasPolySplitter eItem := splitEncInt.append splitEncGaussianRat
  -- Build `items = eqs.zipIdx.map fun (eq, h) => (eq.1, cayleys.getD h 1)`
  have hItems : PolyTM eW (encList eItem)
      (fun x =>
        let eqs := (wrsEqs x.1).map uAffineEqOf
        let cs := (wrsEqs x.1).zipIdx.map fun (_, h) => GaussianRat.cayley (affineEqsDelta (wrsEqs x.1) (chooseM x.1) / (16 : ℚ) ^ h)
        eqs.zipIdx.map fun p => (p.1.1, cs.getD p.2 1)) := by
    have hMap : PolyTM (encProd (encList encGaussianRat) (encCat encUAffineEq encNat)) eItem
        (fun q => (q.2.1.1, q.1.getD q.2.2 1)) := by
      let eQ := encProd (encList encGaussianRat) (encCat encUAffineEq encNat)
      have hc : PolyTM eQ encInt (fun q => q.2.1.1) :=
        PolyTM.comp' (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncUAffineEq)) (PolyTM.fst_cat splitEncInt)
      have hi : PolyTM eQ encNat (fun q => q.2.2) :=
        PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncUAffineEq)
      have hg : PolyTM eQ encGaussianRat (fun q => q.1.getD q.2.2 1) :=
        PolyTM.comp₂ PolyTM.fst hi (PolyTM.listGetD splitEncGaussianRat 1)
      exact PolyTM.concat hc hg
    exact PolyTM.comp'
      (PolyTM.pair (wrs_cayleys_polyTM P) (PolyTM.comp' (wrs_eqs_polyTM P) (PolyTM.listZipIdx splitEncUAffineEq)))
      (PolyTM.listMap (f := fun cs p => (p.1.1, cs.getD p.2 1)) (splitEncUAffineEq.append splitEncNat) hMap)
  let eU : Unit → List Bool := fun _ => []
  have hStep : PolyTM (encProd eU (encProd encGaussianRat eItem)) encGaussianRat
      (fun p => p.2.1 * uZpowUnitSmall p.2.2.2 p.2.2.1) := by
    let eIn := encProd eU (encProd encGaussianRat eItem)
    have hacc : PolyTM eIn encGaussianRat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
    have hit : PolyTM eIn eItem (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
    have hc : PolyTM eIn encInt (fun p => p.2.2.1) := PolyTM.comp' hit (PolyTM.fst_cat splitEncInt)
    have hg : PolyTM eIn encGaussianRat (fun p => p.2.2.2) := PolyTM.comp' hit (PolyTM.snd_cat splitEncInt)
    exact PolyTM.comp₂ hacc (PolyTM.comp₂ hg hc uZpowUnitSmall_polyTM) PolyTM.gRatMul
  -- Helper: `items` equals the exact list of `(eq.const, cayley (δ / 16^h))`
  have hItems_eq : ∀ (S : WeakRowSystem),
      let eqs := wrsEqs S
      let δ := affineEqsDelta eqs (chooseM S)
      let cs := eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)
      ((eqs.map uAffineEqOf).zipIdx.map fun p => (p.1.1, cs.getD p.2 1)) =
        eqs.zipIdx.map fun (eq, h) => (eq.const, GaussianRat.cayley (δ / (16 : ℚ) ^ h)) := by
    intro S
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_zipIdx] at h1
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add, uAffineEqOf,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
  let B : Polynomial ℕ := Polynomial.C 1000 * (wrsPolyM0 P) ^ 2 + Polynomial.C 10000
  have hFold := PolyTM.listFoldl_on (ea := eU) (es := encGaussianRat) (encA := eItem) (eg := eW)
    sItem (PolyTM.const eW eU ()) (PolyTM.const eW encGaussianRat 1) hItems hStep B (fun x k hk => ?_)
  · refine PolyTM.of_eq (fun x => ?_) hFold
    dsimp only
    rw [hItems_eq x.1]
    set eqs := wrsEqs x.1
    set δ := affineEqsDelta eqs (chooseM x.1)
    have hfold_eq : ∀ (l : List (AffineEq (compileWeakRowSystem x.1).n × ℕ)),
        (∀ p ∈ l, p.1 ∈ eqs) →
        (l.map fun (eq, h) => (eq.const, GaussianRat.cayley (δ / (16 : ℚ) ^ h))).foldl
          (fun acc it => acc * uZpowUnitSmall it.2 it.1) 1 =
        GaussianRat.listProd (l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit eq.const) := by
      intro l hl
      rw [List.foldl_map]
      have hcongr : ∀ (acc : GaussianRat),
          l.foldl (fun acc p => acc * uZpowUnitSmall (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)) p.1.const) acc =
          (l.map fun p => (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)).zpowUnit p.1.const).foldl (· * ·) acc := by
        induction l with
        | nil => intro acc; rfl
        | cons p ps ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons]
          have hc3 := (circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (hl p (List.mem_cons_self ..))).1
          rw [uZpowUnitSmall_eq _ _ hc3]
          exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
      rw [hcongr 1, gRat_foldl_mul_eq_listProd, gRat_one_mul]
    rw [hfold_eq eqs.zipIdx (fun p hp => mem_of_mem_zipIdx hp)]
    rfl
  · -- Intermediate size bound for `tau0` fold
    set S := x.1
    set eqs := wrsEqs S
    set δ := affineEqsDelta eqs (chooseM S)
    rw [hItems_eq S, ← List.map_take]
    set pref := eqs.zipIdx.take k
    have hpref_mem : ∀ p ∈ pref, p.1 ∈ eqs ∧ p.2 < eqs.length := by
      intro p hp
      have hmem := List.mem_of_mem_take hp
      refine ⟨mem_of_mem_zipIdx hmem, ?_⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, zero_add] at heq
      have : i = p.2 := congrArg Prod.snd heq
      omega
    have hfold_eq : (pref.map fun (eq, h) => (eq.const, GaussianRat.cayley (δ / (16 : ℚ) ^ h))).foldl
        (fun acc it => acc * uZpowUnitSmall it.2 it.1) 1 =
        GaussianRat.listProd (pref.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit eq.const) := by
      rw [List.foldl_map]
      have hcongr : ∀ (l : List (AffineEq (compileWeakRowSystem S).n × ℕ)) (acc : GaussianRat),
          (∀ p ∈ l, p.1 ∈ eqs) →
          l.foldl (fun acc p => acc * uZpowUnitSmall (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)) p.1.const) acc =
          (l.map fun p => (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)).zpowUnit p.1.const).foldl (· * ·) acc := by
        intro l; induction l with
        | nil => intro acc _; rfl
        | cons p ps ih =>
          intro acc hl
          simp only [List.foldl_cons, List.map_cons]
          have hc3 := (circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (hl p (List.mem_cons_self ..))).1
          rw [uZpowUnitSmall_eq _ _ hc3]
          exact ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [hcongr pref 1 (fun p hp => (hpref_mem p hp).1), gRat_foldl_mul_eq_listProd, gRat_one_mul]
    dsimp only
    rw [hfold_eq]
    have hbd := wrs_gaussProd_enc_le P x pref AffineEq.const (by simp [pref, eqs, S])
      (fun p hp => ⟨le_trans (circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (hpref_mem p hp).1).1 (by omega),
        (hpref_mem p hp).2⟩)
    simpa [B, δ, eqs, S] using hbd

lemma wrs_taus_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) (encList encGaussianRat)
      (fun x => List.ofFn (compileWeakRowSystem x.1).tau) := by
  let eW := encBoundedWRS P
  let eAct := encOption (encCat encInt encGaussianRat)
  let sAct : HasPolySplitter eAct := splitEncOption (splitEncInt.append splitEncGaussianRat)
  -- Helper: `uAffineEqCoeffOf` is `PolyTM`
  have hCoeffOf : PolyTM (encProd encNat encUAffineEq) encInt (fun p => uAffineEqCoeffOf p.2 p.1) := by
    let eTerm := encCat encNat encInt
    have hTermStep : PolyTM (encProd encNat eTerm) encInt (fun q => if q.2.1 == q.1 then q.2.2 else 0) :=
      PolyTM.ite (PolyTM.comp₂ (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncNat)) PolyTM.fst PolyTM.natBeq)
        (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncNat))
        (PolyTM.const (encProd encNat eTerm) encInt 0)
    have hMap := PolyTM.comp'
      (PolyTM.pair PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncInt)))
      (PolyTM.listMap (f := fun i p => if p.1 == i then p.2 else 0) (splitEncNat.append splitEncInt) hTermStep)
    exact PolyTM.comp' hMap PolyTM.listSumInt
  -- Build flat action list: for each i ∈ List.range n, emit (eqs.zipIdx.map fun (eq, h) => some (uAffineEqCoeffOf eq i, cs.getD h 1)) ++ [none]
  have hRangeN : PolyTM eW (encList encNat) (fun x => List.range (compileWeakRowSystem x.1).n) :=
    PolyTM.listRange (wrs_n_polyTM P) (wrsPolyM0 P) (fun x => by have := wrs_M0_bound P x; dsimp only [eW]; omega)
  have hEqCs : PolyTM eW (encList (encCat encUAffineEq encGaussianRat))
      (fun x =>
        let eqs := (wrsEqs x.1).map uAffineEqOf
        let cs := (wrsEqs x.1).zipIdx.map fun (_, h) => GaussianRat.cayley (affineEqsDelta (wrsEqs x.1) (chooseM x.1) / (16 : ℚ) ^ h)
        eqs.zipIdx.map fun p => (p.1, cs.getD p.2 1)) := by
    have hMap : PolyTM (encProd (encList encGaussianRat) (encCat encUAffineEq encNat)) (encCat encUAffineEq encGaussianRat)
        (fun q => (q.2.1, q.1.getD q.2.2 1)) :=
      PolyTM.concat (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncUAffineEq))
        (PolyTM.comp₂ PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncUAffineEq)) (PolyTM.listGetD splitEncGaussianRat 1))
    exact PolyTM.comp'
      (PolyTM.pair (wrs_cayleys_polyTM P) (PolyTM.comp' (wrs_eqs_polyTM P) (PolyTM.listZipIdx splitEncUAffineEq)))
      (PolyTM.listMap (f := fun cs p => (p.1, cs.getD p.2 1)) (splitEncUAffineEq.append splitEncNat) hMap)
  have hRowActs : PolyTM (encProd (encList (encCat encUAffineEq encGaussianRat)) encNat) (encList eAct)
      (fun p => (p.1.map fun ec => some (uAffineEqCoeffOf ec.1 p.2, ec.2)) ++ [none]) := by
    have hOne : PolyTM (encProd encNat (encCat encUAffineEq encGaussianRat)) eAct
        (fun q => some (uAffineEqCoeffOf q.2.1 q.1, q.2.2)) :=
      PolyTM.comp'
        (PolyTM.concat
          (PolyTM.comp₂ PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncUAffineEq)) hCoeffOf)
          (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncUAffineEq)))
        (PolyTM.some (encCat encInt encGaussianRat))
    have hMap := PolyTM.comp' (PolyTM.pair PolyTM.snd PolyTM.fst)
      (PolyTM.listMap (f := fun (i : ℕ) (ec : UAffineEq × GaussianRat) => some (uAffineEqCoeffOf ec.1 i, ec.2))
        (splitEncUAffineEq.append splitEncGaussianRat) hOne)
    exact PolyTM.comp₂ hMap (PolyTM.const _ (encList eAct) [none]) (PolyTM.listAppend eAct)
  have hActs := PolyTM.comp' (PolyTM.pair hEqCs hRangeN)
    (PolyTM.listFlatMap (f := fun (ecs : List (UAffineEq × GaussianRat)) (i : ℕ) =>
        (ecs.map fun ec => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none])
      splitEncNat hRowActs)
  -- Fold over `hActs` with state `(tausRev : List GaussianRat, curAcc : GaussianRat)` starting at `([], 1)`
  let eSt := encCat (encList encGaussianRat) encGaussianRat
  let eU : Unit → List Bool := fun _ => []
  let step : (List GaussianRat × GaussianRat) → Option (ℤ × GaussianRat) → (List GaussianRat × GaussianRat)
    | (ts, cur), none => (cur :: ts, 1)
    | (ts, cur), some (c, g) => (ts, cur * uZpowUnitSmall g c)
  have hStep : PolyTM (encProd eU (encProd eSt eAct)) eSt (fun p => step p.2.1 p.2.2) := by
    let eIn := encProd eU (encProd eSt eAct)
    have hst : PolyTM eIn eSt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
    have hts : PolyTM eIn (encList encGaussianRat) (fun p => p.2.1.1) :=
      PolyTM.comp' hst (PolyTM.fst_cat (splitEncList splitEncGaussianRat))
    have hcur : PolyTM eIn encGaussianRat (fun p => p.2.1.2) :=
      PolyTM.comp' hst (PolyTM.snd_cat (splitEncList splitEncGaussianRat))
    have hact : PolyTM eIn eAct (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
    have hIsSome : PolyTM eIn encBool (fun p => p.2.2.isSome) :=
      PolyTM.comp' hact (PolyTM.isSome (encCat encInt encGaussianRat))
    have hCG : PolyTM eIn (encCat encInt encGaussianRat) (fun p => p.2.2.getD (0, 1)) :=
      PolyTM.comp' hact (PolyTM.optionGetD (encCat encInt encGaussianRat) (0, 1))
    have hc : PolyTM eIn encInt (fun p => (p.2.2.getD (0, 1)).1) := PolyTM.comp' hCG (PolyTM.fst_cat splitEncInt)
    have hg : PolyTM eIn encGaussianRat (fun p => (p.2.2.getD (0, 1)).2) := PolyTM.comp' hCG (PolyTM.snd_cat splitEncInt)
    have hBrSome : PolyTM eIn eSt (fun p => (p.2.1.1, p.2.1.2 * uZpowUnitSmall (p.2.2.getD (0, 1)).2 (p.2.2.getD (0, 1)).1)) :=
      PolyTM.concat hts (PolyTM.comp₂ hcur (PolyTM.comp₂ hg hc uZpowUnitSmall_polyTM) PolyTM.gRatMul)
    have hBrNone : PolyTM eIn eSt (fun p => (p.2.1.2 :: p.2.1.1, 1)) :=
      PolyTM.concat (PolyTM.comp₂ hcur hts (PolyTM.listCons encGaussianRat)) (PolyTM.const eIn encGaussianRat 1)
    refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hIsSome hBrSome hBrNone)
    rcases p with ⟨_, ⟨⟨ts, cur⟩, act⟩⟩
    rcases act with _ | ⟨c, g⟩ <;> rfl
  -- Helper: folding `rowActs` for a list of indices `is`
  have hRowFold : ∀ (S : WeakRowSystem) (i : Fin (compileWeakRowSystem S).n) (ts : List GaussianRat),
      let eqs := wrsEqs S
      let δ := affineEqsDelta eqs (chooseM S)
      let cs := eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)
      let ecs : List (UAffineEq × GaussianRat) := (eqs.map uAffineEqOf).zipIdx.map fun p => (p.1, cs.getD p.2 1)
      ((ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i.1, ec.2)) ++ [none]).foldl step (ts, (1 : GaussianRat)) =
        ((compileWeakRowSystem S).tau i :: ts, (1 : GaussianRat)) := by
    intro S i ts
    set eqs := wrsEqs S
    set δ := affineEqsDelta eqs (chooseM S)
    set cs := eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)
    have hecs : ((eqs.map uAffineEqOf).zipIdx.map fun p => (p.1, cs.getD p.2 1)) =
        eqs.zipIdx.map fun (eq, h) => (uAffineEqOf eq, GaussianRat.cayley (δ / (16 : ℚ) ^ h)) := by
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.length_map, List.length_zipIdx] at h1
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add,
          List.getD_eq_getElem?_getD, List.getElem?_map, cs]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp
    dsimp only
    rw [hecs, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_map, List.foldl_map]
    have hinner : ∀ (l : List (AffineEq (compileWeakRowSystem S).n × ℕ)) (cur : GaussianRat),
        (∀ p ∈ l, p.1 ∈ eqs) →
        l.foldl (fun s p => step s (some (uAffineEqCoeffOf (uAffineEqOf p.1) i.1, GaussianRat.cayley (δ / (16 : ℚ) ^ p.2))))
          (ts, cur) =
        (ts, cur * GaussianRat.listProd (l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (eq.coeffOf i))) := by
      intro l; induction l with
      | nil => intro cur _; simp [GaussianRat.listProd, gRat_mul_one]
      | cons p ps ih =>
        intro cur hl
        simp only [List.foldl_cons, step, List.map_cons, GaussianRat.listProd]
        rw [uAffineEqCoeffOf_eq p.1 i]
        have hc3 := (circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (hl p (List.mem_cons_self ..))).2 i
        rw [uZpowUnitSmall_eq (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)) (p.1.coeffOf i) hc3]
        rw [ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)), gRat_mul_assoc]
    have hin := hinner eqs.zipIdx 1 (fun p hp => mem_of_mem_zipIdx hp)
    rw [gRat_one_mul] at hin
    change step (eqs.zipIdx.foldl (fun s p => step s (some (uAffineEqCoeffOf (uAffineEqOf p.1) i.1, GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)))) (ts, (1 : GaussianRat))) none = _
    rw [hin]
    rfl
  let B : Polynomial ℕ := Polynomial.C 3000 * (wrsPolyM0 P) ^ 3 + Polynomial.C 20000 * (wrsPolyM0 P) + Polynomial.C 20000
  have hFold := PolyTM.listFoldl_on (ea := eU) (es := eSt) (encA := eAct) (eg := eW)
    sAct (PolyTM.const eW eU ()) (PolyTM.const eW eSt ([], 1)) hActs hStep B (fun x k hk => ?_)
  · have hRes := PolyTM.comp' (PolyTM.comp' hFold (PolyTM.fst_cat (splitEncList splitEncGaussianRat)))
      (PolyTM.listReverse splitEncGaussianRat)
    refine PolyTM.of_eq (fun x => ?_) hRes
    dsimp only
    set S := x.1
    set n := (compileWeakRowSystem S).n
    have hrange : ∀ (m : ℕ) (hm : m ≤ n),
        let eqs := wrsEqs S
        let δ := affineEqsDelta eqs (chooseM S)
        let cs := eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)
        let ecs : List (UAffineEq × GaussianRat) := (eqs.map uAffineEqOf).zipIdx.map fun p => (p.1, cs.getD p.2 1)
        ((List.range m).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).foldl step ([], (1 : GaussianRat)) =
          (((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩).reverse, (1 : GaussianRat)) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        dsimp only
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
        have hih := ih (by omega); dsimp only at hih
        rw [hih]
        have hrf := hRowFold S ⟨m, hm⟩ ((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩).reverse
        dsimp only at hrf
        rw [hrf]
        congr 1
        have hfr : ((List.finRange (m + 1)).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩) =
            ((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩) ++ [(compileWeakRowSystem S).tau ⟨m, hm⟩] := by
          apply List.ext_getElem
          · simp
          · intro j h1 h2
            simp only [List.length_map, List.length_finRange] at h1
            by_cases hj : j < m
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · have hje : j = m := by omega
              subst hje; rw [List.getElem_append_right (by simp)]; simp
        rw [hfr, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hrn := hrange n le_rfl; dsimp only at hrn
    change ((List.range n).flatMap fun i =>
      ((((wrsEqs S).map uAffineEqOf).zipIdx.map fun p =>
        (p.1, ((wrsEqs S).zipIdx.map fun (_, h) => GaussianRat.cayley (affineEqsDelta (wrsEqs S) (chooseM S) / (16 : ℚ) ^ h)).getD p.2 1)).map
          fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).foldl step ([], (1 : GaussianRat)) |>.1.reverse = _
    rw [hrn]
    simp only [List.reverse_reverse]
    apply List.ext_getElem
    · simp [n]
    · intro i h1 h2; simp
  · -- Intermediate state size bound at prefix `k` of the flat action list
    set S := x.1
    set n := (compileWeakRowSystem S).n
    set eqs := wrsEqs S
    set δ := affineEqsDelta eqs (chooseM S)
    set cs := eqs.zipIdx.map fun (_, h) => GaussianRat.cayley (δ / (16 : ℚ) ^ h)
    set ecs : List (UAffineEq × GaussianRat) := (eqs.map uAffineEqOf).zipIdx.map fun p => (p.1, cs.getD p.2 1)
    set M0 := (wrsPolyM0 P).eval (encBoundedWRS P x).length
    have hM0 := wrs_M0_bound P x
    rcases wrsEqs_bounds S with ⟨heqLen, _⟩
    set rowLen := eqs.length + 1
    have hrowLen_pos : 0 < rowLen := by omega
    have hrow_len : ∀ i : ℕ, ((ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length = rowLen := by
      intro i; simp [ecs, rowLen]
    -- Split `k = q * rowLen + rem` with `rem < rowLen`
    set q := k / rowLen
    set rem := k % rowLen
    have hk_eq : k = q * rowLen + rem := by rw [mul_comm]; exact (Nat.div_add_mod k rowLen).symm
    have hrem_lt : rem < rowLen := Nat.mod_lt k hrowLen_pos
    have hflat_len : ((List.range n).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length =
        n * rowLen := by
      rw [List.length_flatMap]
      have : ((List.range n).map fun i => ((ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length) =
          List.replicate n rowLen := by
        apply List.ext_getElem <;> simp [hrow_len]
      rw [this, List.sum_replicate, smul_eq_mul]
    have hq_le : q ≤ n := by
      have hk' : k ≤ ((List.range n).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length := hk
      rw [hflat_len] at hk'
      exact Nat.div_le_of_le_mul (by rwa [mul_comm] at hk')
    -- Every complete block `j < q` produces `tau j`, and the partial block `q` (if `q < n`) processes `rem ≤ eqs.length` equations!
    have htake_split :
        (((List.range n).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).take k) =
        ((List.range q).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]) ++
        (if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []) := by
      have hlen_q : ((List.range q).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length =
          q * rowLen := by
        rw [List.length_flatMap]
        have : ((List.range q).map fun i => ((ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length) =
            List.replicate q rowLen := by
          apply List.ext_getElem <;> simp [hrow_len]
        rw [this, List.sum_replicate, smul_eq_mul]
      by_cases hqn : q < n
      · rw [if_pos hqn]
        have hrange_split : List.range n = List.range q ++ q :: (List.range (n - q - 1)).map (q + 1 + ·) := by
          apply List.ext_getElem
          · simp; omega
          · intro j h1 h2
            simp only [List.getElem_range]
            by_cases hj : j < q
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_range]
              by_cases hjq : j = q
              · subst hjq; simp
              · rw [List.getElem_cons]
                split_ifs with h0
                · omega
                · simp; omega
        conv_lhs => rw [hrange_split, List.flatMap_append, List.flatMap_cons, hk_eq]
        rw [List.take_append, hlen_q, Nat.add_sub_cancel_left, List.take_of_length_le (by rw [hlen_q]; omega)]
        congr 1
        have hle_rem : rem ≤ (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).length := by
          simp only [List.length_map, ecs, List.length_zipIdx]
          dsimp only [rowLen] at hrem_lt; omega
        rw [List.take_append_of_le_length (by simp only [List.length_append, List.length_singleton]; omega)]
        rw [List.take_append_of_le_length hle_rem]
      · rw [if_neg hqn, List.append_nil]
        have hqe : q = n := by omega
        have hrem0 : rem = 0 := by
          have hk' : k ≤ ((List.range n).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).length := hk
          rw [hflat_len] at hk'
          have : q * rowLen + rem ≤ n * rowLen := hk_eq ▸ hk'
          rw [hqe] at this; omega
        rw [hk_eq, hrem0, add_zero, hqe, List.take_of_length_le (by rw [hflat_len])]
    -- Fold result on the complete blocks `0 .. q-1`
    have hcomplete : ∀ (m : ℕ) (hm : m ≤ n),
        ((List.range m).flatMap fun i => (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).foldl step ([], (1 : GaussianRat)) =
        (((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩).reverse, (1 : GaussianRat)) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append, ih (by omega)]
        have hrf := hRowFold S ⟨m, hm⟩ ((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩).reverse
        dsimp only at hrf
        rw [hrf]
        congr 1
        have hfr : ((List.finRange (m + 1)).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩) =
            ((List.finRange m).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩) ++ [(compileWeakRowSystem S).tau ⟨m, hm⟩] := by
          apply List.ext_getElem
          · simp
          · intro j h1 h2
            simp only [List.length_map, List.length_finRange] at h1
            by_cases hj : j < m
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · have hje : j = m := by omega
              subst hje; rw [List.getElem_append_right (by simp)]; simp
        rw [hfr, List.reverse_append, List.reverse_singleton, List.singleton_append]
    change (eSt ((((List.range n).flatMap fun i =>
      (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 i, ec.2)) ++ [none]).take k).foldl step ([], (1 : GaussianRat)))).length ≤
      B.eval (encBoundedWRS P x).length
    rw [htake_split, List.foldl_append, hcomplete q hq_le]
    set ts := ((List.finRange q).map fun i => (compileWeakRowSystem S).tau ⟨i.1, by omega⟩).reverse
    have hts_enc : (encList encGaussianRat ts).length ≤ M0 * (1000 * M0 ^ 2 + 10001) + 1 := by
      have h1 := encList_length_le_of_forall encGaussianRat ts (1000 * M0 ^ 2 + 10000) (fun g hg => by
        simp only [ts, List.mem_reverse, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨j, rfl⟩
        have hj_lt : j.1 < (compileWeakRowSystem x.1).n := by
          have := j.2; have : q ≤ (compileWeakRowSystem x.1).n := hq_le; omega
        have hbd := wrs_gaussProd_enc_le P x eqs.zipIdx (fun eq => eq.coeffOf ⟨j.1, hj_lt⟩) (by simp [eqs, S])
          (fun p hp => by
            have hmem := mem_of_mem_zipIdx hp
            have hh : p.2 < eqs.length := by
              rcases List.mem_iff_getElem.mp hp with ⟨idx, hi, heq⟩
              simp only [List.length_zipIdx] at hi; simp only [List.getElem_zipIdx, zero_add] at heq
              have : idx = p.2 := congrArg Prod.snd heq; omega
            exact ⟨le_trans ((circuitAffineEqs_const_coeff_le_three _ _ _ p.1 hmem).2 _ ) (by omega), hh⟩)
        exact hbd)
      have hts_len : ts.length ≤ M0 := by
        simp only [ts, List.length_reverse, List.length_map, List.length_finRange]
        have hq' : q ≤ (compileWeakRowSystem x.1).n := hq_le
        have hM' : (compileWeakRowSystem x.1).n + chooseK x.1 + (encBoundedWRS P x).length + 100 ≤ M0 := hM0
        omega
      have hmul : ts.length * (1000 * M0 ^ 2 + 10000 + 1) ≤ M0 * (1000 * M0 ^ 2 + 10001) :=
        Nat.mul_le_mul hts_len (by omega)
      have hadd : 1000 * M0 ^ 2 + 10000 + 1 = 1000 * M0 ^ 2 + 10001 := by ring
      have h1' : (encList encGaussianRat ts).length ≤ ts.length * (1000 * M0 ^ 2 + 10000 + 1) + 1 := h1
      nlinarith [h1', hmul, hadd]
    have hcur_enc : (encGaussianRat ((if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []).foldl step (ts, (1 : GaussianRat))).2).length ≤
        1000 * M0 ^ 2 + 10000 ∧
        ((if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []).foldl step (ts, (1 : GaussianRat))).1 = ts := by
      split_ifs with hqn
      · have hecs : ecs = eqs.zipIdx.map fun (eq, h) => (uAffineEqOf eq, GaussianRat.cayley (δ / (16 : ℚ) ^ h)) := by
          apply List.ext_getElem
          · simp [ecs]
          · intro j h1 h2
            simp only [ecs, List.length_map, List.length_zipIdx] at h1
            simp only [ecs, List.getElem_map, List.getElem_zipIdx, zero_add,
              List.getD_eq_getElem?_getD, List.getElem?_map, cs]
            rw [List.getElem?_eq_getElem (by simp; omega)]
            simp
        rw [hecs, List.map_map, ← List.map_take, List.foldl_map]
        set pref := eqs.zipIdx.take rem
        have hinner : ∀ (l : List (AffineEq (compileWeakRowSystem S).n × ℕ)) (cur : GaussianRat),
            (∀ p ∈ l, p.1 ∈ eqs) →
            l.foldl (fun s p => step s (some (uAffineEqCoeffOf (uAffineEqOf p.1) q, GaussianRat.cayley (δ / (16 : ℚ) ^ p.2))))
              (ts, cur) =
            (ts, cur * GaussianRat.listProd (l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (eq.coeffOf ⟨q, hqn⟩))) := by
          intro l; induction l with
          | nil => intro cur _; simp [GaussianRat.listProd, gRat_mul_one]
          | cons p ps ih =>
            intro cur hl
            simp only [List.foldl_cons, step, List.map_cons, GaussianRat.listProd]
            have hcf : uAffineEqCoeffOf (uAffineEqOf p.1) q = p.1.coeffOf ⟨q, hqn⟩ := uAffineEqCoeffOf_eq p.1 ⟨q, hqn⟩
            rw [hcf]
            have hc3 := (circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (hl p (List.mem_cons_self ..))).2 ⟨q, hqn⟩
            rw [uZpowUnitSmall_eq (GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)) (p.1.coeffOf ⟨q, hqn⟩) hc3]
            rw [ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr)), gRat_mul_assoc]
        have hin := hinner pref 1 (fun p hp => mem_of_mem_zipIdx (List.mem_of_mem_take hp))
        rw [gRat_one_mul] at hin
        change (encGaussianRat (pref.foldl (fun s p => step s (some (uAffineEqCoeffOf (uAffineEqOf p.1) q, GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)))) (ts, (1 : GaussianRat))).2).length ≤ _ ∧
          (pref.foldl (fun s p => step s (some (uAffineEqCoeffOf (uAffineEqOf p.1) q, GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)))) (ts, (1 : GaussianRat))).1 = ts
        rw [hin]
        refine ⟨?_, rfl⟩
        exact wrs_gaussProd_enc_le P x pref (fun eq => eq.coeffOf ⟨q, hqn⟩) (by simp [pref, eqs, S])
          (fun p hp => by
            have hmem := List.mem_of_mem_take hp
            have hh : p.2 < eqs.length := by
              rcases List.mem_iff_getElem.mp hmem with ⟨idx, hi, heq⟩
              simp only [List.length_zipIdx] at hi; simp only [List.getElem_zipIdx, zero_add] at heq
              have : idx = p.2 := congrArg Prod.snd heq; omega
            exact ⟨le_trans ((circuitAffineEqs_const_coeff_le_three _ _ _ p.1 (mem_of_mem_zipIdx hmem)).2 _) (by omega), hh⟩)
      · simp only [List.foldl_nil]
        refine ⟨?_, trivial⟩
        have h1 : (encGaussianRat 1).length ≤ 2 * gaussianRatBitLen 1 + 8 := encGaussianRat_length_le 1
        have hgb1 : gaussianRatBitLen 1 ≤ 20 := by
          unfold gaussianRatBitLen ratBitLen intBitLen natBitLen; decide
        omega
    have hlen_st : (eSt ((if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []).foldl step (ts, (1 : GaussianRat)))).length =
        (encList encGaussianRat ((if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []).foldl step (ts, (1 : GaussianRat))).1).length +
        (encGaussianRat ((if q < n then (ecs.map fun ec : UAffineEq × GaussianRat => some (uAffineEqCoeffOf ec.1 q, ec.2)).take rem else []).foldl step (ts, (1 : GaussianRat))).2).length := by
      simp [eSt, encCat]
    rw [hlen_st, hcur_enc.2]
    have hB : B.eval (encBoundedWRS P x).length = 3000 * M0 ^ 3 + 20000 * M0 + 20000 := by simp [B, M0]
    rw [hB]
    have hM0_pos : 100 ≤ M0 := by
      have h3' : (compileWeakRowSystem x.1).n + chooseK x.1 + (encBoundedWRS P x).length + 100 ≤ M0 := hM0
      omega
    have hmul_eq : M0 * (1000 * M0 ^ 2 + 10001) = 1000 * M0 ^ 3 + 10001 * M0 := by ring
    have hsq_le : 1000 * M0 ^ 2 ≤ 1000 * M0 ^ 3 := by
      have h1 : M0 ^ 2 ≤ M0 ^ 2 * M0 := Nat.le_mul_of_pos_right _ (by omega)
      rw [← pow_succ] at h1
      exact Nat.mul_le_mul_left 1000 h1
    have hts' : (encList encGaussianRat ts).length ≤ 1000 * M0 ^ 3 + 10001 * M0 + 1 := by omega
    have hcur' := hcur_enc.1
    omega

private lemma encodePairedReturnWord_compileWordAt (S : WeakRowSystem) (M : ℕ) (hM : 4 ≤ M) :
    let W := compileWordAt S M hM
    let r := compileSchedCircuit S M S.circuit (fullSched S)
    let n_aux := circuitCodeAuxCount r.1
    let n₀ := (buildOrigLevels S M 1 r.1.numWires r.2).length
    let L := bitWidth S M
    let T_off := 2 ^ (L + 2) * countTerms (fullSched S) * (10 ^ 7 * (2 * (n_aux + n₀) + 2))
    let origLevels := buildOrigLevels S M T_off r.1.numWires r.2
    let eFwdPair := encCat encURatMotion encURatMotion
    encodePairedReturnWord W =
      encNat W.n ++
      encList eFwdPair (List.replicate n_aux ((1, 0), (1, 0)) ++ (origLevels.map uLevelSpecOf).map Prod.fst) ++
      encGaussianRat W.tau0 ++
      encList encGaussianRat (List.ofFn W.tau) ++
      encList encBool (List.replicate n_aux false ++ (origLevels.map uLevelSpecOf).map (fun lvl => lvl.2.2)) := by
  intro W r n_aux n₀ L T_off origLevels eFwdPair
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 r.1.numWires r.2
  have hWn : W.n = n_aux + n₀ := rfl
  have hfwd_eq : ∀ (i : Fin W.n),
      W.fwd i false = (if h : i.1 < n_aux then idMotion else (origLevels[i.1 - n_aux]'(by omega)).fwdFalse) ∧
      W.fwd i true = (if h : i.1 < n_aux then idMotion else (origLevels[i.1 - n_aux]'(by omega)).fwdTrue) := fun i => by
    constructor <;> (unfold W compileWordAt; dsimp only; by_cases hi : i.1 < n_aux <;> simp [hi, origLevels, T_off, L, n_aux, n₀, r])
  have hmk_eq : ∀ (i : Fin W.n),
      decide (i ∈ W.marked) = (if h : i.1 < n_aux then false else (origLevels[i.1 - n_aux]'(by omega)).isMarked) := fun i => by
    unfold W compileWordAt; dsimp only
    by_cases hi : i.1 < n_aux
    · simp [hi, n_aux, r]
    · have hge : n_aux ≤ i.1 := by omega
      simp [hi, hge, origLevels, T_off, L, n_aux, n₀, r]
  unfold encodePairedReturnWord encFinFun
  congr 1; congr 1; congr 1
  · congr 1
    have hfwd_list : List.ofFn (fun i : Fin W.n =>
        ((((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d)) : URatMotion × URatMotion)) =
        List.replicate n_aux ((1, 0), (1, 0)) ++ (origLevels.map uLevelSpecOf).map Prod.fst := by
      apply List.ext_getElem
      · simp [hWn, hlen]
      · intro i h1 h2
        simp only [List.length_ofFn] at h1
        simp only [List.getElem_ofFn]
        rcases hfwd_eq ⟨i, h1⟩ with ⟨hF, hT⟩
        rw [hF, hT]
        by_cases hi : i < n_aux
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_replicate, idMotion]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.length_replicate, List.getElem_map, uLevelSpecOf]
    have hfwd_enc :
        encList (fun i : Fin W.n => encRatMotion (W.fwd i false) ++ encRatMotion (W.fwd i true)) (List.ofFn fun i => i) =
        encList eFwdPair (List.ofFn fun i : Fin W.n =>
          (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d))) := by
      have h1 : (List.ofFn fun i : Fin W.n => (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d))) =
          (List.ofFn fun i : Fin W.n => i).map (fun i => (((W.fwd i false).v, (W.fwd i false).d), ((W.fwd i true).v, (W.fwd i true).d))) := by
        rw [List.map_ofFn]; rfl
      rw [h1]
      generalize List.ofFn (fun i : Fin W.n => i) = ls
      induction ls with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, encList, ih]
        rfl
    rw [hfwd_enc, hfwd_list]
  · have hmk_list : List.ofFn (fun i : Fin W.n => decide (i ∈ W.marked)) =
        List.replicate n_aux false ++ (origLevels.map uLevelSpecOf).map (fun lvl => lvl.2.2) := by
      apply List.ext_getElem
      · simp [hWn, hlen]
      · intro i h1 h2
        simp only [List.length_ofFn] at h1
        simp only [List.getElem_ofFn, hmk_eq ⟨i, h1⟩]
        by_cases hi : i < n_aux
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_replicate]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.length_replicate, List.getElem_map, uLevelSpecOf]
    have hmk_enc :
        encList (fun i : Fin W.n => encBool (decide (i ∈ W.marked))) (List.ofFn fun i => i) =
        encList encBool (List.ofFn fun i : Fin W.n => decide (i ∈ W.marked)) := by
      have h1 : (List.ofFn fun i : Fin W.n => decide (i ∈ W.marked)) =
          (List.ofFn fun i : Fin W.n => i).map (fun i => decide (i ∈ W.marked)) := by
        rw [List.map_ofFn]; rfl
      rw [h1]
      generalize List.ofFn (fun i : Fin W.n => i) = ls
      induction ls with
      | nil => rfl
      | cons a as ih => simp [encList, ih]
    rw [hmk_enc, hmk_list]

/-- Deliverable 2 (bounded form): `compileWeakRowSystem` is in `PolyTM` whenever `S.circuit.numInputs`
is polynomially bounded in `|encodeWeakRowSystem S|`. -/
theorem compileWeakRowSystem_polyTM_of_bound (P : Polynomial ℕ) :
    PolyTM (encBoundedWRS P) encodePairedReturnWord (fun x => compileWeakRowSystem x.1) := by
  let eW := encBoundedWRS P
  let eFwdPair := encCat encURatMotion encURatMotion
  have hnAux_le : ∀ x : BoundedWRS P,
      circuitCodeAuxCount (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1 ≤
        (wrsPolyM0 P).eval (encBoundedWRS P x).length := fun x => by
    have h1 := wrs_M0_bound P x
    have h2 := compileWeakRowSystem_n_eq x.1
    omega
  -- 1. fwd pairs list
  have hAuxFwds : PolyTM eW (encList eFwdPair)
      (fun x => List.replicate (circuitCodeAuxCount (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1)
        ((1, 0), (1, 0))) :=
    PolyTM.listReplicate_on (wrs_nAux_polyTM P) (PolyTM.const eW eFwdPair ((1, 0), (1, 0))) (wrsPolyM0 P) hnAux_le
  have hOrigFwds : PolyTM eW (encList eFwdPair)
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        ((buildOrigLevels x.1 (chooseM x.1) T_off r.1.numWires r.2).map uLevelSpecOf).map Prod.fst) :=
    PolyTM.comp' (wrs_origLevels_polyTM P)
      (PolyTM.listMap0 splitEncULevelSpec (PolyTM.fst_cat (splitEncURatMotion.append splitEncURatMotion)))
  have hFwds := PolyTM.comp₂ hAuxFwds hOrigFwds (PolyTM.listAppend eFwdPair)
  -- 2. marked bools list
  have hAuxMarked : PolyTM eW (encList encBool)
      (fun x => List.replicate (circuitCodeAuxCount (compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)).1) false) :=
    PolyTM.listReplicate_on (wrs_nAux_polyTM P) (PolyTM.const eW encBool false) (wrsPolyM0 P) hnAux_le
  have hOrigMarked : PolyTM eW (encList encBool)
      (fun x =>
        let r := compileSchedCircuit x.1 (chooseM x.1) x.1.circuit (fullSched x.1)
        let L := bitWidth x.1 (chooseM x.1)
        let T_off := 2 ^ (L + 2) * countTerms (fullSched x.1) * (10 ^ 7 * (2 * (compileWeakRowSystem x.1).n + 2))
        ((buildOrigLevels x.1 (chooseM x.1) T_off r.1.numWires r.2).map uLevelSpecOf).map (fun lvl => lvl.2.2)) :=
    PolyTM.comp' (wrs_origLevels_polyTM P)
      (PolyTM.listMap0 splitEncULevelSpec
        (PolyTM.comp' (PolyTM.snd_cat (splitEncURatMotion.append splitEncURatMotion)) (PolyTM.snd_cat splitEncUWireAssign)))
  have hMarked := PolyTM.comp₂ hAuxMarked hOrigMarked (PolyTM.listAppend encBool)
  -- 3. Concatenate all 5 fields matching `encodePairedReturnWord`
  have hFull := PolyTM.concat
    (PolyTM.concat (PolyTM.concat (PolyTM.concat (wrs_n_polyTM P) hFwds) (wrs_tau0_polyTM P)) (wrs_taus_polyTM P))
    hMarked
  obtain ⟨m⟩ := hFull
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
  have hm := m.outputsFun x
  have henc := encodePairedReturnWord_compileWordAt x.1 (chooseM x.1) (chooseM_ge_four x.1)
  dsimp only at henc
  simpa [compileWeakRowSystem, encCat] using (henc.symm ▸ hm)

end CompileWeakRowSystemPolyTM

/-! ## Section 2A: Untyped `CircuitBuilder` Primitives on `UCirc` -/

section CBPrimitives

/-- Convert a `CircuitBuilder` into our reversed-gate-list `UCirc`. -/
def uCircOfCB {numInputs : ℕ} (cb : CircuitBuilder numInputs) : UCirc :=
  (numInputs, cb.gates.size, cb.gates.toList.reverse)

lemma uCircOfCB_toBoolCircuit {numInputs : ℕ} (cb : CircuitBuilder numInputs) :
    uCircOfBoolCircuit cb.toBoolCircuit = uCircOfCB cb := by
  unfold uCircOfBoolCircuit uCircOfCB CircuitBuilder.toBoolCircuit
  dsimp only
  congr 1; congr 1
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Array.getElem_toList]
    have hgt : ∀ (k : ℕ) (g : RawGate) (hwf), gateToRaw (CircuitBuilder.RawGate.toGate (numInputs := numInputs) (k := k) g hwf) = g := by
      intro _ g _; cases g <;> rfl
    exact hgt _ _ _

lemma uCircOfCB_pushGate {numInputs : ℕ} (cb : CircuitBuilder numInputs) (g : RawGate)
    (hwf : match g with | .const _ => True | .not s => s < cb.numWires | .and s₁ s₂ => s₁ < cb.numWires ∧ s₂ < cb.numWires) :
    uPushGate (uCircOfCB cb) g = (uCircOfCB (cb.pushGate g hwf).1, (cb.pushGate g hwf).2) := by
  unfold uPushGate uCircOfCB CircuitBuilder.pushGate CircuitBuilder.numWires
  simp [Array.toList_push]

lemma uCircOfCB_mkConst {numInputs : ℕ} (cb : CircuitBuilder numInputs) (b : Bool) :
    uConst (uCircOfCB cb) b = (uCircOfCB (cb.mkConst b).cb', (cb.mkConst b).wire) := by
  unfold uConst CircuitBuilder.mkConst
  exact uCircOfCB_pushGate cb (.const b) trivial

lemma uCircOfCB_mkNot {numInputs : ℕ} (cb : CircuitBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin numInputs → Bool) → Bool} (hspec : ∀ w, cb.eval w s hs = spec w) :
    uNot (uCircOfCB cb) s = (uCircOfCB (cb.mkNot s hs hspec).cb', (cb.mkNot s hs hspec).wire) := by
  unfold uNot CircuitBuilder.mkNot
  have hlt : s < uNumWires (uCircOfCB cb) := hs
  simp only [hlt, ↓reduceIte]
  exact uCircOfCB_pushGate cb (.not s) hs

lemma uCircOfCB_mkAnd {numInputs : ℕ} (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    uAnd (uCircOfCB cb) s₁ s₂ =
      (uCircOfCB (cb.mkAnd s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb', (cb.mkAnd s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).wire) := by
  unfold uAnd CircuitBuilder.mkAnd
  have hlt : s₁ < uNumWires (uCircOfCB cb) ∧ s₂ < uNumWires (uCircOfCB cb) := ⟨hs₁, hs₂⟩
  simp only [hlt, and_self, ↓reduceIte]
  exact uCircOfCB_pushGate cb (.and s₁ s₂) ⟨hs₁, hs₂⟩

lemma uCircOfCB_mkOr {numInputs : ℕ} (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    uOr (uCircOfCB cb) s₁ s₂ =
      (uCircOfCB (cb.mkOr s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb', (cb.mkOr s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).wire) := by
  unfold uOr CircuitBuilder.mkOr
  dsimp only
  rw [uCircOfCB_mkNot, uCircOfCB_mkNot, uCircOfCB_mkAnd, uCircOfCB_mkNot]

lemma uCircOfCB_mkMux {numInputs : ℕ} (cb : CircuitBuilder numInputs) (c t f : ℕ)
    (hc : c < cb.numWires) (ht : t < cb.numWires) (hf : f < cb.numWires)
    {sc st sf : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w) (hst : ∀ w, cb.eval w t ht = st w) (hsf : ∀ w, cb.eval w f hf = sf w) :
    uMux (uCircOfCB cb) c t f =
      (uCircOfCB (cb.mkMux c t f hc ht hf hsc hst hsf).cb', (cb.mkMux c t f hc ht hf hsc hst hsf).wire) := by
  unfold uMux CircuitBuilder.mkMux
  dsimp only
  rw [uCircOfCB_mkNot, uCircOfCB_mkAnd, uCircOfCB_mkAnd, uCircOfCB_mkOr]

/-- `CircuitBuilder.mkXor` mirror (7 gates: `or`, `and`, `not`, `and`). -/
def cbUXor (c : UCirc) (a b : ℕ) : UCirc × ℕ :=
  let o := uOr c a b
  let an := uAnd o.1 a b
  let na := uNot an.1 an.2
  uAnd na.1 o.2 na.2

lemma uCircOfCB_mkXor {numInputs : ℕ} (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    cbUXor (uCircOfCB cb) s₁ s₂ =
      (uCircOfCB (cb.mkXor s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb', (cb.mkXor s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).wire) := by
  unfold cbUXor CircuitBuilder.mkXor
  dsimp only
  rw [uCircOfCB_mkOr, uCircOfCB_mkAnd, uCircOfCB_mkNot, uCircOfCB_mkAnd]

lemma cbUXor_polyTM :
    PolyTM (encProd encUCirc (encProd encNat encNat)) (encProd encUCirc encNat)
      (fun p => cbUXor p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd encNat encNat)
  have hc : PolyTM eIn encUCirc (fun p => p.1) := PolyTM.fst
  have ha : PolyTM eIn encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM eIn encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have ho := PolyTM.comp' (PolyTM.pair hc (PolyTM.pair ha hb)) uOr_polyTM
  have han := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of ho) (PolyTM.pair ha hb)) uAnd_polyTM
  have hna := PolyTM.comp' han uNot_polyTM
  exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hna) (PolyTM.pair (PolyTM.snd_of ho) (PolyTM.snd_of hna))) uAnd_polyTM

lemma cbUXor_enc_le (c : UCirc) (a b : ℕ) :
    (cbUXor c a b).1.1 = c.1 ∧ (cbUXor c a b).1.2.1 = c.2.1 + 7 ∧
    (cbUXor c a b).2 = c.1 + c.2.1 + 6 ∧
    (encUCirc (cbUXor c a b).1).length ≤ (encUCirc c).length + 28 * natBitLen (uNumWires c + 7) + 98 := by
  unfold cbUXor; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := uOr_enc_le c a b
  obtain ⟨h2a, h2b, _, h2e⟩ := uAnd_enc_le (uOr c a b).1 a b
  obtain ⟨h3a, h3b, _, h3e⟩ := uNot_enc_le (uAnd (uOr c a b).1 a b).1 (uAnd (uOr c a b).1 a b).2
  obtain ⟨h4a, h4b, h4w, h4e⟩ := uAnd_enc_le (uNot (uAnd (uOr c a b).1 a b).1 (uAnd (uOr c a b).1 a b).2).1
    (uOr c a b).2 (uNot (uAnd (uOr c a b).1 a b).1 (uAnd (uOr c a b).1 a b).2).2
  have hn1 : natBitLen (uNumWires c + 4) ≤ natBitLen (uNumWires c + 7) := natBitLen_mono' (by omega)
  have hn2 : natBitLen (uNumWires (uOr c a b).1) ≤ natBitLen (uNumWires c + 7) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires (uAnd (uOr c a b).1 a b).1) ≤ natBitLen (uNumWires c + 7) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn4 : natBitLen (uNumWires (uNot (uAnd (uOr c a b).1 a b).1 (uAnd (uOr c a b).1 a b).2).1) ≤
      natBitLen (uNumWires c + 7) := natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- `CircuitBuilder.mkIff` mirror (8 gates: `cbUXor` + `uNot`). -/
def cbUIff (c : UCirc) (a b : ℕ) : UCirc × ℕ :=
  let x := cbUXor c a b
  uNot x.1 x.2

lemma uCircOfCB_mkIff {numInputs : ℕ} (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    cbUIff (uCircOfCB cb) s₁ s₂ =
      (uCircOfCB (cb.mkIff s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb', (cb.mkIff s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).wire) := by
  unfold cbUIff CircuitBuilder.mkIff
  dsimp only
  rw [uCircOfCB_mkXor, uCircOfCB_mkNot]

lemma cbUIff_polyTM :
    PolyTM (encProd encUCirc (encProd encNat encNat)) (encProd encUCirc encNat)
      (fun p => cbUIff p.1 p.2.1 p.2.2) :=
  PolyTM.comp' cbUXor_polyTM uNot_polyTM

lemma cbUIff_enc_le (c : UCirc) (a b : ℕ) :
    (cbUIff c a b).1.1 = c.1 ∧ (cbUIff c a b).1.2.1 = c.2.1 + 8 ∧
    (cbUIff c a b).2 = c.1 + c.2.1 + 7 ∧
    (encUCirc (cbUIff c a b).1).length ≤ (encUCirc c).length + 32 * natBitLen (uNumWires c + 8) + 112 := by
  unfold cbUIff; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := cbUXor_enc_le c a b
  obtain ⟨h2a, h2b, h2w, h2e⟩ := uNot_enc_le (cbUXor c a b).1 (cbUXor c a b).2
  have hn1 : natBitLen (uNumWires c + 7) ≤ natBitLen (uNumWires c + 8) := natBitLen_mono' (by omega)
  have hn2 : natBitLen (uNumWires (cbUXor c a b).1) ≤ natBitLen (uNumWires c + 8) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma uFoldPush_shift {α : Type} (step : UCirc → α → UCirc × ℕ) (l : List α) (u : UCirc) (acc : List ℕ) :
    l.foldl (fun (s : UCirc × List ℕ) x => let r := step s.1 x; (r.1, r.2 :: s.2)) (u, acc) =
      ((l.foldl (fun (s : UCirc × List ℕ) x => let r := step s.1 x; (r.1, r.2 :: s.2)) (u, [])).1,
       (l.foldl (fun (s : UCirc × List ℕ) x => let r := step s.1 x; (r.1, r.2 :: s.2)) (u, [])).2 ++ acc) := by
  induction l generalizing u acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih _ (_ :: acc), ih _ [_]]
    simp [List.append_assoc]

lemma uCircOfCB_mkConstVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W v : ℕ) :
    uConstNat (uCircOfCB cb) W v =
      (uCircOfCB (cb.mkConstVec W v).cb', List.ofFn (cb.mkConstVec W v).wires) := by
  have hfold : ∀ (m : ℕ) (c0 : UCirc) (n start : ℕ),
      uConstNat c0 m (n / 2 ^ start) =
        let r := (List.range m).foldl (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 (n.testBit (start + i))
          (r0.1, r0.2 :: acc.2)) (c0, [])
        (r.1, r.2.reverse) := by
    intro m; induction m with
    | zero => intro c0 n start; simp [uConstNat]
    | succ m ihm =>
      intro c0 n start
      rw [uConstNat, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hbit0 : (n / 2 ^ start).testBit 0 = n.testBit start := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]; simp
      have hdiv : n / 2 ^ start / 2 = n / 2 ^ (start + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hbit0, hdiv, ihm (uConst c0 (n.testBit start)).1 n (start + 1)]
      have hfn : (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 (n.testBit (start + (i + 1))); (r0.1, r0.2 :: acc.2)) =
          (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 (n.testBit (start + 1 + i)); (r0.1, r0.2 :: acc.2)) := by
        funext acc i
        have : start + (i + 1) = start + 1 + i := by omega
        rw [this]
      rw [hfn]
      simp only [add_zero]
      have hsh := uFoldPush_shift (fun u i => uConst u (n.testBit (start + 1 + i))) (List.range m)
        (uConst c0 (n.testBit start)).1 [(uConst c0 (n.testBit start)).2]
      dsimp only at hsh ⊢
      rw [hsh]
      simp
  have hmv : ∀ (m : ℕ),
      (uCircOfCB (cb.mkVecOfBits m (fun i _ => v.testBit i.1) (fun i c' => c'.mkConst (v.testBit i.1))).1.1,
       List.ofFn (cb.mkVecOfBits m (fun i _ => v.testBit i.1) (fun i c' => c'.mkConst (v.testBit i.1))).1.2) =
        let r := (List.range m).foldl (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 (v.testBit i)
          (r0.1, r0.2 :: acc.2)) (uCircOfCB cb, [])
        (r.1, r.2.reverse) := by
    intro m; induction m with
    | zero => simp [CircuitBuilder.mkVecOfBits]
    | succ m ihm =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [CircuitBuilder.mkVecOfBits]
      have h1 := congrArg Prod.fst ihm
      have h2 := congrArg Prod.snd ihm
      dsimp only at h1 h2
      rw [← h1, uCircOfCB_mkConst]
      refine Prod.ext rfl ?_
      rw [List.reverse_cons, ← h2]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_ofFn]; rfl
        · have hie : i = m := by omega
          subst hie
          rw [List.getElem_append_right (by simp)]
          simp only [lt_irrefl, ↓reduceDIte, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
          rfl
  have h0 := hfold W (uCircOfCB cb) v 0
  simp only [pow_zero, Nat.div_one, zero_add] at h0
  rw [h0, ← hmv W]
  rfl

lemma uCircOfCB_mkMuxVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool} (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    uMuxVec (uCircOfCB cb) c (List.ofFn a) (List.ofFn b) =
      (uCircOfCB (cb.mkMuxVec W c hc hsc a b ha hb hsa hsb).cb',
       List.ofFn (cb.mkMuxVec W c hc hsc a b ha hb hsa hsb).wires) := by
  have hfold : ∀ (xs ys : List ℕ) (u : UCirc), xs.length = ys.length →
      uMuxVec u c xs ys =
        let r := (xs.zip ys).foldl (fun (acc : UCirc × List ℕ) p =>
          let r0 := uMux acc.1 c p.1 p.2; (r0.1, r0.2 :: acc.2)) (u, [])
        (r.1, r.2.reverse) := by
    intro xs; induction xs with
    | nil => intro ys u hlen; cases ys <;> simp_all [uMuxVec]
    | cons x xs ih =>
      intro ys u hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [uMuxVec, List.headD_cons, List.tail_cons, List.zip_cons_cons, List.foldl_cons]
        rw [ih ys (uMux u c x y).1 (by simp at hlen; exact hlen)]
        have hsh := uFoldPush_shift (fun u0 (p : ℕ × ℕ) => uMux u0 c p.1 p.2) (xs.zip ys) (uMux u c x y).1 [(uMux u c x y).2]
        dsimp only at hsh ⊢
        rw [hsh]
        simp
  have hgo : ∀ (k : ℕ) (hk : k ≤ W),
      (uCircOfCB (CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k hk).1.1,
       List.ofFn (CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k hk).1.2) =
        let r := ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)).foldl
          (fun (acc : UCirc × List ℕ) p => let r0 := uMux acc.1 c p.1 p.2; (r0.1, r0.2 :: acc.2))
          (uCircOfCB cb, [])
        (r.1, r.2.reverse) := by
    intro k; induction k with
    | zero => intro _; simp [CircuitBuilder.mkMuxVec.go]
    | succ k ih =>
      intro hk
      have hmap : ((List.finRange (k + 1)).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) =
          ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) ++ [(a ⟨k, hk⟩, b ⟨k, hk⟩)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange] at h1
          by_cases hi : i < k
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hie : i = k := by omega
            subst hie; rw [List.getElem_append_right (by simp)]; simp
      rw [hmap, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      dsimp only at h1 h2
      unfold CircuitBuilder.mkMuxVec.go
      dsimp only
      split
      rename_i cb1 ws1 ext1 lt1 cor1 hgo_eq
      rw [hgo_eq] at h1 h2
      dsimp only at h1 h2 ⊢
      rw [← h1]
      have hmux := uCircOfCB_mkMux cb1 c (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (Nat.lt_of_lt_of_le hc ext1.1) (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1)
        (fun w => by rw [ext1.2 w c hc, hsc]) (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
      rw [hmux]
      dsimp only
      refine Prod.ext rfl ?_
      rw [List.reverse_cons, ← h2]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rw [List.getElem_ofFn]
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_ofFn]
        · have hie : i = k := by omega
          subst hie
          rw [List.getElem_append_right (by simp)]
          simp only [lt_irrefl, ↓reduceDIte, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
  rw [hfold (List.ofFn a) (List.ofFn b) (uCircOfCB cb) (by simp)]
  have hzip : (List.ofFn a).zip (List.ofFn b) =
      (List.finRange W).map fun i => (a ⟨i.1, i.2⟩, b ⟨i.1, i.2⟩) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hzip, ← hgo W le_rfl]
  unfold CircuitBuilder.mkMuxVec
  split
  rename_i cbF wsF extF ltF corF hgoW
  rw [hgoW]

/-- `CircuitBuilder.mkFullAdder` mirror (20 gates). -/
def cbUFullAdder (c : UCirc) (a b cin : ℕ) : UCirc × ℕ × ℕ :=
  let r1 := cbUXor c a b
  let r2 := cbUXor r1.1 r1.2 cin
  let r3 := uAnd r2.1 a b
  let r4 := uAnd r3.1 r1.2 cin
  let r5 := uOr r4.1 r3.2 r4.2
  (r5.1, r2.2, r5.2)

lemma cbUFullAdder_polyTM :
    PolyTM (encProd encUCirc (encProd encNat (encProd encNat encNat)))
      (encProd encUCirc (encProd encNat encNat))
      (fun p => cbUFullAdder p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUCirc (encProd encNat (encProd encNat encNat))
  have hc : PolyTM eIn encUCirc (fun p => p.1) := PolyTM.fst
  have ha : PolyTM eIn encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM eIn encNat (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hcin : PolyTM eIn encNat (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hr1 := PolyTM.comp' (PolyTM.pair hc (PolyTM.pair ha hb)) cbUXor_polyTM
  have hr2 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr1) (PolyTM.pair (PolyTM.snd_of hr1) hcin)) cbUXor_polyTM
  have hr3 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr2) (PolyTM.pair ha hb)) uAnd_polyTM
  have hr4 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr1) hcin)) uAnd_polyTM
  have hr5 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4))) uOr_polyTM
  exact PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr5))

lemma cbUFullAdder_enc_le (c : UCirc) (a b cin : ℕ) :
    (cbUFullAdder c a b cin).1.1 = c.1 ∧ (cbUFullAdder c a b cin).1.2.1 = c.2.1 + 20 ∧
    (cbUFullAdder c a b cin).2.1 = c.1 + c.2.1 + 13 ∧
    (cbUFullAdder c a b cin).2.2 = c.1 + c.2.1 + 19 ∧
    (encUCirc (cbUFullAdder c a b cin).1).length ≤ (encUCirc c).length + 80 * natBitLen (uNumWires c + 20) + 280 := by
  unfold cbUFullAdder; dsimp only
  generalize hr1 : cbUXor c a b = r1
  generalize hr2 : cbUXor r1.1 r1.2 cin = r2
  generalize hr3 : uAnd r2.1 a b = r3
  generalize hr4 : uAnd r3.1 r1.2 cin = r4
  generalize hr5 : uOr r4.1 r3.2 r4.2 = r5
  obtain ⟨h1a, h1b, h1w, h1e⟩ := hr1 ▸ cbUXor_enc_le c a b
  obtain ⟨h2a, h2b, h2w, h2e⟩ := hr2 ▸ cbUXor_enc_le r1.1 r1.2 cin
  obtain ⟨h3a, h3b, h3w, h3e⟩ := hr3 ▸ uAnd_enc_le r2.1 a b
  obtain ⟨h4a, h4b, h4w, h4e⟩ := hr4 ▸ uAnd_enc_le r3.1 r1.2 cin
  obtain ⟨h5a, h5b, h5w, h5e⟩ := hr5 ▸ uOr_enc_le r4.1 r3.2 r4.2
  have hn1 : natBitLen (uNumWires c + 7) ≤ natBitLen (uNumWires c + 20) := natBitLen_mono' (by omega)
  have hn2 : natBitLen (uNumWires r1.1 + 7) ≤ natBitLen (uNumWires c + 20) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn3 : natBitLen (uNumWires r2.1) ≤ natBitLen (uNumWires c + 20) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn4 : natBitLen (uNumWires r3.1) ≤ natBitLen (uNumWires c + 20) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  have hn5 : natBitLen (uNumWires r4.1 + 4) ≤ natBitLen (uNumWires c + 20) :=
    natBitLen_mono' (by unfold uNumWires; omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma uCircOfCB_mkFullAdder {numInputs : ℕ} (cb : CircuitBuilder numInputs) (a b cin : ℕ)
    (ha : a < cb.numWires) (hb : b < cb.numWires) (hcin : cin < cb.numWires)
    {sa sb sc : (Fin numInputs → Bool) → Bool}
    (hsa : ∀ w, cb.eval w a ha = sa w) (hsb : ∀ w, cb.eval w b hb = sb w) (hsc : ∀ w, cb.eval w cin hcin = sc w) :
    cbUFullAdder (uCircOfCB cb) a b cin =
      let r := (cb.mkFullAdder a b cin ha hb hcin hsa hsb hsc).1
      (uCircOfCB r.1, r.2.1, r.2.2) := by
  unfold cbUFullAdder CircuitBuilder.mkFullAdder
  dsimp only
  rw [uCircOfCB_mkXor, uCircOfCB_mkXor, uCircOfCB_mkAnd, uCircOfCB_mkAnd, uCircOfCB_mkOr]

/-- Helper: `encUCirc` upper bound via `(encUCirc c).length + G * ...` for any `uCircWF` or direct growth. -/
def cbUAddVecWithCarry (c : UCirc) (a b : List ℕ) (cin : ℕ) : UCirc × List ℕ × ℕ :=
  let r := (a.zip b).foldl (fun (st : UCirc × List ℕ × ℕ) p =>
    let fa := cbUFullAdder st.1 p.1 p.2 st.2.2
    (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (c, [], cin)
  (r.1, r.2.1.reverse, r.2.2)

lemma cbUAddVecWithCarry_enc_le (c : UCirc) (a b : List ℕ) (cin : ℕ) :
    let r := cbUAddVecWithCarry c a b cin
    let L := min a.length b.length
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + 20 * L ∧ r.2.1.length = L ∧
    (∀ w ∈ r.2.1, w < uNumWires c + 20 * L) ∧
    (L = 0 ∧ r.2.2 = cin ∨ r.2.2 < uNumWires c + 20 * L) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + L * (80 * natBitLen (uNumWires c + 20 * L) + 280) := by
  unfold cbUAddVecWithCarry
  have hgen : ∀ (l : List (ℕ × ℕ)) (c0 : UCirc) (acc : List ℕ) (ci : ℕ),
      let r := l.foldl (fun (st : UCirc × List ℕ × ℕ) p =>
        let fa := cbUFullAdder st.1 p.1 p.2 st.2.2; (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (c0, acc, ci)
      r.1.1 = c0.1 ∧ r.1.2.1 = c0.2.1 + 20 * l.length ∧ r.2.1.length = acc.length + l.length ∧
      (∀ w ∈ r.2.1, w ∈ acc ∨ w < uNumWires c0 + 20 * l.length) ∧
      (l.length = 0 ∧ r.2.2 = ci ∨ r.2.2 < uNumWires c0 + 20 * l.length) ∧
      (encUCirc r.1).length ≤ (encUCirc c0).length + l.length * (80 * natBitLen (uNumWires c0 + 20 * l.length) + 280) := by
    intro l; induction l with
    | nil => intro c0 acc ci; exact ⟨rfl, rfl, rfl, fun w hw => Or.inl hw, Or.inl ⟨rfl, rfl⟩, by simp⟩
    | cons p ps ih =>
      intro c0 acc ci
      dsimp only
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨h1a, h1b, h1s, h1c, h1e⟩ := cbUFullAdder_enc_le c0 p.1 p.2 ci
      set fa := cbUFullAdder c0 p.1 p.2 ci
      obtain ⟨h2a, h2b, h2l, h2m, h2c, h2e⟩ := ih fa.1 (fa.2.1 :: acc) fa.2.2
      dsimp only at h2a h2b h2l h2m h2c h2e
      have hnw : uNumWires fa.1 + 20 * ps.length = uNumWires c0 + 20 * (ps.length + 1) := by
        unfold uNumWires; omega
      have hn1 : natBitLen (uNumWires c0 + 20) ≤ natBitLen (uNumWires c0 + 20 * (ps.length + 1)) :=
        natBitLen_mono' (by omega)
      rw [hnw] at h2m h2c h2e
      refine ⟨by omega, by omega, by simp [h2l]; omega, fun w hw => ?_, ?_, ?_⟩
      · rcases h2m w hw with hmem | hlt
        · rcases List.mem_cons.mp hmem with rfl | hacc
          · right; unfold uNumWires; omega
          · exact Or.inl hacc
        · exact Or.inr hlt
      · rcases h2c with ⟨hps0, heqC⟩ | hlt
        · right; rw [heqC]; unfold uNumWires; omega
        · exact Or.inr hlt
      · have hring : (ps.length + 1) * (80 * natBitLen (uNumWires c0 + 20 * (ps.length + 1)) + 280) =
            ps.length * (80 * natBitLen (uNumWires c0 + 20 * (ps.length + 1)) + 280) +
            (80 * natBitLen (uNumWires c0 + 20 * (ps.length + 1)) + 280) := by ring
        omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgen (a.zip b) c [] cin
  simp only [List.length_zip, List.length_nil, zero_add, List.not_mem_nil, false_or] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, by simp [h3], fun w hw => h4 w (List.mem_reverse.mp hw), h5, h6⟩

lemma cbUAddVecWithCarry_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat)))
      (encProd encUCirc (encProd (encList encNat) encNat))
      (fun p => cbUAddVecWithCarry p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) encNat))
  let eSt := encProd encUCirc (encProd (encList encNat) encNat)
  let ePair := encCat encNat encNat
  let eU : Unit → List Bool := fun _ => []
  -- Build `a.zip b` via `a.zipIdx.take b.length` mapped with `b.getD`
  have hZip : PolyTM (encProd (encList encNat) (encList encNat)) (encList ePair)
      (fun p => p.1.zip p.2) := by
    have hMapStep : PolyTM (encProd (encList encNat) (encCat encNat encNat)) ePair
        (fun q => (q.2.1, q.1.getD q.2.2 0)) :=
      PolyTM.concat (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncNat))
        (PolyTM.comp₂ PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncNat)) (PolyTM.listGetD splitEncNat 0))
    have hTake := PolyTM.comp₂ (PolyTM.comp' PolyTM.fst (PolyTM.listZipIdx splitEncNat))
      (PolyTM.comp' PolyTM.snd (PolyTM.listLen splitEncNat)) (PolyTM.listTake (splitEncNat.append splitEncNat))
    have hMap := PolyTM.comp' (PolyTM.pair PolyTM.snd hTake)
      (PolyTM.listMap (f := fun b q => (q.1, b.getD q.2 0)) (splitEncNat.append splitEncNat) hMapStep)
    refine PolyTM.of_eq (fun p => ?_) hMap
    apply List.ext_getElem
    · simp [Nat.min_comm]
    · intro i h1 h2
      simp only [List.length_map, List.length_take, List.length_zipIdx] at h1
      simp only [List.getElem_map, List.getElem_take, List.getElem_zipIdx, List.getElem_zip, zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p.2.length), Option.getD_some]
  have hInit : PolyTM eIn eSt (fun p => (p.1, [], p.2.2.2)) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.const eIn (encList encNat) []) (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hList : PolyTM eIn (encList ePair) (fun p => p.2.1.zip p.2.2.1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd))) hZip
  have hStep : PolyTM (encProd eU (encProd eSt ePair)) eSt
      (fun q => let fa := cbUFullAdder q.2.1.1 q.2.2.1 q.2.2.2 q.2.1.2.2; (fa.1, fa.2.1 :: q.2.1.2.1, fa.2.2)) := by
    let eQ := encProd eU (encProd eSt ePair)
    have hc : PolyTM eQ encUCirc (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM eQ (encList encNat) (fun q => q.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
    have hci : PolyTM eQ encNat (fun q => q.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
    have ha : PolyTM eQ encNat (fun q => q.2.2.1) := PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_cat splitEncNat)
    have hb : PolyTM eQ encNat (fun q => q.2.2.2) := PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_cat splitEncNat)
    have hfa := PolyTM.comp' (PolyTM.pair hc (PolyTM.pair ha (PolyTM.pair hb hci))) cbUFullAdder_polyTM
    exact PolyTM.pair (PolyTM.fst_of hfa)
      (PolyTM.pair (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of hfa)) hacc (PolyTM.listCons encNat))
        (PolyTM.snd_of (PolyTM.snd_of hfa)))
  let B : Polynomial ℕ := Polynomial.C 10000 * Polynomial.X ^ 3 + Polynomial.C 10000 * Polynomial.X + Polynomial.C 10000
  have hFold := PolyTM.listFoldl_on (ea := eU) (es := eSt) (encA := ePair) (eg := eIn)
    (splitEncNat.append splitEncNat) (PolyTM.const eIn eU ()) hInit hList hStep B (fun p k hk => ?_)
  · exact PolyTM.pair (PolyTM.fst_of hFold)
      (PolyTM.pair (PolyTM.comp' (PolyTM.fst_of (PolyTM.snd_of hFold)) (PolyTM.listReverse splitEncNat))
        (PolyTM.snd_of (PolyTM.snd_of hFold)))
  · -- Intermediate state size bound
    rcases p with ⟨c, a, b, cin⟩
    set X := (eIn (c, a, b, cin)).length
    have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, a, b, cin)
    have ha_le : (encList encNat a).length ≤ X :=
      le_trans (left_le_encProd_length (encList encNat) _ (a, b, cin)) (right_le_encProd_length encUCirc _ (c, a, b, cin))
    have hcin_le : (encNat cin).length ≤ X :=
      le_trans (right_le_encProd_length (encList encNat) encNat (b, cin))
        (le_trans (right_le_encProd_length (encList encNat) _ (a, b, cin)) (right_le_encProd_length encUCirc _ (c, a, b, cin)))
    have hlen_a : a.length ≤ X := by have := encList_length_ge encNat a; omega
    have hk_le : k ≤ a.length := by
      have : k ≤ (a.zip b).length := hk
      simp only [List.length_zip] at this; omega
    have htake : (a.zip b).take k = (a.take k).zip (b.take k) := by
      apply List.ext_getElem
      · simp [Nat.min_assoc, Nat.min_left_comm]
      · intro i h1 h2; simp
    dsimp only
    rw [htake]
    obtain ⟨_, _, hbdL, hbdM, hbdC, hbdE⟩ := cbUAddVecWithCarry_enc_le c (a.take k) (b.take k) cin
    dsimp only [cbUAddVecWithCarry] at hbdL hbdM hbdC hbdE
    set r := ((a.take k).zip (b.take k)).foldl
      (fun (st : UCirc × List ℕ × ℕ) p => let fa := cbUFullAdder st.1 p.1 p.2 st.2.2; (fa.1, fa.2.1 :: st.2.1, fa.2.2))
      (c, [], cin)
    have hnw_bl : natBitLen (uNumWires c + 20 * min (a.take k).length (b.take k).length) ≤ 25 * X + 10 := by
      have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1)
        (le_trans (left_le_encProd_length encNat _ c) hc_le)
      have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
        (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
      have h3 : natBitLen (uNumWires c) ≤ natBitLen c.1 + natBitLen c.2.1 + 1 := natBitLen_add_le' c.1 c.2.1
      have h4 : natBitLen (20 * min (a.take k).length (b.take k).length) ≤ 20 * X + 1 := by
        unfold natBitLen; have := Nat.log_le_self 2 (20 * min (a.take k).length (b.take k).length)
        have hmin : min (a.take k).length (b.take k).length ≤ X := by simp; omega
        omega
      have h5 := natBitLen_add_le' (uNumWires c) (20 * min (a.take k).length (b.take k).length)
      omega
    have hmin_le : min (a.take k).length (b.take k).length ≤ X := by simp; omega
    have hr1 : (encUCirc r.1).length ≤ X + X * (80 * (25 * X + 10) + 280) := by
      have hmul : min (a.take k).length (b.take k).length * (80 * natBitLen (uNumWires c + 20 * min (a.take k).length (b.take k).length) + 280) ≤
          X * (80 * (25 * X + 10) + 280) := Nat.mul_le_mul hmin_le (by omega)
      omega
    have hr21 : (encList encNat r.2.1).length ≤ X * (50 * X + 25) + 1 := by
      rw [← encList_length_reverse]
      have h1 := encList_length_le_of_forall encNat r.2.1.reverse (50 * X + 24) (fun w hw => by
        have hlt : w < uNumWires c + 20 * min (a.take k).length (b.take k).length := hbdM w hw
        have hbl : natBitLen w ≤ natBitLen (uNumWires c + 20 * min (a.take k).length (b.take k).length) :=
          natBitLen_mono' (by omega)
        have he := encNat_length_le w
        omega)
      have hlen : r.2.1.reverse.length ≤ X := by omega
      have hmul : r.2.1.reverse.length * (50 * X + 24 + 1) ≤ X * (50 * X + 25) := Nat.mul_le_mul hlen (by omega)
      omega
    have hr22 : (encNat r.2.2).length ≤ 51 * X + 25 := by
      rcases hbdC with ⟨_, hEq⟩ | hlt
      · rw [hEq]; omega
      · have hbl : natBitLen r.2.2 ≤ natBitLen (uNumWires c + 20 * min (a.take k).length (b.take k).length) :=
          natBitLen_mono' (by omega)
        have he := encNat_length_le r.2.2
        omega
    have hlen_st : (eSt r).length = 2 * (encUCirc r.1).length + 1 + (2 * (encList encNat r.2.1).length + 1 + (encNat r.2.2).length) := by
      dsimp only [eSt]
      rw [encProd_length encUCirc (encProd (encList encNat) encNat) r,
          encProd_length (encList encNat) encNat r.2]
    change (eSt r).length ≤ B.eval X
    rw [hlen_st]
    have hB : B.eval X = 10000 * X ^ 3 + 10000 * X + 10000 := by simp [B]
    rw [hB]
    have hX_pos : 1 ≤ X := by
      have : 1 ≤ (encNat cin).length := by unfold encNat; simp
      omega
    have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
    have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
    nlinarith [pow_two X, pow_succ X 2]

lemma uCircOfCB_mkAddVecWithCarry {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W)
    (cin : ℕ) (hcin : cin < cb.numWires) {scin : (Fin numInputs → Bool) → Bool}
    (hscin : ∀ w, cb.eval w cin hcin = scin w) :
    cbUAddVecWithCarry (uCircOfCB cb) (List.ofFn a) (List.ofFn b) cin =
      let r := (cb.mkAddVecWithCarry W a b ha hb hsa hsb cin hcin hscin).1
      (uCircOfCB r.1, List.ofFn r.2.1, r.2.2) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (CircuitBuilder.mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k hk).1
      (uCircOfCB r.1, List.ofFn r.2.1, r.2.2) =
        let res := ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)).foldl
          (fun (st : UCirc × List ℕ × ℕ) p =>
            let fa := cbUFullAdder st.1 p.1 p.2 st.2.2; (fa.1, fa.2.1 :: st.2.1, fa.2.2))
          (uCircOfCB cb, [], cin)
        (res.1, res.2.1.reverse, res.2.2) := by
    intro k; induction k with
    | zero => intro _; simp [CircuitBuilder.mkAddVecWithCarry.go]
    | succ k ih =>
      intro hk
      have hmap : ((List.finRange (k + 1)).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) =
          ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) ++ [(a ⟨k, hk⟩, b ⟨k, hk⟩)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange] at h1
          by_cases hi : i < k
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hie : i = k := by omega
            subst hie; rw [List.getElem_append_right (by simp)]; simp
      rw [hmap, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg (fun p => p.2.1) hprev
      have h3 := congrArg (fun p => p.2.2) hprev
      dsimp only at h1 h2 h3
      unfold CircuitBuilder.mkAddVecWithCarry.go
      dsimp only
      split
      rename_i cb1 ws1 c1 ext1 lt1 ltc1 cor1 hgo_eq
      rw [hgo_eq] at h1 h2 h3
      dsimp only at h1 h2 h3 ⊢
      have hfa := uCircOfCB_mkFullAdder cb1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
        (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1) ltc1
        (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩)) (fun _ => rfl)
      split
      rename_i cb2 sw cw ext2 lts ltc corfa hfa_eq
      rw [hfa_eq] at hfa
      dsimp only at hfa ⊢
      rw [← h1, ← h3, hfa]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [List.reverse_cons, ← h2]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rw [List.getElem_ofFn]
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_ofFn]
        · have hie : i = k := by omega
          subst hie
          rw [List.getElem_append_right (by simp)]
          simp only [lt_irrefl, ↓reduceDIte, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
  unfold cbUAddVecWithCarry
  have hzip : (List.ofFn a).zip (List.ofFn b) =
      (List.finRange W).map fun i => (a ⟨i.1, i.2⟩, b ⟨i.1, i.2⟩) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hzip, ← hgo W le_rfl]
  rfl

/-- `CircuitBuilder.mkAddVec` mirror. -/
def cbUAddVec (c : UCirc) (a b : List ℕ) : UCirc × List ℕ :=
  let c0 := uConst c false
  let r := cbUAddVecWithCarry c0.1 a b c0.2
  (r.1, r.2.1)

lemma cbUAddVec_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc (encList encNat))
      (fun p => cbUAddVec p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  have hc0 := PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.const eIn encBool false)) uConst_polyTM
  have hAdd := PolyTM.comp'
    (PolyTM.pair (PolyTM.fst_of hc0) (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of hc0))))
    cbUAddVecWithCarry_polyTM
  exact PolyTM.pair (PolyTM.fst_of hAdd) (PolyTM.fst_of (PolyTM.snd_of hAdd))

lemma cbUAddVec_enc_le (c : UCirc) (a b : List ℕ) :
    let r := cbUAddVec c a b
    let L := min a.length b.length
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + (20 * L + 1) ∧ r.2.length = L ∧
    (∀ w ∈ r.2, w < uNumWires c + (20 * L + 1)) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + (20 * L + 1) * (4 * natBitLen (uNumWires c + (20 * L + 1)) + 14) := by
  unfold cbUAddVec; dsimp only
  obtain ⟨h1a, h1b, _, h1e⟩ := uConst_enc_le c false
  obtain ⟨h2a, h2b, h2l, h2m, _, h2e⟩ := cbUAddVecWithCarry_enc_le (uConst c false).1 a b (uConst c false).2
  have hnw : uNumWires (uConst c false).1 = uNumWires c + 1 := by unfold uNumWires; omega
  rw [hnw] at h2m h2e
  have hbl1 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + (20 * min a.length b.length + 1)) :=
    natBitLen_mono' (by omega)
  have hbl2 : natBitLen (uNumWires c + 1 + 20 * min a.length b.length) =
      natBitLen (uNumWires c + (20 * min a.length b.length + 1)) := by congr 1; omega
  rw [hbl2] at h2e
  refine ⟨by omega, by omega, h2l, fun w hw => by have := h2m w hw; omega, ?_⟩
  have hring : (20 * min a.length b.length + 1) * (4 * natBitLen (uNumWires c + (20 * min a.length b.length + 1)) + 14) =
      min a.length b.length * (80 * natBitLen (uNumWires c + (20 * min a.length b.length + 1)) + 280) +
      (4 * natBitLen (uNumWires c + (20 * min a.length b.length + 1)) + 14) := by ring
  omega

lemma uCircOfCB_mkAddVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    cbUAddVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b) =
      (uCircOfCB (cb.mkAddVec W a b ha hb hsa hsb).cb',
       List.ofFn (cb.mkAddVec W a b ha hb hsa hsb).wires) := by
  unfold cbUAddVec CircuitBuilder.mkAddVec
  dsimp only
  rw [uCircOfCB_mkConst, uCircOfCB_mkAddVecWithCarry]

/-- Helper: zip two `List ℕ` in `PolyTM`. -/
lemma uZipNat_polyTM :
    PolyTM (encProd (encList encNat) (encList encNat)) (encList (encCat encNat encNat))
      (fun p => p.1.zip p.2) := by
  have hMapStep : PolyTM (encProd (encList encNat) (encCat encNat encNat)) (encCat encNat encNat)
      (fun q => (q.2.1, q.1.getD q.2.2 0)) :=
    PolyTM.concat (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncNat))
      (PolyTM.comp₂ PolyTM.fst (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncNat)) (PolyTM.listGetD splitEncNat 0))
  have hTake := PolyTM.comp₂ (PolyTM.comp' PolyTM.fst (PolyTM.listZipIdx splitEncNat))
    (PolyTM.comp' PolyTM.snd (PolyTM.listLen splitEncNat)) (PolyTM.listTake (splitEncNat.append splitEncNat))
  have hMap := PolyTM.comp' (PolyTM.pair PolyTM.snd hTake)
    (PolyTM.listMap (f := fun b q => (q.1, b.getD q.2 0)) (splitEncNat.append splitEncNat) hMapStep)
  refine PolyTM.of_eq (fun p => ?_) hMap
  apply List.ext_getElem
  · simp [Nat.min_comm]
  · intro i h1 h2
    simp only [List.length_map, List.length_take, List.length_zipIdx] at h1
    simp only [List.getElem_map, List.getElem_take, List.getElem_zipIdx, List.getElem_zip, zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p.2.length), Option.getD_some]

/-- `CircuitBuilder.mkEqVec` mirror. -/
def cbUEqVec (c : UCirc) (a b : List ℕ) : UCirc × ℕ :=
  let c0 := uConst c true
  (a.zip b).foldl (fun (st : UCirc × ℕ) p =>
    let eqk := cbUIff st.1 p.1 p.2
    uAnd eqk.1 st.2 eqk.2) c0

lemma cbUEqVec_enc_le (c : UCirc) (a b : List ℕ) :
    let r := cbUEqVec c a b
    let L := min a.length b.length
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + (9 * L + 1) ∧
    r.2 < uNumWires c + (9 * L + 1) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + (9 * L + 1) * (4 * natBitLen (uNumWires c + (9 * L + 1)) + 14) := by
  unfold cbUEqVec
  have hgen : ∀ (l : List (ℕ × ℕ)) (c0 : UCirc) (w0 : ℕ), w0 < uNumWires c0 →
      let r := l.foldl (fun (st : UCirc × ℕ) p => let eqk := cbUIff st.1 p.1 p.2; uAnd eqk.1 st.2 eqk.2) (c0, w0)
      r.1.1 = c0.1 ∧ r.1.2.1 = c0.2.1 + 9 * l.length ∧ r.2 < uNumWires c0 + 9 * l.length ∧
      (encUCirc r.1).length ≤ (encUCirc c0).length + l.length * (36 * natBitLen (uNumWires c0 + 9 * l.length) + 126) := by
    intro l; induction l with
    | nil => intro c0 w0 hw0; exact ⟨rfl, rfl, by simpa using hw0, by simp⟩
    | cons p ps ih =>
      intro c0 w0 hw0
      dsimp only
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨h1a, h1b, _, h1e⟩ := cbUIff_enc_le c0 p.1 p.2
      obtain ⟨h2a, h2b, h2w, h2e⟩ := uAnd_enc_le (cbUIff c0 p.1 p.2).1 w0 (cbUIff c0 p.1 p.2).2
      set st1 := uAnd (cbUIff c0 p.1 p.2).1 w0 (cbUIff c0 p.1 p.2).2
      obtain ⟨h3a, h3b, h3w, h3e⟩ := ih st1.1 st1.2 (by unfold uNumWires; omega)
      dsimp only at h3a h3b h3w h3e ⊢
      have heta1 : (st1.1, st1.2) = st1 := Prod.eta st1
      rw [heta1] at h3a h3b h3w h3e
      have hnw : uNumWires st1.1 + 9 * ps.length = uNumWires c0 + 9 * (ps.length + 1) := by
        unfold uNumWires; omega
      have hn1 : natBitLen (uNumWires c0 + 8) ≤ natBitLen (uNumWires c0 + 9 * (ps.length + 1)) :=
        natBitLen_mono' (by omega)
      have hn2 : natBitLen (uNumWires (cbUIff c0 p.1 p.2).1) ≤ natBitLen (uNumWires c0 + 9 * (ps.length + 1)) :=
        natBitLen_mono' (by unfold uNumWires; omega)
      rw [hnw] at h3w h3e
      have hring : (ps.length + 1) * (36 * natBitLen (uNumWires c0 + 9 * (ps.length + 1)) + 126) =
          ps.length * (36 * natBitLen (uNumWires c0 + 9 * (ps.length + 1)) + 126) +
          (36 * natBitLen (uNumWires c0 + 9 * (ps.length + 1)) + 126) := by ring
      exact ⟨by omega, by omega, h3w, by omega⟩
  obtain ⟨h1a, h1b, h1w, h1e⟩ := uConst_enc_le c true
  obtain ⟨h2a, h2b, h2w, h2e⟩ := hgen (a.zip b) (uConst c true).1 (uConst c true).2 (by unfold uNumWires; omega)
  dsimp only at h2a h2b h2w h2e ⊢
  have heta0 : ((uConst c true).1, (uConst c true).2) = uConst c true := Prod.eta _
  rw [heta0] at h2a h2b h2w h2e
  simp only [List.length_zip] at h2a h2b h2w h2e
  have hnw : uNumWires (uConst c true).1 + 9 * min a.length b.length = uNumWires c + (9 * min a.length b.length + 1) := by
    unfold uNumWires; omega
  rw [hnw] at h2w h2e
  have hbl1 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + (9 * min a.length b.length + 1)) :=
    natBitLen_mono' (by omega)
  have hring : (9 * min a.length b.length + 1) * (4 * natBitLen (uNumWires c + (9 * min a.length b.length + 1)) + 14) =
      min a.length b.length * (36 * natBitLen (uNumWires c + (9 * min a.length b.length + 1)) + 126) +
      (4 * natBitLen (uNumWires c + (9 * min a.length b.length + 1)) + 14) := by ring
  exact ⟨by omega, by omega, h2w, by omega⟩

lemma cbUEqVec_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc encNat)
      (fun p => cbUEqVec p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  let eSt := encProd encUCirc encNat
  let ePair := encCat encNat encNat
  let eU : Unit → List Bool := fun _ => []
  have hInit := PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.const eIn encBool true)) uConst_polyTM
  have hList : PolyTM eIn (encList ePair) (fun p => p.2.1.zip p.2.2) :=
    PolyTM.comp' PolyTM.snd uZipNat_polyTM
  have hStep : PolyTM (encProd eU (encProd eSt ePair)) eSt
      (fun q => let eqk := cbUIff q.2.1.1 q.2.2.1 q.2.2.2; uAnd eqk.1 q.2.1.2 eqk.2) := by
    let eQ := encProd eU (encProd eSt ePair)
    have hc : PolyTM eQ encUCirc (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hw : PolyTM eQ encNat (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have ha : PolyTM eQ encNat (fun q => q.2.2.1) := PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_cat splitEncNat)
    have hb : PolyTM eQ encNat (fun q => q.2.2.2) := PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_cat splitEncNat)
    have heq := PolyTM.comp' (PolyTM.pair hc (PolyTM.pair ha hb)) cbUIff_polyTM
    exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of heq) (PolyTM.pair hw (PolyTM.snd_of heq))) uAnd_polyTM
  let B : Polynomial ℕ := Polynomial.C 10000 * Polynomial.X ^ 3 + Polynomial.C 10000 * Polynomial.X + Polynomial.C 10000
  exact PolyTM.listFoldl_on (ea := eU) (es := eSt) (encA := ePair) (eg := eIn)
    (splitEncNat.append splitEncNat) (PolyTM.const eIn eU ()) hInit hList hStep B (fun p k hk => by
      rcases p with ⟨c, a, b⟩
      set X := (eIn (c, a, b)).length
      have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, a, b)
      have ha_le : (encList encNat a).length ≤ X :=
        le_trans (left_le_encProd_length (encList encNat) _ (a, b)) (right_le_encProd_length encUCirc _ (c, a, b))
      have hlen_a : a.length ≤ X := by have := encList_length_ge encNat a; omega
      have htake : (a.zip b).take k = (a.take k).zip (b.take k) := by
        apply List.ext_getElem
        · simp [Nat.min_assoc, Nat.min_left_comm]
        · intro i h1 h2; simp
      dsimp only
      rw [htake]
      obtain ⟨_, _, hbdW, hbdE⟩ := cbUEqVec_enc_le c (a.take k) (b.take k)
      dsimp only [cbUEqVec] at hbdW hbdE
      set r := ((a.take k).zip (b.take k)).foldl
        (fun (st : UCirc × ℕ) p => let eqk := cbUIff st.1 p.1 p.2; uAnd eqk.1 st.2 eqk.2) (uConst c true)
      have hmin_le : min (a.take k).length (b.take k).length ≤ X := by simp; omega
      have hnw_bl : natBitLen (uNumWires c + (9 * min (a.take k).length (b.take k).length + 1)) ≤ 12 * X + 10 := by
        have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1)
          (le_trans (left_le_encProd_length encNat _ c) hc_le)
        have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
          (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
        have h3 := natBitLen_add_le' c.1 c.2.1
        have h4 : natBitLen (9 * min (a.take k).length (b.take k).length + 1) ≤ 9 * X + 2 := by
          unfold natBitLen; have := Nat.log_le_self 2 (9 * min (a.take k).length (b.take k).length + 1); omega
        have h5 := natBitLen_add_le' (uNumWires c) (9 * min (a.take k).length (b.take k).length + 1)
        unfold uNumWires at h5 ⊢; omega
      have hr1 : (encUCirc r.1).length ≤ X + (9 * X + 1) * (4 * (12 * X + 10) + 14) := by
        have hmul := Nat.mul_le_mul (by omega : 9 * min (a.take k).length (b.take k).length + 1 ≤ 9 * X + 1)
          (by omega : 4 * natBitLen (uNumWires c + (9 * min (a.take k).length (b.take k).length + 1)) + 14 ≤ 4 * (12 * X + 10) + 14)
        omega
      have hr2 : (encNat r.2).length ≤ 2 * (12 * X + 10) + 2 := by
        have hbl := natBitLen_mono' (le_of_lt hbdW)
        have he := encNat_length_le r.2
        omega
      have hlen_st : (eSt r).length = 2 * (encUCirc r.1).length + 1 + (encNat r.2).length :=
        encProd_length encUCirc encNat r
      change (eSt r).length ≤ B.eval X
      rw [hlen_st]
      have hB : B.eval X = 10000 * X ^ 3 + 10000 * X + 10000 := by simp [B]
      rw [hB]
      have hX_pos : 1 ≤ X := by
        have := encList_length_ge encNat a; omega
      have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
      have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
      nlinarith [pow_two X, pow_succ X 2])

lemma uCircOfCB_mkEqVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    cbUEqVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b) =
      (uCircOfCB (cb.mkEqVec W a b ha hb hsa hsb).cb', (cb.mkEqVec W a b ha hb hsa hsb).wire) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ W),
      (uCircOfCB (CircuitBuilder.mkEqVec.go cb W a b ha hb k hk).cb',
       (CircuitBuilder.mkEqVec.go cb W a b ha hb k hk).wire) =
        ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)).foldl
          (fun (st : UCirc × ℕ) p => let eqk := cbUIff st.1 p.1 p.2; uAnd eqk.1 st.2 eqk.2)
          (uConst (uCircOfCB cb) true) := by
    intro k; induction k with
    | zero => intro _; unfold CircuitBuilder.mkEqVec.go; dsimp only; rw [uCircOfCB_mkConst]; simp
    | succ k ih =>
      intro hk
      have hmap : ((List.finRange (k + 1)).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) =
          ((List.finRange k).map fun i => (a ⟨i.1, by omega⟩, b ⟨i.1, by omega⟩)) ++ [(a ⟨k, hk⟩, b ⟨k, hk⟩)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange] at h1
          by_cases hi : i < k
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hie : i = k := by omega
            subst hie; rw [List.getElem_append_right (by simp)]; simp
      rw [hmap, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      conv_lhs => unfold CircuitBuilder.mkEqVec.go
      dsimp only
      set prev := CircuitBuilder.mkEqVec.go cb W a b ha hb k (by omega)
      set eqk := prev.cb'.mkIff (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) prev.ext.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) prev.ext.1)
        (fun w => prev.ext.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => prev.ext.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
      have hiff := uCircOfCB_mkIff prev.cb' (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) prev.ext.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) prev.ext.1)
        (fun w => prev.ext.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => prev.ext.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
      rw [hiff]
      dsimp only
      exact (uCircOfCB_mkAnd eqk.cb' prev.wire eqk.wire
        (Nat.lt_of_lt_of_le prev.lt eqk.ext.1) eqk.lt
        (fun w => by rw [eqk.ext.2 w prev.wire prev.lt, prev.correct]) eqk.correct).symm
  unfold cbUEqVec
  have hzip : (List.ofFn a).zip (List.ofFn b) =
      (List.finRange W).map fun i => (a ⟨i.1, i.2⟩, b ⟨i.1, i.2⟩) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hzip, ← hgo W le_rfl]
  rfl

/-- `CircuitBuilder.mkLeVec` mirror (`uNotVec` on `a`, `uConst true`, `cbUAddVecWithCarry` on `b` and `~a`). -/
def cbULeVec (c : UCirc) (a b : List ℕ) : UCirc × ℕ :=
  let invA := uNotVec c a
  let c1 := uConst invA.1 true
  let addR := cbUAddVecWithCarry c1.1 b invA.2 c1.2
  (addR.1, addR.2.2)

lemma cbULeVec_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc encNat)
      (fun p => cbULeVec p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  have hc : PolyTM eIn encUCirc (fun p => p.1) := PolyTM.fst
  have ha : PolyTM eIn (encList encNat) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM eIn (encList encNat) (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hInv := PolyTM.comp' (PolyTM.pair hc ha) uNotVec_polyTM
  have hc1 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hInv) (PolyTM.const eIn encBool true)) uConst_polyTM
  have hAdd := PolyTM.comp'
    (PolyTM.pair (PolyTM.fst_of hc1) (PolyTM.pair hb (PolyTM.pair (PolyTM.snd_of hInv) (PolyTM.snd_of hc1))))
    cbUAddVecWithCarry_polyTM
  exact PolyTM.pair (PolyTM.fst_of hAdd) (PolyTM.snd_of (PolyTM.snd_of hAdd))

lemma cbULeVec_enc_le (c : UCirc) (a b : List ℕ) :
    let r := cbULeVec c a b
    let G := a.length + 20 * min b.length a.length + 1
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2 < uNumWires c + G ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold cbULeVec; dsimp only
  have hNot_enc : ∀ (c0 : UCirc) (xs : List ℕ),
      let r := uNotVec c0 xs
      r.1.1 = c0.1 ∧ r.1.2.1 = c0.2.1 + xs.length ∧ r.2.length = xs.length ∧
      (encUCirc r.1).length ≤ (encUCirc c0).length + xs.length * (4 * natBitLen (uNumWires c0 + xs.length) + 14) := by
    intro c0 xs; induction xs generalizing c0 with
    | nil => simp [uNotVec]
    | cons x xs ih =>
      simp only [uNotVec, List.length_cons]
      obtain ⟨h1a, h1b, _, h1e⟩ := uNot_enc_le c0 x
      obtain ⟨h2a, h2b, h2l, h2e⟩ := ih (uNot c0 x).1
      have hnw : uNumWires (uNot c0 x).1 + xs.length = uNumWires c0 + (xs.length + 1) := by
        unfold uNumWires; omega
      rw [hnw] at h2e
      have hbl1 : natBitLen (uNumWires c0) ≤ natBitLen (uNumWires c0 + (xs.length + 1)) := natBitLen_mono' (by omega)
      have hring : (xs.length + 1) * (4 * natBitLen (uNumWires c0 + (xs.length + 1)) + 14) =
          xs.length * (4 * natBitLen (uNumWires c0 + (xs.length + 1)) + 14) +
          (4 * natBitLen (uNumWires c0 + (xs.length + 1)) + 14) := by ring
      exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨h1a, h1b, h1l, h1e⟩ := hNot_enc c a
  obtain ⟨h2a, h2b, h2w, h2e⟩ := uConst_enc_le (uNotVec c a).1 true
  obtain ⟨h3a, h3b, _, _, h3c, h3e⟩ := cbUAddVecWithCarry_enc_le (uConst (uNotVec c a).1 true).1 b (uNotVec c a).2 (uConst (uNotVec c a).1 true).2
  rw [h1l] at h3b h3c h3e
  set G := a.length + 20 * min b.length a.length + 1
  have hnw2 : uNumWires (uConst (uNotVec c a).1 true).1 = uNumWires c + a.length + 1 := by unfold uNumWires; omega
  rw [hnw2] at h3c h3e
  have hbl1 : natBitLen (uNumWires c + a.length) ≤ natBitLen (uNumWires c + G) := natBitLen_mono' (by omega)
  have hbl2 : natBitLen (uNumWires c + a.length + 1 + 20 * min b.length a.length) = natBitLen (uNumWires c + G) := by
    congr 1; omega
  rw [hbl2] at h3e
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rcases h3c with ⟨_, heq⟩ | hlt
    · rw [heq]; unfold uNumWires; omega
    · omega
  · have hring : G * (4 * natBitLen (uNumWires c + G) + 14) =
        a.length * (4 * natBitLen (uNumWires c + G) + 14) +
        (4 * natBitLen (uNumWires c + G) + 14) +
        min b.length a.length * (80 * natBitLen (uNumWires c + G) + 280) := by dsimp only [G]; ring
    have hmul1 := Nat.mul_le_mul_left a.length (by omega : 4 * natBitLen (uNumWires c + a.length) + 14 ≤ 4 * natBitLen (uNumWires c + G) + 14)
    omega

lemma uCircOfCB_mkLeVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    cbULeVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b) =
      (uCircOfCB (cb.mkLeVec W a b ha hb hsa hsb).cb', (cb.mkLeVec W a b ha hb hsa hsb).wire) := by
  have hnot_fold : ∀ (xs : List ℕ) (u : UCirc),
      uNotVec u xs =
        let r := xs.foldl (fun (acc : UCirc × List ℕ) x => let r0 := uNot acc.1 x; (r0.1, r0.2 :: acc.2)) (u, [])
        (r.1, r.2.reverse) := by
    intro xs; induction xs with
    | nil => intro u; simp [uNotVec]
    | cons x xs ih =>
      intro u
      simp only [uNotVec, List.foldl_cons]
      rw [ih (uNot u x).1]
      have hsh := uFoldPush_shift uNot xs (uNot u x).1 [(uNot u x).2]
      dsimp only at hsh ⊢
      rw [hsh]; simp
  have hnegA : ∀ (k : ℕ) (hk : k ≤ W),
      (uCircOfCB (CircuitBuilder.mkLeVec.negA cb W a ha k hk).1.1,
       List.ofFn (CircuitBuilder.mkLeVec.negA cb W a ha k hk).1.2) =
        let r := ((List.finRange k).map fun i => a ⟨i.1, by omega⟩).foldl
          (fun (acc : UCirc × List ℕ) x => let r0 := uNot acc.1 x; (r0.1, r0.2 :: acc.2)) (uCircOfCB cb, [])
        (r.1, r.2.reverse) := by
    intro k; induction k with
    | zero => intro _; simp [CircuitBuilder.mkLeVec.negA]
    | succ k ih =>
      intro hk
      have hmap : ((List.finRange (k + 1)).map fun i => a ⟨i.1, by omega⟩) =
          ((List.finRange k).map fun i => a ⟨i.1, by omega⟩) ++ [a ⟨k, hk⟩] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange] at h1
          by_cases hi : i < k
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hie : i = k := by omega
            subst hie; rw [List.getElem_append_right (by simp)]; simp
      rw [hmap, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      dsimp only at h1 h2
      unfold CircuitBuilder.mkLeVec.negA
      dsimp only
      set prev := CircuitBuilder.mkLeVec.negA cb W a ha k (by omega)
      rw [← h1, uCircOfCB_mkNot prev.1.1 (a ⟨k, hk⟩) (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) prev.2.1.1)
        (fun w => prev.2.1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))]
      refine Prod.ext rfl ?_
      rw [List.reverse_cons, ← h2]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rw [List.getElem_ofFn]
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [hi, ↓reduceDIte, List.getElem_ofFn]; rfl
        · have hie : i = k := by omega
          subst hie
          rw [List.getElem_append_right (by simp)]
          simp only [lt_irrefl, ↓reduceDIte, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]; rfl
  unfold cbULeVec CircuitBuilder.mkLeVec
  dsimp only
  have hof : List.ofFn a = (List.finRange W).map fun i => a ⟨i.1, i.2⟩ := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hnot_fold, hof, ← hnegA W le_rfl]
  dsimp only
  rw [uCircOfCB_mkConst, uCircOfCB_mkAddVecWithCarry]

/-- Push `L` constant wires for `2 ^ k` (bit `i` is `i == k`) without computing `2 ^ k : ℕ`. -/
def uConstPow2 (c : UCirc) (L k : ℕ) : UCirc × List ℕ :=
  let r := (List.range L).foldl (fun (st : UCirc × List ℕ) i =>
    let r0 := uConst st.1 (i == k)
    (r0.1, r0.2 :: st.2)) (c, [])
  (r.1, r.2.reverse)

lemma uConstPow2_eq_uConstNat (c : UCirc) (L k : ℕ) :
    uConstPow2 c L k = uConstNat c L (2 ^ k) := by
  have hfold : ∀ (m : ℕ) (c0 : UCirc) (start : ℕ),
      uConstNat c0 m (2 ^ k / 2 ^ start) =
        let r := (List.range m).foldl (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 ((2 ^ k).testBit (start + i))
          (r0.1, r0.2 :: acc.2)) (c0, [])
        (r.1, r.2.reverse) := by
    intro m; induction m with
    | zero => intro c0 start; simp [uConstNat]
    | succ m ihm =>
      intro c0 start
      rw [uConstNat, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hbit0 : (2 ^ k / 2 ^ start).testBit 0 = (2 ^ k).testBit start := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]; simp
      have hdiv : 2 ^ k / 2 ^ start / 2 = 2 ^ k / 2 ^ (start + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hbit0, hdiv]
      have hih := ihm (uConst c0 ((2 ^ k).testBit start)).1 (start + 1)
      rw [hih]
      have hfn : (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 ((2 ^ k).testBit (start + (i + 1))); (r0.1, r0.2 :: acc.2)) =
          (fun (acc : UCirc × List ℕ) i =>
          let r0 := uConst acc.1 ((2 ^ k).testBit (start + 1 + i)); (r0.1, r0.2 :: acc.2)) := by
        funext acc i
        have hadd : start + (i + 1) = start + 1 + i := by omega
        exact congrArg (fun b => let r0 := uConst acc.1 ((2 ^ k).testBit b); (r0.1, r0.2 :: acc.2)) hadd
      rw [hfn]; simp only [add_zero]
      have hsh := uFoldPush_shift (fun u i => uConst u ((2 ^ k).testBit (start + 1 + i))) (List.range m)
        (uConst c0 ((2 ^ k).testBit start)).1 [(uConst c0 ((2 ^ k).testBit start)).2]
      dsimp only at hsh ⊢; rw [hsh]; simp
  have h0 := hfold L c 0
  simp only [pow_zero, Nat.div_one, zero_add] at h0
  rw [h0]
  unfold uConstPow2
  have htb : ∀ i : ℕ, (2 ^ k).testBit i = (i == k) := by
    intro i; rw [Nat.testBit_two_pow]; by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hfn : (fun (st : UCirc × List ℕ) i => let r0 := uConst st.1 (i == k); (r0.1, r0.2 :: st.2)) =
      (fun (st : UCirc × List ℕ) i => let r0 := uConst st.1 ((2 ^ k).testBit i); (r0.1, r0.2 :: st.2)) := by
    funext st i; rw [htb]
  rw [hfn]

lemma uConstPow2_polyTM :
    PolyTM (encProd encUCirc (encProd encUnary encNat)) (encProd encUCirc (encList encNat))
      (fun p => uConstPow2 p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd encUnary encNat)
  let eSt := encProd encUCirc (encList encNat)
  have hL : PolyTM eIn encNat (fun p => p.2.1) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' (g := id) (PolyTM.fst_of PolyTM.snd) PolyTM.unaryToNat)
  have hK : PolyTM eIn encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hInit : PolyTM eIn eSt (fun p => (p.1, [])) := PolyTM.pair PolyTM.fst (PolyTM.const eIn (encList encNat) [])
  have hStep : PolyTM (encProd encNat (encProd eSt encNat)) eSt
      (fun q => let r0 := uConst q.2.1.1 (q.2.2 == q.1); (r0.1, r0.2 :: q.2.1.2)) := by
    let eQ := encProd encNat (encProd eSt encNat)
    have hq_c : PolyTM eQ encUCirc (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hq_i : PolyTM eQ encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
    have hq_k : PolyTM eQ encNat (fun q => q.1) := PolyTM.fst
    have hq_l : PolyTM eQ (encList encNat) (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hr := PolyTM.comp' (PolyTM.pair hq_c (PolyTM.comp₂ hq_i hq_k PolyTM.natBeq)) uConst_polyTM
    exact PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) hq_l (PolyTM.listCons encNat))
  let B : Polynomial ℕ := Polynomial.C 100 * Polynomial.X ^ 3 + Polynomial.C 100 * Polynomial.X + Polynomial.C 100
  have hLoop := PolyTM.natLoop_on hK hInit hL Polynomial.X (fun p => by
      have h1 : p.2.1 ≤ (encUnary p.2.1).length := by simp [encUnary]
      have h2 := le_trans (left_le_encProd_length encUnary encNat p.2) (right_le_encProd_length encUCirc _ p)
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
    hStep B (fun p m hm => by
      rcases p with ⟨c, L, k⟩
      dsimp only at hm
      set X := (eIn (c, L, k)).length
      have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, L, k)
      have hL_le : L ≤ X := by
        have h1 : L ≤ (encUnary L).length := by simp [encUnary]
        have h2 : (encUnary L).length ≤ X := le_trans (left_le_encProd_length encUnary encNat (L, k)) (right_le_encProd_length encUCirc _ (c, L, k))
        omega
      have heq : (List.range m).foldl (fun (st : UCirc × List ℕ) i => let r0 := uConst st.1 (i == k); (r0.1, r0.2 :: st.2)) (c, []) =
          ((uConstPow2 c m k).1, (uConstPow2 c m k).2.reverse) := by
        unfold uConstPow2; simp
      dsimp only; rw [heq, uConstPow2_eq_uConstNat]
      obtain ⟨_, _, hbl, hbm, hbe⟩ := uConstNat_enc_le c m (2 ^ k)
      have hnw_bl : natBitLen (uNumWires c + m) ≤ 3 * X + 10 := by
        have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1) (le_trans (left_le_encProd_length encNat _ c) hc_le)
        have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
          (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
        have h3 := natBitLen_add_le' c.1 c.2.1
        have h4 : natBitLen m ≤ X + 1 := by unfold natBitLen; have := Nat.log_le_self 2 m; omega
        have h5 := natBitLen_add_le' (uNumWires c) m
        unfold uNumWires at h5 ⊢; omega
      have hr2 : (encList encNat (uConstNat c m (2 ^ k)).2.reverse).length ≤ X * (6 * X + 23) + 1 := by
        rw [encList_length_reverse]
        have h1 := encList_length_le_of_forall encNat (uConstNat c m (2 ^ k)).2 (6 * X + 22) (fun w hw => by
          have hlt := hbm w hw
          have hbl' := natBitLen_mono' (le_of_lt hlt)
          have he := encNat_length_le w; omega)
        have h23 : 6 * X + 22 + 1 = 6 * X + 23 := by omega
        have hmul := Nat.mul_le_mul (by omega : (uConstNat c m (2 ^ k)).2.length ≤ X) (le_refl (6 * X + 22 + 1))
        rw [h23] at h1 hmul
        omega
      have hlen_st : (eSt ((uConstNat c m (2 ^ k)).1, (uConstNat c m (2 ^ k)).2.reverse)).length =
          2 * (encUCirc (uConstNat c m (2 ^ k)).1).length + 1 + (encList encNat (uConstNat c m (2 ^ k)).2.reverse).length :=
        encProd_length encUCirc (encList encNat) _
      change (eSt _).length ≤ B.eval X
      rw [hlen_st]
      have hB : B.eval X = 100 * X ^ 3 + 100 * X + 100 := by simp [B]
      rw [hB]
      have hX_pos : 1 ≤ X := by
        have h1 : 1 ≤ (encNat k).length := by unfold encNat; simp
        have h2 : (encNat k).length ≤ X := le_trans (right_le_encProd_length encUnary encNat (L, k)) (right_le_encProd_length encUCirc _ (c, L, k))
        omega
      have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
      have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
      nlinarith [pow_two X, pow_succ X 2])
  exact PolyTM.pair (PolyTM.fst_of hLoop) (PolyTM.comp' (PolyTM.snd_of hLoop) (PolyTM.listReverse splitEncNat))

/-- Push `L` constant `true` wires, matching `uConstNat c L (intToTwosNat L (-1))`. -/
def uConstAllTrue (c : UCirc) (L : ℕ) : UCirc × List ℕ :=
  let r := (List.range L).foldl (fun (st : UCirc × List ℕ) _ =>
    let r0 := uConst st.1 true; (r0.1, r0.2 :: st.2)) (c, [])
  (r.1, r.2.reverse)

lemma uConstAllTrue_eq_intToTwosNat (c : UCirc) (L : ℕ) :
    uConstAllTrue c L = uConstNat c L (CircuitBuilder.intToTwosNat L (-1)) := by
  have hfold : ∀ (m : ℕ) (c0 : UCirc) (n start : ℕ),
      (∀ i < m, n.testBit (start + i) = true) →
      uConstNat c0 m (n / 2 ^ start) =
        let r := (List.range m).foldl (fun (acc : UCirc × List ℕ) _ =>
          let r0 := uConst acc.1 true; (r0.1, r0.2 :: acc.2)) (c0, [])
        (r.1, r.2.reverse) := by
    intro m; induction m with
    | zero => intro c0 n start _; simp [uConstNat]
    | succ m ihm =>
      intro c0 n start hall
      rw [uConstNat, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hbit0 : (n / 2 ^ start).testBit 0 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; have h := hall 0 (by omega)
        rw [add_zero, Nat.testBit_eq_decide_div_mod_eq] at h; simpa using h
      have hdiv : n / 2 ^ start / 2 = n / 2 ^ (start + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hbit0, hdiv]
      rw [ihm (uConst c0 true).1 n (start + 1) (fun i hi => by
        have := hall (i + 1) (by omega); rwa [show start + 1 + i = start + (i + 1) by omega])]
      have hsh := uFoldPush_shift (fun u (_ : ℕ) => uConst u true) (List.range m) (uConst c0 true).1 [(uConst c0 true).2]
      dsimp only at hsh ⊢; rw [hsh]; simp
  have hall : ∀ i < L, (CircuitBuilder.intToTwosNat L (-1)).testBit (0 + i) = true := by
    intro i hi
    simp only [zero_add, CircuitBuilder.intToTwosNat]
    have hnot : ¬ (0 ≤ (-1 : ℤ)) := by omega
    rw [if_neg hnot]
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
    have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
    have hmod1 : (1 : ℕ) % 2 ^ L = 1 := Nat.mod_eq_of_lt h1lt
    have hmod2 : (2 ^ L - 1) % 2 ^ L = 2 ^ L - 1 := Nat.mod_eq_of_lt (by omega)
    change ((2 ^ L - 1 % 2 ^ L) % 2 ^ L).testBit i = true
    rw [hmod1, hmod2, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h0 := hfold L c (CircuitBuilder.intToTwosNat L (-1)) 0 hall
  simp only [pow_zero, Nat.div_one] at h0
  exact h0.symm

lemma uConstAllTrue_polyTM :
    PolyTM (encProd encUCirc encUnary) (encProd encUCirc (encList encNat))
      (fun p => uConstAllTrue p.1 p.2) := by
  let eIn := encProd encUCirc encUnary
  let eSt := encProd encUCirc (encList encNat)
  let eU : Unit → List Bool := fun _ => []
  have hL : PolyTM eIn encNat (fun p => p.2) :=
    PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' (g := id) PolyTM.snd PolyTM.unaryToNat)
  have hInit : PolyTM eIn eSt (fun p => (p.1, [])) := PolyTM.pair PolyTM.fst (PolyTM.const eIn (encList encNat) [])
  have hStep : PolyTM (encProd eU (encProd eSt encNat)) eSt
      (fun q => let r0 := uConst q.2.1.1 true; (r0.1, r0.2 :: q.2.1.2)) := by
    let eQ := encProd eU (encProd eSt encNat)
    have hr := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.const eQ encBool true)) uConst_polyTM
    exact PolyTM.pair (PolyTM.fst_of hr) (PolyTM.comp₂ (PolyTM.snd_of hr) (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.listCons encNat))
  let B : Polynomial ℕ := Polynomial.C 100 * Polynomial.X ^ 3 + Polynomial.C 100 * Polynomial.X + Polynomial.C 100
  have hLoop := PolyTM.natLoop_on (PolyTM.const eIn eU ()) hInit hL Polynomial.X (fun p => by
      have h1 : p.2 ≤ (encUnary p.2).length := by simp [encUnary]
      have h2 := right_le_encProd_length encUCirc encUnary p
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
    hStep B (fun p m hm => by
      rcases p with ⟨c, L⟩
      dsimp only at hm
      set X := (eIn (c, L)).length
      have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, L)
      have hL_le : L ≤ X := by
        have h1 : L ≤ (encUnary L).length := by simp [encUnary]
        have h2 : (encUnary L).length ≤ X := right_le_encProd_length encUCirc encUnary (c, L)
        omega
      have heq : (List.range m).foldl (fun (st : UCirc × List ℕ) _ => let r0 := uConst st.1 true; (r0.1, r0.2 :: st.2)) (c, []) =
          ((uConstAllTrue c m).1, (uConstAllTrue c m).2.reverse) := by
        unfold uConstAllTrue; simp
      dsimp only; rw [heq, uConstAllTrue_eq_intToTwosNat]
      obtain ⟨_, _, hbl, hbm, hbe⟩ := uConstNat_enc_le c m (CircuitBuilder.intToTwosNat m (-1))
      have hnw_bl : natBitLen (uNumWires c + m) ≤ 3 * X + 10 := by
        have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1) (le_trans (left_le_encProd_length encNat _ c) hc_le)
        have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
          (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
        have h3 := natBitLen_add_le' c.1 c.2.1
        have h4 : natBitLen m ≤ X + 1 := by unfold natBitLen; have := Nat.log_le_self 2 m; omega
        have h5 := natBitLen_add_le' (uNumWires c) m
        unfold uNumWires at h5 ⊢; omega
      have hr2 : (encList encNat (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).2.reverse).length ≤ X * (6 * X + 23) + 1 := by
        rw [encList_length_reverse]
        have h1 := encList_length_le_of_forall encNat (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).2 (6 * X + 22) (fun w hw => by
          have hlt := hbm w hw
          have hbl' := natBitLen_mono' (le_of_lt hlt)
          have he := encNat_length_le w; omega)
        have h23 : 6 * X + 22 + 1 = 6 * X + 23 := by omega
        have hmul := Nat.mul_le_mul (by omega : (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).2.length ≤ X) (le_refl (6 * X + 22 + 1))
        rw [h23] at h1 hmul
        omega
      have hlen_st : (eSt ((uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).1, (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).2.reverse)).length =
          2 * (encUCirc (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).1).length + 1 +
          (encList encNat (uConstNat c m (CircuitBuilder.intToTwosNat m (-1))).2.reverse).length :=
        encProd_length encUCirc (encList encNat) _
      change (eSt _).length ≤ B.eval X
      rw [hlen_st]
      have hB : B.eval X = 100 * X ^ 3 + 100 * X + 100 := by simp [B]
      rw [hB]
      have hX_pos : 1 ≤ X := by
        have h1 : 1 ≤ (encUCirc c).length := by
          have h0 : 1 ≤ (encNat c.1).length := by unfold encNat; simp
          have h2 : (encNat c.1).length ≤ (encUCirc c).length :=
            left_le_encProd_length encNat (encProd encNat (encList encRawGate)) c
          omega
        omega
      have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
      have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
      nlinarith [pow_two X, pow_succ X 2])
  exact PolyTM.pair (PolyTM.fst_of hLoop) (PolyTM.comp' (PolyTM.snd_of hLoop) (PolyTM.listReverse splitEncNat))

/-- `CircuitBuilder.mkMulVec` mirror (single step + fold over `k = 0..a.length-1`). -/
def cbUMulVecStep (a b : List ℕ) (st : UCirc × List ℕ) (k : ℕ) : UCirc × List ℕ :=
  let W := a.length
  let c0 := uConst st.1 false
  let shifted := List.replicate (min k W) c0.2 ++ a.take (W - k)
  let zvec := uConstNat c0.1 W 0
  let gated := uMuxVec zvec.1 (b.getD k 0) shifted zvec.2
  cbUAddVec gated.1 st.2 gated.2

def cbUMulVec (c : UCirc) (a b : List ℕ) : UCirc × List ℕ :=
  let z := uConstNat c a.length 0
  (List.range a.length).foldl (cbUMulVecStep a b) z

lemma cbUMulVecStep_enc_le (a b : List ℕ) (c : UCirc) (prev : List ℕ) (k : ℕ)
    (hprev : prev.length = a.length) (hk : k ≤ a.length) :
    let W := a.length
    let r := cbUMulVecStep a b (c, prev) k
    let G := 28 * W + 2
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold cbUMulVecStep
  dsimp only
  set W := a.length
  set c0 := uConst c false
  set shifted := List.replicate (min k W) c0.2 ++ a.take (W - k)
  have hsh_len : shifted.length = W := by simp [shifted, W]; omega
  set zvec := uConstNat c0.1 W 0
  set gated := uMuxVec zvec.1 (b.getD k 0) shifted zvec.2
  obtain ⟨h1a, h1b, _, h1e⟩ := uConst_enc_le c false
  obtain ⟨h2a, h2b, h2l, _, h2e⟩ := uConstNat_enc_le c0.1 W 0
  obtain ⟨h3a, h3b, h3l, _, h3e⟩ := uMuxVec_enc_le zvec.1 (b.getD k 0) shifted zvec.2
  obtain ⟨h4a, h4b, h4l, h4m, h4e⟩ := cbUAddVec_enc_le gated.1 prev gated.2
  change c0.1.1 = c.1 at h1a
  change c0.1.2.1 = c.2.1 + 1 at h1b
  change (encUCirc c0.1).length ≤ (encUCirc c).length + 12 at h1e
  change zvec.1.1 = c0.1.1 at h2a
  change zvec.1.2.1 = c0.1.2.1 + W at h2b
  change (encUCirc zvec.1).length ≤ (encUCirc c0.1).length + 12 * W at h2e
  change gated.1.1 = zvec.1.1 at h3a
  change gated.1.2.1 = zvec.1.2.1 + 7 * shifted.length at h3b
  change gated.2.length = shifted.length at h3l
  change (encUCirc gated.1).length ≤ (encUCirc zvec.1).length + shifted.length * (28 * natBitLen (uNumWires zvec.1 + 7 * shifted.length) + 98) at h3e
  rw [hsh_len] at h3b h3l h3e
  have hmin : min prev.length gated.2.length = W := by rw [hprev, h3l, min_self]
  rw [hmin] at h4b h4l h4m h4e
  set G := 28 * W + 2
  have hnw1 : uNumWires c0.1 = uNumWires c + 1 := by unfold uNumWires; omega
  have hnw2 : uNumWires zvec.1 = uNumWires c + (W + 1) := by unfold uNumWires; omega
  have hnw3 : uNumWires gated.1 = uNumWires c + (8 * W + 1) := by unfold uNumWires; omega
  rw [hnw2] at h3e
  rw [hnw3] at h4m h4e
  have hbl1 : natBitLen (uNumWires c) ≤ natBitLen (uNumWires c + G) := natBitLen_mono' (by omega)
  have hbl3 : natBitLen (uNumWires c + (W + 1) + 7 * W) ≤ natBitLen (uNumWires c + G) := natBitLen_mono' (by omega)
  have hbl4 : natBitLen (uNumWires c + (8 * W + 1) + (20 * W + 1)) = natBitLen (uNumWires c + G) := by congr 1; omega
  rw [hbl4] at h4e
  refine ⟨by omega, by omega, h4l, fun w hw => by have := h4m w hw; omega, ?_⟩
  have hmul3 := Nat.mul_le_mul_left W (by omega : 28 * natBitLen (uNumWires c + (W + 1) + 7 * W) + 98 ≤ 28 * natBitLen (uNumWires c + G) + 98)
  have hring : G * (4 * natBitLen (uNumWires c + G) + 14) =
      (4 * natBitLen (uNumWires c + G) + 14) +
      W * (4 * natBitLen (uNumWires c + G) + 14) +
      W * (28 * natBitLen (uNumWires c + G) + 98) +
      (20 * W + 1) * (4 * natBitLen (uNumWires c + G) + 14) := by dsimp only [G]; ring
  have h12 : 12 * W ≤ W * (4 * natBitLen (uNumWires c + G) + 14) := by
    have := natBitLen_pos (uNumWires c + G)
    have hmul := Nat.mul_le_mul_left W (show 12 ≤ 4 * natBitLen (uNumWires c + G) + 14 by omega)
    omega
  omega

lemma cbUMulVec_enc_le (c : UCirc) (a b : List ℕ) (m : ℕ) (hm : m ≤ a.length) :
    let W := a.length
    let r := (List.range m).foldl (cbUMulVecStep a b) (uConstNat c W 0)
    let G := W + m * (28 * W + 2)
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction m with
  | zero =>
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uConstNat_enc_le c a.length 0
    refine ⟨h1a, by simpa using h1b, h1l, by simpa using h1m, ?_⟩
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    have := natBitLen_pos (uNumWires c + a.length)
    have hmul := Nat.mul_le_mul_left a.length (show 12 ≤ 4 * natBitLen (uNumWires c + a.length) + 14 by omega)
    omega
  | succ m ih =>
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range m).foldl (cbUMulVecStep a b) (uConstNat c a.length 0)
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := cbUMulVecStep_enc_le a b prev.1 prev.2 m h1l (by omega)
    have heta : (prev.1, prev.2) = prev := Prod.eta prev
    rw [heta] at h2a h2b h2l h2m h2e
    set W := a.length
    set G0 := W + m * (28 * W + 2)
    set G1 := W + (m + 1) * (28 * W + 2)
    have hG : G0 + (28 * W + 2) = G1 := by dsimp only [G0, G1]; ring
    have hnw : uNumWires prev.1 = uNumWires c + G0 := by unfold uNumWires; omega
    rw [hnw] at h2m h2e
    have hbl1 : natBitLen (uNumWires c + G0) ≤ natBitLen (uNumWires c + G1) := natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires c + G0 + (28 * W + 2)) = natBitLen (uNumWires c + G1) := by congr 1; omega
    rw [hbl2] at h2e
    have hmul1 := Nat.mul_le_mul_left G0 (by omega : 4 * natBitLen (uNumWires c + G0) + 14 ≤ 4 * natBitLen (uNumWires c + G1) + 14)
    have hring : G1 * (4 * natBitLen (uNumWires c + G1) + 14) =
        G0 * (4 * natBitLen (uNumWires c + G1) + 14) + (28 * W + 2) * (4 * natBitLen (uNumWires c + G1) + 14) := by
      rw [← hG]; ring
    refine ⟨by omega, by omega, h2l, fun w hw => by have := h2m w hw; omega, by omega⟩

lemma cbUMulVec_polyTM :
    PolyTM (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (encProd encUCirc (encList encNat))
      (fun p => cbUMulVec p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUCirc (encProd (encList encNat) (encList encNat))
  let eEnv := encProd (encList encNat) (encList encNat)
  let eSt := encProd encUCirc (encList encNat)
  have hW : PolyTM eIn encNat (fun p => p.2.1.length) := PolyTM.comp' (PolyTM.fst_of PolyTM.snd) (PolyTM.listLen splitEncNat)
  have hWU : PolyTM eIn encUnary (fun p => p.2.1.length) :=
    PolyTM.natToUnary hW Polynomial.X (fun p => by
      have h1 := encList_length_ge encNat p.2.1
      have h2 := le_trans (left_le_encProd_length (encList encNat) (encList encNat) p.2) (right_le_encProd_length encUCirc eEnv p)
      dsimp only [eIn, eEnv] at h2 ⊢; simp only [Polynomial.eval_X]; omega)
  have hInit : PolyTM eIn eSt (fun p => uConstNat p.1 p.2.1.length 0) :=
    PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.pair hWU (PolyTM.const eIn encNat 0))) uConstNat_polyTM
  have hStep : PolyTM (encProd eEnv (encProd eSt encNat)) eSt
      (fun q => cbUMulVecStep q.1.1 q.1.2 q.2.1 q.2.2) := by
    let eQ := encProd eEnv (encProd eSt encNat)
    have ha : PolyTM eQ (encList encNat) (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
    have hb : PolyTM eQ (encList encNat) (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have hc : PolyTM eQ encUCirc (fun q => q.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hprev : PolyTM eQ (encList encNat) (fun q => q.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM eQ encNat (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
    have hWq : PolyTM eQ encNat (fun q => q.1.1.length) := PolyTM.comp' ha (PolyTM.listLen splitEncNat)
    have hWUq : PolyTM eQ encUnary (fun q => q.1.1.length) :=
      PolyTM.natToUnary hWq Polynomial.X (fun q => by
        have h1 := encList_length_ge encNat q.1.1
        have h2 := le_trans (left_le_encProd_length (encList encNat) (encList encNat) q.1) (left_le_encProd_length eEnv (encProd eSt encNat) q)
        dsimp only [eQ]; simp only [Polynomial.eval_X]; omega)
    have hMinKW : PolyTM eQ encNat (fun q => min q.2.2 q.1.1.length) := by
      have h := PolyTM.ite (PolyTM.comp₂ hk hWq PolyTM.natBle) hk hWq
      exact PolyTM.of_eq (fun q => by rw [min_def]; by_cases hle : q.2.2 ≤ q.1.1.length <;> simp [hle]) h
    have hc0 : PolyTM eQ (encProd encUCirc encNat) (fun q => uConst q.2.1.1 false) :=
      PolyTM.comp' (PolyTM.pair hc (PolyTM.const eQ encBool false)) uConst_polyTM
    have hRep : PolyTM eQ (encList encNat) (fun q => List.replicate (min q.2.2 q.1.1.length) (uConst q.2.1.1 false).2) :=
      PolyTM.listReplicate_on hMinKW (PolyTM.snd_of hc0) Polynomial.X (fun q => by
        have h1 := encList_length_ge encNat q.1.1
        have h2 := le_trans (left_le_encProd_length (encList encNat) (encList encNat) q.1) (left_le_encProd_length eEnv (encProd eSt encNat) q)
        dsimp only [eQ]; simp only [Polynomial.eval_X]; omega)
    have hTake : PolyTM eQ (encList encNat) (fun q => q.1.1.take (q.1.1.length - q.2.2)) :=
      PolyTM.comp₂ ha (PolyTM.comp₂ hWq hk PolyTM.natSub) (PolyTM.listTake splitEncNat)
    have hShifted : PolyTM eQ (encList encNat) (fun q => List.replicate (min q.2.2 q.1.1.length) (uConst q.2.1.1 false).2 ++ q.1.1.take (q.1.1.length - q.2.2)) :=
      PolyTM.comp₂ hRep hTake (PolyTM.listAppend encNat)
    have hZvec : PolyTM eQ (encProd encUCirc (encList encNat)) (fun q => uConstNat (uConst q.2.1.1 false).1 q.1.1.length 0) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hc0) (PolyTM.pair hWUq (PolyTM.const eQ encNat 0))) uConstNat_polyTM
    have hBk : PolyTM eQ encNat (fun q => q.1.2.getD q.2.2 0) :=
      PolyTM.comp₂ hb hk (PolyTM.listGetD splitEncNat 0)
    have hGated : PolyTM eQ (encProd encUCirc (encList encNat))
        (fun q => let c0 := uConst q.2.1.1 false; let zvec := uConstNat c0.1 q.1.1.length 0;
          uMuxVec zvec.1 (q.1.2.getD q.2.2 0) (List.replicate (min q.2.2 q.1.1.length) c0.2 ++ q.1.1.take (q.1.1.length - q.2.2)) zvec.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hZvec) (PolyTM.pair hBk (PolyTM.pair hShifted (PolyTM.snd_of hZvec)))) uMuxVec_polyTM
    exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hGated) (PolyTM.pair hprev (PolyTM.snd_of hGated))) cbUAddVec_polyTM
  let B : Polynomial ℕ := Polynomial.C 20000 * Polynomial.X ^ 4 + Polynomial.C 10000 * Polynomial.X + Polynomial.C 10000
  exact PolyTM.natLoop_on (ea := eEnv) (es := eSt) (eg := eIn) PolyTM.snd hInit hW Polynomial.X
    (fun p => by
      have h1 := encList_length_ge encNat p.2.1
      have h2 := le_trans (left_le_encProd_length (encList encNat) (encList encNat) p.2) (right_le_encProd_length encUCirc eEnv p)
      dsimp only [eIn, eEnv] at h2 ⊢; simp only [Polynomial.eval_X]; omega)
    hStep B (fun p m hm => by
      rcases p with ⟨c, a, b⟩
      dsimp only at hm
      set X := (eIn (c, a, b)).length
      have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, a, b)
      have ha_le : (encList encNat a).length ≤ X :=
        le_trans (left_le_encProd_length (encList encNat) (encList encNat) (a, b)) (right_le_encProd_length encUCirc eEnv (c, a, b))
      have hW_le : a.length ≤ X := by have := encList_length_ge encNat a; omega
      have hX_pos : 1 ≤ X := by have := encList_length_ge encNat a; omega
      obtain ⟨_, _, hrl, hrm, hre⟩ := cbUMulVec_enc_le c a b m hm
      set r := (List.range m).foldl (cbUMulVecStep a b) (uConstNat c a.length 0)
      set G := a.length + m * (28 * a.length + 2)
      have hG_le : G ≤ 31 * X ^ 2 := by
        have hmul : m * (28 * a.length + 2) ≤ X * (28 * X + 2) := Nat.mul_le_mul (by omega) (by omega)
        have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
        have h2 : X * (28 * X + 2) = 28 * X ^ 2 + 2 * X := by ring
        dsimp only [G]; omega
      have hnw_bl : natBitLen (uNumWires c + G) ≤ 35 * X ^ 2 + 10 := by
        have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1) (le_trans (left_le_encProd_length encNat _ c) hc_le)
        have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
          (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
        have h3 := natBitLen_add_le' c.1 c.2.1
        have h4 : natBitLen G ≤ 31 * X ^ 2 + 1 := by unfold natBitLen; have := Nat.log_le_self 2 G; omega
        have h5 := natBitLen_add_le' (uNumWires c) G
        have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
        unfold uNumWires at h5 ⊢; omega
      have hr1 : (encUCirc r.1).length ≤ X + 31 * X ^ 2 * (4 * (35 * X ^ 2 + 10) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (by omega : 4 * natBitLen (uNumWires c + G) + 14 ≤ 4 * (35 * X ^ 2 + 10) + 14)
        omega
      have hr2 : (encList encNat r.2).length ≤ X * (70 * X ^ 2 + 23) + 1 := by
        have h1 := encList_length_le_of_forall encNat r.2 (70 * X ^ 2 + 22) (fun w hw => by
          have hlt := hrm w hw
          have hbl := natBitLen_mono' (le_of_lt hlt)
          have he := encNat_length_le w; omega)
        have h23 : 70 * X ^ 2 + 22 + 1 = 70 * X ^ 2 + 23 := by omega
        have hmul := Nat.mul_le_mul (by omega : r.2.length ≤ X) (le_refl (70 * X ^ 2 + 22 + 1))
        rw [h23] at h1 hmul
        omega
      have hlen_st : (eSt r).length = 2 * (encUCirc r.1).length + 1 + (encList encNat r.2).length :=
        encProd_length encUCirc (encList encNat) r
      change (eSt r).length ≤ B.eval X
      rw [hlen_st]
      have hB : B.eval X = 20000 * X ^ 4 + 10000 * X + 10000 := by simp [B]
      rw [hB]
      have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
      have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
      have hq4 : X ^ 3 ≤ X ^ 4 := by nlinarith [pow_succ X 3]
      have h4eq : X ^ 2 * X ^ 2 = X ^ 4 := by ring
      have h3eq : X * X ^ 2 = X ^ 3 := by ring
      have h_r1' : 2 * (encUCirc r.1).length ≤ 2 * X + 9000 * X ^ 4 + 4000 * X ^ 2 := by
        have : 31 * X ^ 2 * (4 * (35 * X ^ 2 + 10) + 14) = 4340 * (X ^ 2 * X ^ 2) + 1674 * X ^ 2 := by ring
        rw [h4eq] at this; omega
      have h_r2' : (encList encNat r.2).length ≤ 70 * X ^ 3 + 23 * X + 1 := by
        have : X * (70 * X ^ 2 + 23) = 70 * (X * X ^ 2) + 23 * X := by ring
        rw [h3eq] at this; omega
      omega)

lemma uCircOfCB_mkMulVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    cbUMulVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b) =
      (uCircOfCB (cb.mkMulVec W a b ha hb hsa hsb).cb',
       List.ofFn (cb.mkMulVec W a b ha hb hsa hsb).wires) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ W),
      (uCircOfCB (CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k hk).cb',
       List.ofFn (CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k hk).wires) =
        (List.range k).foldl (cbUMulVecStep (List.ofFn a) (List.ofFn b)) (uConstNat (uCircOfCB cb) W 0) := by
    intro k; induction k with
    | zero =>
      intro _
      unfold CircuitBuilder.mkMulVec.go
      dsimp only
      rw [uCircOfCB_mkConstVec]; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      conv_lhs => unfold CircuitBuilder.mkMulVec.go
      conv_rhs => unfold cbUMulVecStep
      dsimp only
      set prev := CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k (by omega)
      rw [uCircOfCB_mkConst]
      dsimp only
      have hlenA : (List.ofFn a).length = W := List.length_ofFn
      have hmin : min k (List.ofFn a).length = k := by rw [hlenA]; omega
      have hsh : List.replicate (min k (List.ofFn a).length) (prev.cb'.mkConst false).wire ++
            (List.ofFn a).take ((List.ofFn a).length - k) =
          List.ofFn (fun i : Fin W => if h : k ≤ i.1 then a ⟨i.1 - k, by omega⟩ else (prev.cb'.mkConst false).wire) := by
        apply List.ext_getElem
        · simp [hlenA]; omega
        · intro i h1 h2
          simp only [List.length_ofFn] at h2
          rw [List.getElem_ofFn]
          by_cases hi : k ≤ i
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [hi, ↓reduceDIte, List.length_replicate, hmin, List.getElem_take, List.getElem_ofFn]
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [hi, ↓reduceDIte, List.getElem_replicate]
      have hbk : (List.ofFn b).getD k 0 = b ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        have hlt : k < W := hk
        simp [hlt]
      rw [hsh, hlenA, hbk, uCircOfCB_mkConstVec]
      dsimp only
      rw [uCircOfCB_mkMuxVec, uCircOfCB_mkAddVec]
  unfold cbUMulVec
  rw [List.length_ofFn, ← hgo W le_rfl]
  rfl

/-- `CircuitBuilder.mkSqrtVec` mirror (single step for bit `k = W - 1 - j` + fold over `j = 0..W-1`). -/
def cbUSqrtVecStep (a : List ℕ) (st : UCirc × List ℕ) (j : ℕ) : UCirc × List ℕ :=
  let W := a.length
  let W2 := 2 * W + 2
  let k := W - 1 - j
  let c0 := uConst st.1 false
  let pad := List.replicate (W + 2) c0.2
  let resExt := st.2 ++ pad
  let aExt := a ++ pad
  let bit2 := uConstPow2 c0.1 W2 k
  let cand2 := cbUAddVec bit2.1 resExt bit2.2
  let sq2 := cbUMulVec cand2.1 cand2.2 cand2.2
  let cmp := cbULeVec sq2.1 sq2.2 aExt
  let bitW := uConstPow2 cmp.1 W k
  let candW := cbUAddVec bitW.1 st.2 bitW.2
  uMuxVec candW.1 cmp.2 candW.2 st.2

def cbUSqrtVec (c : UCirc) (a : List ℕ) : UCirc × List ℕ :=
  let z := uConstNat c a.length 0
  (List.range a.length).foldl (cbUSqrtVecStep a) z

lemma cbUSqrtVecStep_enc_le (a : List ℕ) (c : UCirc) (res : List ℕ) (j : ℕ) (hres : res.length = a.length) :
    let W := a.length
    let r := cbUSqrtVecStep a (c, res) j
    let G := 120 * W ^ 2 + 400 * W + 300
    r.1.1 = c.1 ∧ r.1.2.1 ≤ c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold cbUSqrtVecStep
  dsimp only
  set W := a.length
  set W2 := 2 * W + 2
  set k := W - 1 - j
  set c0 := uConst c false
  set pad := List.replicate (W + 2) c0.2
  set resExt := res ++ pad
  set aExt := a ++ pad
  have hre_len : resExt.length = W2 := by simp [resExt, pad, hres, W2]; omega
  have hae_len : aExt.length = W2 := by simp [aExt, pad, W, W2]; omega
  set bit2 := uConstPow2 c0.1 W2 k
  set cand2 := cbUAddVec bit2.1 resExt bit2.2
  set sq2 := cbUMulVec cand2.1 cand2.2 cand2.2
  set cmp := cbULeVec sq2.1 sq2.2 aExt
  set bitW := uConstPow2 cmp.1 W k
  set candW := cbUAddVec bitW.1 res bitW.2
  obtain ⟨h1a, h1b, _, h1e⟩ := uConst_enc_le c false
  change c0.1.1 = c.1 at h1a
  change c0.1.2.1 = c.2.1 + 1 at h1b
  change (encUCirc c0.1).length ≤ (encUCirc c).length + 12 at h1e
  have hbit2_eq : bit2 = uConstNat c0.1 W2 (2 ^ k) := uConstPow2_eq_uConstNat c0.1 W2 k
  obtain ⟨h2a, h2b, h2l, _, h2e⟩ := hbit2_eq ▸ uConstNat_enc_le c0.1 W2 (2 ^ k)
  obtain ⟨h3a, h3b, h3l, _, h3e⟩ := cbUAddVec_enc_le bit2.1 resExt bit2.2
  change cand2.1.1 = bit2.1.1 at h3a
  change cand2.1.2.1 = bit2.1.2.1 + (20 * min resExt.length bit2.2.length + 1) at h3b
  change cand2.2.length = min resExt.length bit2.2.length at h3l
  change (encUCirc cand2.1).length ≤ (encUCirc bit2.1).length + (20 * min resExt.length bit2.2.length + 1) * (4 * natBitLen (uNumWires bit2.1 + (20 * min resExt.length bit2.2.length + 1)) + 14) at h3e
  rw [hre_len, h2l, min_self] at h3b h3l h3e
  obtain ⟨h4a, h4b, h4l, _, h4e⟩ := cbUMulVec_enc_le cand2.1 cand2.2 cand2.2 cand2.2.length le_rfl
  change sq2.1.1 = cand2.1.1 at h4a
  change sq2.1.2.1 = cand2.1.2.1 + (cand2.2.length + cand2.2.length * (28 * cand2.2.length + 2)) at h4b
  change sq2.2.length = cand2.2.length at h4l
  change (encUCirc sq2.1).length ≤ (encUCirc cand2.1).length + (cand2.2.length + cand2.2.length * (28 * cand2.2.length + 2)) * (4 * natBitLen (uNumWires cand2.1 + (cand2.2.length + cand2.2.length * (28 * cand2.2.length + 2))) + 14) at h4e
  rw [h3l] at h4b h4l h4e
  obtain ⟨h5a, h5b, _, h5e⟩ := cbULeVec_enc_le sq2.1 sq2.2 aExt
  change cmp.1.1 = sq2.1.1 at h5a
  change cmp.1.2.1 = sq2.1.2.1 + (sq2.2.length + 20 * min aExt.length sq2.2.length + 1) at h5b
  change (encUCirc cmp.1).length ≤ (encUCirc sq2.1).length + (sq2.2.length + 20 * min aExt.length sq2.2.length + 1) * (4 * natBitLen (uNumWires sq2.1 + (sq2.2.length + 20 * min aExt.length sq2.2.length + 1)) + 14) at h5e
  rw [h4l, hae_len, min_self] at h5b h5e
  have hbitW_eq : bitW = uConstNat cmp.1 W (2 ^ k) := uConstPow2_eq_uConstNat cmp.1 W k
  obtain ⟨h6a, h6b, h6l, _, h6e⟩ := hbitW_eq ▸ uConstNat_enc_le cmp.1 W (2 ^ k)
  obtain ⟨h7a, h7b, h7l, _, h7e⟩ := cbUAddVec_enc_le bitW.1 res bitW.2
  change candW.1.1 = bitW.1.1 at h7a
  change candW.1.2.1 = bitW.1.2.1 + (20 * min res.length bitW.2.length + 1) at h7b
  change candW.2.length = min res.length bitW.2.length at h7l
  change (encUCirc candW.1).length ≤ (encUCirc bitW.1).length + (20 * min res.length bitW.2.length + 1) * (4 * natBitLen (uNumWires bitW.1 + (20 * min res.length bitW.2.length + 1)) + 14) at h7e
  rw [hres, h6l, min_self] at h7b h7l h7e
  obtain ⟨h8a, h8b, h8l, h8m, h8e⟩ := uMuxVec_enc_le candW.1 cmp.2 candW.2 res
  rw [h7l] at h8b h8l h8m h8e
  -- Total gates added: `1 + W2 + (20*W2+1) + (W2 + W2*(28*W2+2)) + (21*W2+1) + W + (20*W+1) + 7*W`
  -- = `112 * W^2 + 340 * W + 216 ≤ 120 * W^2 + 400 * W + 300 = G`!
  set G := 120 * W ^ 2 + 400 * W + 300
  set g1 := 1
  set g2 := W2
  set g3 := 20 * W2 + 1
  set g4 := W2 + W2 * (28 * W2 + 2)
  set g5 := W2 + 20 * W2 + 1
  set g6 := W
  set g7 := 20 * W + 1
  set g8 := 7 * W
  have hGsum : g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 ≤ G := by
    have hsum : g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 = 112 * W ^ 2 + 342 * W + 206 := by
      dsimp only [g1, g2, g3, g4, g5, g6, g7, g8, W2]; ring
    rw [hsum]; dsimp only [G]; omega
  have hbl := fun (x : ℕ) (hx : x ≤ uNumWires c + G) => natBitLen_mono' hx
  have hnw1 : uNumWires c0.1 = uNumWires c + g1 := by unfold uNumWires; omega
  have hnw2 : uNumWires bit2.1 = uNumWires c + g1 + g2 := by unfold uNumWires; omega
  have hnw3 : uNumWires cand2.1 = uNumWires c + g1 + g2 + g3 := by unfold uNumWires; omega
  have hnw4 : uNumWires sq2.1 = uNumWires c + g1 + g2 + g3 + g4 := by unfold uNumWires; omega
  have hnw5 : uNumWires cmp.1 = uNumWires c + g1 + g2 + g3 + g4 + g5 := by unfold uNumWires; omega
  have hnw6 : uNumWires bitW.1 = uNumWires c + g1 + g2 + g3 + g4 + g5 + g6 := by unfold uNumWires; omega
  have hnw7 : uNumWires candW.1 = uNumWires c + g1 + g2 + g3 + g4 + g5 + g6 + g7 := by unfold uNumWires; omega
  set B := 4 * natBitLen (uNumWires c + G) + 14
  have hBpos : 18 ≤ B := by have := natBitLen_pos (uNumWires c + G); omega
  have he1 : (encUCirc c0.1).length ≤ (encUCirc c).length + g1 * B := by
    have : 12 ≤ g1 * B := by dsimp only [g1]; omega
    exact le_trans h1e (Nat.add_le_add_left this _)
  have he2 : (encUCirc bit2.1).length ≤ (encUCirc c0.1).length + g2 * B := by
    have hmul := Nat.mul_le_mul_left g2 (show 12 ≤ B by omega)
    exact le_trans h2e (Nat.add_le_add_left (by omega : 12 * g2 ≤ g2 * B) _)
  have he3 : (encUCirc cand2.1).length ≤ (encUCirc bit2.1).length + g3 * B := by
    have hb3 := hbl (uNumWires bit2.1 + g3) (by omega)
    have hmul := Nat.mul_le_mul_left g3 (show 4 * natBitLen (uNumWires bit2.1 + g3) + 14 ≤ B by omega)
    exact le_trans h3e (Nat.add_le_add_left hmul _)
  have he4 : (encUCirc sq2.1).length ≤ (encUCirc cand2.1).length + g4 * B := by
    have hb4 := hbl (uNumWires cand2.1 + g4) (by omega)
    have hmul := Nat.mul_le_mul_left g4 (show 4 * natBitLen (uNumWires cand2.1 + g4) + 14 ≤ B by omega)
    exact le_trans h4e (Nat.add_le_add_left hmul _)
  have he5 : (encUCirc cmp.1).length ≤ (encUCirc sq2.1).length + g5 * B := by
    have hb5 := hbl (uNumWires sq2.1 + g5) (by omega)
    have hmul := Nat.mul_le_mul_left g5 (show 4 * natBitLen (uNumWires sq2.1 + g5) + 14 ≤ B by omega)
    exact le_trans h5e (Nat.add_le_add_left hmul _)
  have he6 : (encUCirc bitW.1).length ≤ (encUCirc cmp.1).length + g6 * B := by
    have hmul := Nat.mul_le_mul_left g6 (show 12 ≤ B by omega)
    exact le_trans h6e (Nat.add_le_add_left (by omega : 12 * g6 ≤ g6 * B) _)
  have he7 : (encUCirc candW.1).length ≤ (encUCirc bitW.1).length + g7 * B := by
    have hb7 := hbl (uNumWires bitW.1 + g7) (by omega)
    have hmul := Nat.mul_le_mul_left g7 (show 4 * natBitLen (uNumWires bitW.1 + g7) + 14 ≤ B by omega)
    exact le_trans h7e (Nat.add_le_add_left hmul _)
  have he8 : (encUCirc (uMuxVec candW.1 cmp.2 candW.2 res).1).length ≤ (encUCirc candW.1).length + g8 * B := by
    have hb8 := hbl (uNumWires candW.1 + 7 * W) (by omega)
    have hmul := Nat.mul_le_mul_left W (show 28 * natBitLen (uNumWires candW.1 + 7 * W) + 98 ≤ 7 * B by dsimp only [B]; omega)
    have hring : W * (7 * B) = g8 * B := by dsimp only [g8]; ring
    rw [hring] at hmul
    exact le_trans h8e (Nat.add_le_add_left hmul _)
  have htot : g1 * B + g2 * B + g3 * B + g4 * B + g5 * B + g6 * B + g7 * B + g8 * B ≤ G * B := by
    have hsum_mul : g1 * B + g2 * B + g3 * B + g4 * B + g5 * B + g6 * B + g7 * B + g8 * B =
        (g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8) * B := by ring
    rw [hsum_mul]; exact Nat.mul_le_mul_right B hGsum
  refine ⟨by omega, by omega, h8l, fun w hw => by have := h8m w hw; omega, ?_⟩
  linarith only [he1, he2, he3, he4, he5, he6, he7, he8, htot]

lemma cbUSqrtVec_enc_le (c : UCirc) (a : List ℕ) (m : ℕ) :
    let W := a.length
    let r := (List.range m).foldl (cbUSqrtVecStep a) (uConstNat c W 0)
    let G := W + m * (120 * W ^ 2 + 400 * W + 300)
    r.1.1 = c.1 ∧ r.1.2.1 ≤ c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction m with
  | zero =>
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uConstNat_enc_le c a.length 0
    refine ⟨h1a, by simpa using le_of_eq h1b, h1l, by simpa using h1m, ?_⟩
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    have := natBitLen_pos (uNumWires c + a.length)
    have hmul := Nat.mul_le_mul_left a.length (show 12 ≤ 4 * natBitLen (uNumWires c + a.length) + 14 by omega)
    omega
  | succ m ih =>
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := ih
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range m).foldl (cbUSqrtVecStep a) (uConstNat c a.length 0)
    obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := cbUSqrtVecStep_enc_le a prev.1 prev.2 m h1l
    have heta : (prev.1, prev.2) = prev := Prod.eta prev
    rw [heta] at h2a h2b h2l h2m h2e
    set W := a.length
    set stepG := 120 * W ^ 2 + 400 * W + 300
    set G0 := W + m * stepG
    set G1 := W + (m + 1) * stepG
    have hG : G0 + stepG = G1 := by dsimp only [G0, G1]; ring
    have hnw : uNumWires prev.1 ≤ uNumWires c + G0 := by unfold uNumWires; omega
    have hbl1 : natBitLen (uNumWires c + G0) ≤ natBitLen (uNumWires c + G1) := natBitLen_mono' (by omega)
    have hbl2 : natBitLen (uNumWires prev.1 + stepG) ≤ natBitLen (uNumWires c + G1) := natBitLen_mono' (by omega)
    have hmul1 := Nat.mul_le_mul_left G0 (by omega : 4 * natBitLen (uNumWires c + G0) + 14 ≤ 4 * natBitLen (uNumWires c + G1) + 14)
    have hmul2 := Nat.mul_le_mul_left stepG (by omega : 4 * natBitLen (uNumWires prev.1 + stepG) + 14 ≤ 4 * natBitLen (uNumWires c + G1) + 14)
    have hring : G1 * (4 * natBitLen (uNumWires c + G1) + 14) =
        G0 * (4 * natBitLen (uNumWires c + G1) + 14) + stepG * (4 * natBitLen (uNumWires c + G1) + 14) := by
      rw [← hG]; ring
    refine ⟨by omega, by omega, h2l, fun w hw => by have := h2m w hw; omega, by omega⟩

private lemma cbUSqrtVecStep_polyTM :
    PolyTM (encProd (encList encNat) (encProd (encProd encUCirc (encList encNat)) encNat))
      (encProd encUCirc (encList encNat))
      (fun q => cbUSqrtVecStep q.1 q.2.1 q.2.2) := by
  let eSt := encProd encUCirc (encList encNat)
  let eQ := encProd (encList encNat) (encProd eSt encNat)
  let eC0 := encProd encUCirc encNat
  -- Stage 1: `q ↦ (q, uConst q.2.1.1 false)`
  let f1 : (List ℕ × (UCirc × List ℕ) × ℕ) → (List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ) :=
    fun q => (q, uConst q.2.1.1 false)
  have h1 : PolyTM eQ (encProd eQ eC0) f1 :=
    PolyTM.pair (PolyTM.id eQ) (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.const eQ encBool false)) uConst_polyTM)
  -- Stage 2: `(q, c0) ↦ ((q, c0), uConstPow2 c0.1 (2 * q.1.length + 2) (q.1.length - 1 - q.2.2))`
  let eQC := encProd eQ eC0
  let f2 : ((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) → ((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ) :=
    fun p => (p, uConstPow2 p.2.1 (2 * p.1.1.length + 2) (p.1.1.length - 1 - p.1.2.2))
  have h2 : PolyTM eQC (encProd eQC eSt) f2 := by
    have hW : PolyTM eQC encNat (fun p => p.1.1.length) :=
      PolyTM.comp' (PolyTM.fst_of PolyTM.fst) (PolyTM.listLen splitEncNat)
    have hW2 : PolyTM eQC encNat (fun p => 2 * p.1.1.length + 2) :=
      PolyTM.comp' (g := fun n => n + 2) (PolyTM.comp' (g := fun n => 2 * n) hW PolyTM.natMul2) (PolyTM.natAddConst 2)
    have hW2U : PolyTM eQC encUnary (fun p => 2 * p.1.1.length + 2) :=
      PolyTM.natToUnary hW2 (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) (fun p => by
        have ha := encList_length_ge encNat p.1.1
        have hle := le_trans (left_le_encProd_length (encList encNat) (encProd eSt encNat) p.1) (left_le_encProd_length eQ eC0 p)
        dsimp only [eQC, eQ] at hle ⊢; simp; omega)
    have hK : PolyTM eQC encNat (fun p => p.1.1.length - 1 - p.1.2.2) :=
      PolyTM.comp₂ (PolyTM.comp₂ hW (PolyTM.const eQC encNat 1) PolyTM.natSub) (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natSub
    exact PolyTM.pair (PolyTM.id eQC) (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair hW2U hK)) uConstPow2_polyTM)
  -- Stage 3: `((q, c0), bit2) ↦ ((q, c0), cbUAddVec bit2.1 (q.2.1.2 ++ pad) bit2.2)`
  let eQCS := encProd eQC eSt
  let f3 : (((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ)) →
      ((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ) :=
    fun p => (p.1, cbUAddVec p.2.1 (p.1.1.2.1.2 ++ List.replicate (p.1.1.1.length + 2) p.1.2.2) p.2.2)
  have h3 : PolyTM eQCS eQCS f3 := by
    have hW : PolyTM eQCS encNat (fun p => p.1.1.1.length) :=
      PolyTM.comp' (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.listLen splitEncNat)
    have hPad : PolyTM eQCS (encList encNat) (fun p => List.replicate (p.1.1.1.length + 2) p.1.2.2) :=
      PolyTM.listReplicate_on (PolyTM.comp' (g := fun n => n + 2) hW (PolyTM.natAddConst 2))
        (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (Polynomial.X + Polynomial.C 2) (fun p => by
          have ha := encList_length_ge encNat p.1.1.1
          have hle := le_trans (left_le_encProd_length (encList encNat) (encProd eSt encNat) p.1.1)
            (le_trans (left_le_encProd_length eQ eC0 p.1) (left_le_encProd_length eQC eSt p))
          dsimp only [eQCS, eQC, eQ] at hle ⊢; simp; omega)
    have hResExt := PolyTM.comp₂ (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))) hPad (PolyTM.listAppend encNat)
    exact PolyTM.pair PolyTM.fst (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair hResExt (PolyTM.snd_of PolyTM.snd))) cbUAddVec_polyTM)
  -- Stage 4: `((q, c0), cand2) ↦ ((q, c0), cbUMulVec cand2.1 cand2.2 cand2.2)`
  let f4 : (((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ)) →
      ((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ) :=
    fun p => (p.1, cbUMulVec p.2.1 p.2.2 p.2.2)
  have h4 : PolyTM eQCS eQCS f4 :=
    PolyTM.pair PolyTM.fst (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of PolyTM.snd))) cbUMulVec_polyTM)
  -- Stage 5: `((q, c0), sq2) ↦ (q, cbULeVec sq2.1 sq2.2 (q.1 ++ pad))`
  let f5 : (((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) × (UCirc × List ℕ)) →
      (List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ) :=
    fun p => (p.1.1, cbULeVec p.2.1 p.2.2 (p.1.1.1 ++ List.replicate (p.1.1.1.length + 2) p.1.2.2))
  have h5 : PolyTM eQCS eQC f5 := by
    have hW : PolyTM eQCS encNat (fun p => p.1.1.1.length) :=
      PolyTM.comp' (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.listLen splitEncNat)
    have hPad : PolyTM eQCS (encList encNat) (fun p => List.replicate (p.1.1.1.length + 2) p.1.2.2) :=
      PolyTM.listReplicate_on (PolyTM.comp' (g := fun n => n + 2) hW (PolyTM.natAddConst 2))
        (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (Polynomial.X + Polynomial.C 2) (fun p => by
          have ha := encList_length_ge encNat p.1.1.1
          have hle := le_trans (left_le_encProd_length (encList encNat) (encProd eSt encNat) p.1.1)
            (le_trans (left_le_encProd_length eQ eC0 p.1) (left_le_encProd_length eQC eSt p))
          dsimp only [eQCS, eQC, eQ] at hle ⊢; simp; omega)
    have hAExt := PolyTM.comp₂ (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) hPad (PolyTM.listAppend encNat)
    exact PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) hAExt)) cbULeVec_polyTM)
  -- Stage 6: `(q, cmp) ↦ ((q, cmp.2), uConstPow2 cmp.1 q.1.length (q.1.length - 1 - q.2.2))`
  let eQN := encProd eQ encNat
  let f6 : ((List ℕ × (UCirc × List ℕ) × ℕ) × (UCirc × ℕ)) → ((List ℕ × (UCirc × List ℕ) × ℕ) × ℕ) × (UCirc × List ℕ) :=
    fun p => ((p.1, p.2.2), uConstPow2 p.2.1 p.1.1.length (p.1.1.length - 1 - p.1.2.2))
  have h6 : PolyTM eQC (encProd eQN eSt) f6 := by
    have hW : PolyTM eQC encNat (fun p => p.1.1.length) :=
      PolyTM.comp' (PolyTM.fst_of PolyTM.fst) (PolyTM.listLen splitEncNat)
    have hWU : PolyTM eQC encUnary (fun p => p.1.1.length) :=
      PolyTM.natToUnary hW Polynomial.X (fun p => by
        have ha := encList_length_ge encNat p.1.1
        have hle := le_trans (left_le_encProd_length (encList encNat) (encProd eSt encNat) p.1) (left_le_encProd_length eQ eC0 p)
        dsimp only [eQC, eQ] at hle ⊢; simp; omega)
    have hK : PolyTM eQC encNat (fun p => p.1.1.length - 1 - p.1.2.2) :=
      PolyTM.comp₂ (PolyTM.comp₂ hW (PolyTM.const eQC encNat 1) PolyTM.natSub) (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natSub
    exact PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair hWU hK)) uConstPow2_polyTM)
  -- Stage 7: `((q, cmpW), bitW) ↦ ((q, cmpW), cbUAddVec bitW.1 q.2.1.2 bitW.2)`
  let eQNS := encProd eQN eSt
  let f7 : (((List ℕ × (UCirc × List ℕ) × ℕ) × ℕ) × (UCirc × List ℕ)) →
      ((List ℕ × (UCirc × List ℕ) × ℕ) × ℕ) × (UCirc × List ℕ) :=
    fun p => (p.1, cbUAddVec p.2.1 p.1.1.2.1.2 p.2.2)
  have h7 : PolyTM eQNS eQNS f7 :=
    PolyTM.pair PolyTM.fst (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))) (PolyTM.snd_of PolyTM.snd))) cbUAddVec_polyTM)
  -- Stage 8: `((q, cmpW), candW) ↦ uMuxVec candW.1 cmpW candW.2 q.2.1.2`
  let f8 : (((List ℕ × (UCirc × List ℕ) × ℕ) × ℕ) × (UCirc × List ℕ)) → (UCirc × List ℕ) :=
    fun p => uMuxVec p.2.1 p.1.2 p.2.2 p.1.1.2.1.2
  have h8 : PolyTM eQNS eSt f8 :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.snd_of PolyTM.fst)
        (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))))) uMuxVec_polyTM
  have hAll := h1.comp' h2 |>.comp' h3 |>.comp' h4 |>.comp' h5 |>.comp' h6 |>.comp' h7 |>.comp' h8
  exact PolyTM.of_eq (fun q => rfl) hAll

lemma cbUSqrtVec_polyTM :
    PolyTM (encProd encUCirc (encList encNat)) (encProd encUCirc (encList encNat))
      (fun p => cbUSqrtVec p.1 p.2) := by
  let eIn := encProd encUCirc (encList encNat)
  let eSt := encProd encUCirc (encList encNat)
  have hW : PolyTM eIn encNat (fun p => p.2.length) := PolyTM.comp' PolyTM.snd (PolyTM.listLen splitEncNat)
  have hWU : PolyTM eIn encUnary (fun p => p.2.length) :=
    PolyTM.natToUnary hW Polynomial.X (fun p => by
      have h1 := encList_length_ge encNat p.2
      have h2 := right_le_encProd_length encUCirc (encList encNat) p
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
  have hInit : PolyTM eIn eSt (fun p => uConstNat p.1 p.2.length 0) :=
    PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.pair hWU (PolyTM.const eIn encNat 0))) uConstNat_polyTM
  let B : Polynomial ℕ := Polynomial.C 8000000 * Polynomial.X ^ 6 + Polynomial.C 1000000 * Polynomial.X + Polynomial.C 1000000
  exact PolyTM.natLoop_on (ea := encList encNat) (es := eSt) (eg := eIn) PolyTM.snd hInit hW Polynomial.X
    (fun p => by
      have h1 := encList_length_ge encNat p.2
      have h2 := right_le_encProd_length encUCirc (encList encNat) p
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
    cbUSqrtVecStep_polyTM B (fun p m hm => by
      rcases p with ⟨c, a⟩
      dsimp only at hm
      set X := (eIn (c, a)).length
      have hc_le : (encUCirc c).length ≤ X := left_le_encProd_length encUCirc _ (c, a)
      have ha_le : (encList encNat a).length ≤ X := right_le_encProd_length encUCirc _ (c, a)
      have hW_le : a.length ≤ X := by have := encList_length_ge encNat a; omega
      have hX_pos : 1 ≤ X := by have := encList_length_ge encNat a; omega
      obtain ⟨_, _, hrl, hrm, hre⟩ := cbUSqrtVec_enc_le c a m
      set r := (List.range m).foldl (cbUSqrtVecStep a) (uConstNat c a.length 0)
      set G := a.length + m * (120 * a.length ^ 2 + 400 * a.length + 300)
      have hsq : X ≤ X ^ 2 := by nlinarith [pow_two X]
      have hcu : X ^ 2 ≤ X ^ 3 := by nlinarith [pow_succ X 2]
      have hq4 : X ^ 3 ≤ X ^ 4 := by nlinarith [pow_succ X 3]
      have hq5 : X ^ 4 ≤ X ^ 5 := by nlinarith [pow_succ X 4]
      have hq6 : X ^ 5 ≤ X ^ 6 := by nlinarith [pow_succ X 5]
      have hG_le : G ≤ 830 * X ^ 3 := by
        have h1 : a.length ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hW_le 2
        have h2 : 120 * a.length ^ 2 + 400 * a.length + 300 ≤ 820 * X ^ 2 := by nlinarith
        have h3 : m * (120 * a.length ^ 2 + 400 * a.length + 300) ≤ X * (820 * X ^ 2) := Nat.mul_le_mul (by omega) h2
        have h4 : X * (820 * X ^ 2) = 820 * X ^ 3 := by ring
        dsimp only [G]; omega
      have hnw_bl : natBitLen (uNumWires c + G) ≤ 840 * X ^ 3 + 10 := by
        have h1 : natBitLen c.1 ≤ X := le_trans (natBitLen_le_encNat_length c.1) (le_trans (left_le_encProd_length encNat _ c) hc_le)
        have h2 : natBitLen c.2.1 ≤ X := le_trans (natBitLen_le_encNat_length c.2.1)
          (le_trans (left_le_encProd_length encNat _ c.2) (le_trans (right_le_encProd_length encNat _ c) hc_le))
        have h3 := natBitLen_add_le' c.1 c.2.1
        have h4 : natBitLen G ≤ 830 * X ^ 3 + 1 := by unfold natBitLen; have := Nat.log_le_self 2 G; omega
        have h5 := natBitLen_add_le' (uNumWires c) G
        unfold uNumWires at h5 ⊢; omega
      have hr1 : (encUCirc r.1).length ≤ X + 830 * X ^ 3 * (4 * (840 * X ^ 3 + 10) + 14) := by
        have hmul := Nat.mul_le_mul hG_le (by omega : 4 * natBitLen (uNumWires c + G) + 14 ≤ 4 * (840 * X ^ 3 + 10) + 14)
        omega
      have hr2 : (encList encNat r.2).length ≤ X * (1680 * X ^ 3 + 23) + 1 := by
        have h1 := encList_length_le_of_forall encNat r.2 (1680 * X ^ 3 + 22) (fun w hw => by
          have hlt := hrm w hw
          have hbl := natBitLen_mono' (le_of_lt hlt)
          have he := encNat_length_le w; omega)
        have hmul := Nat.mul_le_mul (by omega : r.2.length ≤ X) (le_refl (1680 * X ^ 3 + 22 + 1))
        have h23 : 1680 * X ^ 3 + 22 + 1 = 1680 * X ^ 3 + 23 := by omega
        rw [h23] at h1 hmul
        omega
      have hlen_st : (eSt r).length = 2 * (encUCirc r.1).length + 1 + (encList encNat r.2).length :=
        encProd_length encUCirc (encList encNat) r
      change (eSt r).length ≤ B.eval X
      rw [hlen_st]
      have hB : B.eval X = 8000000 * X ^ 6 + 1000000 * X + 1000000 := by simp [B]
      rw [hB]
      have h6eq : X ^ 3 * X ^ 3 = X ^ 6 := by ring
      have h4eq : X * X ^ 3 = X ^ 4 := by ring
      have h_r1' : 2 * (encUCirc r.1).length ≤ 2 * X + 6000000 * X ^ 6 := by
        have : 830 * X ^ 3 * (4 * (840 * X ^ 3 + 10) + 14) = 2788800 * (X ^ 3 * X ^ 3) + 44820 * X ^ 3 := by ring
        rw [h6eq] at this; omega
      have h_r2' : (encList encNat r.2).length ≤ 1680 * X ^ 4 + 23 * X + 1 := by
        have : X * (1680 * X ^ 3 + 23) = 1680 * (X * X ^ 3) + 23 * X := by ring
        rw [h4eq] at this; omega
      omega)

set_option maxHeartbeats 800000 in
lemma uCircOfCB_mkSqrtVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires)
    {sa : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hbound : ∀ w, sa w < 2 ^ W) :
    cbUSqrtVec (uCircOfCB cb) (List.ofFn a) =
      (uCircOfCB (cb.mkSqrtVec W a ha hsa hbound).cb',
       List.ofFn (cb.mkSqrtVec W a ha hsa hbound).wires) := by
  have hgo : ∀ (rem : ℕ) (hrem : rem ≤ W) (cur : CircuitBuilder numInputs) (hext : cb.Extends cur)
      (res : Fin W → ℕ) (hres : ∀ i, res i < cur.numWires)
      (sres : (Fin numInputs → Bool) → ℕ)
      (hsres : ∀ w, CircuitBuilder.natVal (fun i => cur.eval w (res i) (hres i)) = sres w % 2 ^ W)
      (hlo : ∀ w, sres w ≤ Nat.sqrt (sa w))
      (hhi : ∀ w, Nat.sqrt (sa w) < sres w + 2 ^ rem),
      uCircOfCB (CircuitBuilder.mkSqrtVec.go cb W a ha hsa hbound rem hrem cur hext res hres hsres hlo hhi).cb' =
        (((List.range rem).map (fun t => W - rem + t)).foldl (cbUSqrtVecStep (List.ofFn a))
          (uCircOfCB cur, List.ofFn res)).1 ∧
      List.ofFn (CircuitBuilder.mkSqrtVec.go cb W a ha hsa hbound rem hrem cur hext res hres hsres hlo hhi).wires =
        (((List.range rem).map (fun t => W - rem + t)).foldl (cbUSqrtVecStep (List.ofFn a))
          (uCircOfCB cur, List.ofFn res)).2 := by
    intro rem; induction rem with
    | zero =>
      intro _ cur hext res hres sres hsres hlo hhi
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk cur hext res hres sres hsres hlo hhi
      have hrmap : (List.range (k + 1)).map (fun t => W - (k + 1) + t) =
          (W - (k + 1)) :: (List.range k).map (fun t => W - k + t) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_range] at h1
          cases i with
          | zero => simp
          | succ i => simp; omega
      have hk_eq : (List.ofFn a).length - 1 - (W - (k + 1)) = k := by simp; omega
      have hpad : ∀ (xs : Fin W → ℕ) (c0w : ℕ),
          List.ofFn xs ++ List.replicate ((List.ofFn a).length + 2) c0w =
          List.ofFn (fun i : Fin (2 * W + 2) => if h : i.1 < W then xs ⟨i.1, h⟩ else c0w) := by
        intro xs c0w
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.length_ofFn] at h2
          rw [List.getElem_ofFn]
          by_cases hi : i < W
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [hi, ↓reduceDIte, List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [hi, ↓reduceDIte, List.getElem_replicate]
      have hpRes := hpad res (cur.mkConst false).wire
      have hpA := hpad a (cur.mkConst false).wire
      have hStepEq : ∀ {c1 : CircuitBuilder numInputs} {w1 : Fin (2 * W + 2) → ℕ}
          {c2 : CircuitBuilder numInputs} {w2 : Fin (2 * W + 2) → ℕ}
          {c3 : CircuitBuilder numInputs} {w3 : Fin (2 * W + 2) → ℕ}
          {c4 : CircuitBuilder numInputs} {w4 : ℕ},
          (uCircOfCB c4, w4) = cbULeVec (uCircOfCB c3) (List.ofFn w3) (List.ofFn a ++ List.replicate (W + 2) (uConst (uCircOfCB cur) false).2) →
          (uCircOfCB c3, List.ofFn w3) = cbUMulVec (uCircOfCB c2) (List.ofFn w2) (List.ofFn w2) →
          (uCircOfCB c2, List.ofFn w2) = cbUAddVec (uCircOfCB c1) (List.ofFn res ++ List.replicate (W + 2) (uConst (uCircOfCB cur) false).2) (List.ofFn w1) →
          (uCircOfCB c1, List.ofFn w1) = uConstNat (uConst (uCircOfCB cur) false).1 (2 * W + 2) (2 ^ k) →
          (uCircOfCB c4, w4) =
            let c0 := uConst (uCircOfCB cur) false
            let pad := List.replicate (W + 2) c0.2
            let bit2 := uConstNat c0.1 (2 * W + 2) (2 ^ k)
            let cand2 := cbUAddVec bit2.1 (List.ofFn res ++ pad) bit2.2
            let sq2 := cbUMulVec cand2.1 cand2.2 cand2.2
            cbULeVec sq2.1 sq2.2 (List.ofFn a ++ pad) := by
        intro c1 w1 c2 w2 c3 w3 c4 w4 h4 h3 h2 h1
        have h3a := congrArg Prod.fst h3; have h3b := congrArg Prod.snd h3
        have h2a := congrArg Prod.fst h2; have h2b := congrArg Prod.snd h2
        have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
        dsimp only at h1a h1b h2a h2b h3a h3b ⊢
        rw [h4, h3a, h3b, h2a, h2b, h1a, h1b]
      have hTailEq : ∀ (c4 : CircuitBuilder numInputs) (w4 : ℕ)
          (c5 : CircuitBuilder numInputs) (w5 : Fin W → ℕ)
          (c6 : CircuitBuilder numInputs) (w6 : Fin W → ℕ)
          (c7 : CircuitBuilder numInputs) (w7 : Fin W → ℕ),
          (uCircOfCB c4, w4) =
            (let c0 := uConst (uCircOfCB cur) false
             let pad := List.replicate (W + 2) c0.2
             let bit2 := uConstNat c0.1 (2 * W + 2) (2 ^ k)
             let cand2 := cbUAddVec bit2.1 (List.ofFn res ++ pad) bit2.2
             let sq2 := cbUMulVec cand2.1 cand2.2 cand2.2
             cbULeVec sq2.1 sq2.2 (List.ofFn a ++ pad)) →
          (uCircOfCB c5, List.ofFn w5) = uConstNat (uCircOfCB c4) W (2 ^ k) →
          (uCircOfCB c6, List.ofFn w6) = cbUAddVec (uCircOfCB c5) (List.ofFn res) (List.ofFn w5) →
          (uCircOfCB c7, List.ofFn w7) = uMuxVec (uCircOfCB c6) w4 (List.ofFn w6) (List.ofFn res) →
          (uCircOfCB c7, List.ofFn w7) = cbUSqrtVecStep (List.ofFn a) (uCircOfCB cur, List.ofFn res) (W - (k + 1)) := by
        intro c4 w4 c5 w5 c6 w6 c7 w7 h4 h5 h6 h7
        have h6a := congrArg Prod.fst h6; have h6b := congrArg Prod.snd h6
        have h5a := congrArg Prod.fst h5; have h5b := congrArg Prod.snd h5
        have h4a := congrArg Prod.fst h4; have h4b := congrArg Prod.snd h4
        dsimp only at h4a h4b h5a h5b h6a h6b
        unfold cbUSqrtVecStep; dsimp only
        rw [hk_eq, List.length_ofFn, uConstPow2_eq_uConstNat, uConstPow2_eq_uConstNat]
        rw [h7, h6a, h6b, h5a, h5b, h4a, h4b]
      have hpad0 : (List.ofFn a).length = W := List.length_ofFn
      rw [hpad0] at hpRes hpA
      have hpRes' : List.ofFn res ++ List.replicate (W + 2) (uConst (uCircOfCB cur) false).2 =
          List.ofFn (fun i : Fin (2 * W + 2) => if h : i.1 < W then res ⟨i.1, h⟩ else (cur.mkConst false).wire) := by
        rw [uCircOfCB_mkConst]; exact hpRes
      have hpA' : List.ofFn a ++ List.replicate (W + 2) (uConst (uCircOfCB cur) false).2 =
          List.ofFn (fun i : Fin (2 * W + 2) => if h : i.1 < W then a ⟨i.1, h⟩ else (cur.mkConst false).wire) := by
        rw [uCircOfCB_mkConst]; exact hpA
      have hbit2_c0 : uConstNat (uConst (uCircOfCB cur) false).1 (2 * W + 2) (2 ^ k) =
          uConstNat (uCircOfCB (cur.mkConst false).cb') (2 * W + 2) (2 ^ k) := by
        rw [uCircOfCB_mkConst]
      constructor
      · rw [hrmap, List.foldl_cons]
        unfold CircuitBuilder.mkSqrtVec.go
        dsimp only []
        refine (ih (by omega) ..).1.trans ?_
        apply congrArg Prod.fst
        apply congrArg (List.foldl (cbUSqrtVecStep (List.ofFn a)) · ((List.range k).map fun t => W - k + t))
        refine hTailEq _ _ _ _ _ _ _ _ ?_ (uCircOfCB_mkConstVec ..).symm (uCircOfCB_mkAddVec ..).symm (uCircOfCB_mkMuxVec ..).symm
        apply hStepEq
        · rw [hpA']; exact (uCircOfCB_mkLeVec ..).symm
        · exact (uCircOfCB_mkMulVec ..).symm
        · rw [hpRes']; exact (uCircOfCB_mkAddVec ..).symm
        · rw [hbit2_c0]; exact (uCircOfCB_mkConstVec ..).symm
      · rw [hrmap, List.foldl_cons]
        unfold CircuitBuilder.mkSqrtVec.go
        dsimp only []
        refine (ih (by omega) ..).2.trans ?_
        apply congrArg Prod.snd
        apply congrArg (List.foldl (cbUSqrtVecStep (List.ofFn a)) · ((List.range k).map fun t => W - k + t))
        refine hTailEq _ _ _ _ _ _ _ _ ?_ (uCircOfCB_mkConstVec ..).symm (uCircOfCB_mkAddVec ..).symm (uCircOfCB_mkMuxVec ..).symm
        apply hStepEq
        · rw [hpA']; exact (uCircOfCB_mkLeVec ..).symm
        · exact (uCircOfCB_mkMulVec ..).symm
        · rw [hpRes']; exact (uCircOfCB_mkAddVec ..).symm
        · rw [hbit2_c0]; exact (uCircOfCB_mkConstVec ..).symm
  unfold cbUSqrtVec CircuitBuilder.mkSqrtVec
  dsimp only
  rw [List.length_ofFn, uCircOfCB_mkConstVec]
  have hmapW : (List.range W).map (fun t => W - W + t) = List.range W := by
    apply List.ext_getElem <;> simp
  rw [← hmapW]
  have hW := hgo W le_rfl (cb.mkConstVec W 0).cb' (cb.mkConstVec W 0).ext (cb.mkConstVec W 0).wires (cb.mkConstVec W 0).lt
    (fun _ => 0) (cb.mkConstVec W 0).correct (fun _ => Nat.zero_le _)
    (fun w => by simp only [zero_add]; exact lt_of_le_of_lt (Nat.sqrt_le_self _) (hbound w))
  exact Prod.ext hW.1.symm hW.2.symm

/-- `mkNegTwosVec` mirror (`uConstAllTrue` + `cbUMulVec`). -/
def cbUNegTwosVec (c : UCirc) (a : List ℕ) : UCirc × List ℕ :=
  let wm1 := uConstAllTrue c a.length
  cbUMulVec wm1.1 wm1.2 a

lemma cbUNegTwosVec_polyTM :
    PolyTM (encProd encUCirc (encList encNat)) (encProd encUCirc (encList encNat))
      (fun p => cbUNegTwosVec p.1 p.2) := by
  let eIn := encProd encUCirc (encList encNat)
  have hW : PolyTM eIn encNat (fun p => p.2.length) := PolyTM.comp' PolyTM.snd (PolyTM.listLen splitEncNat)
  have hWU : PolyTM eIn encUnary (fun p => p.2.length) :=
    PolyTM.natToUnary hW Polynomial.X (fun p => by
      have h1 := encList_length_ge encNat p.2
      have h2 := right_le_encProd_length encUCirc (encList encNat) p
      dsimp only [eIn]; simp only [Polynomial.eval_X]; omega)
  have hM1 := PolyTM.comp' (PolyTM.pair PolyTM.fst hWU) uConstAllTrue_polyTM
  exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hM1) (PolyTM.pair (PolyTM.snd_of hM1) PolyTM.snd)) cbUMulVec_polyTM

lemma cbUNegTwosVec_enc_le (c : UCirc) (a : List ℕ) :
    let W := a.length
    let r := cbUNegTwosVec c a
    let G := 2 * W + W * (28 * W + 2)
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold cbUNegTwosVec
  dsimp only [cbUMulVec]
  set W := a.length
  have hm1_eq : uConstAllTrue c W = uConstNat c W (CircuitBuilder.intToTwosNat W (-1)) := uConstAllTrue_eq_intToTwosNat c W
  obtain ⟨h1a, h1b, h1l, _, h1e⟩ := hm1_eq ▸ uConstNat_enc_le c W (CircuitBuilder.intToTwosNat W (-1))
  obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := cbUMulVec_enc_le (uConstAllTrue c W).1 (uConstAllTrue c W).2 a (uConstAllTrue c W).2.length le_rfl
  rw [h1l] at h2a h2b h2l h2m h2e ⊢
  set G := 2 * W + W * (28 * W + 2)
  have hnw : uNumWires (uConstAllTrue c W).1 = uNumWires c + W := by unfold uNumWires; omega
  rw [hnw] at h2m h2e
  have hnw2 : uNumWires c + W + (W + W * (28 * W + 2)) = uNumWires c + G := by dsimp only [G]; omega
  rw [hnw2] at h2m h2e
  have hring : G * (4 * natBitLen (uNumWires c + G) + 14) =
      W * (4 * natBitLen (uNumWires c + G) + 14) + (W + W * (28 * W + 2)) * (4 * natBitLen (uNumWires c + G) + 14) := by
    dsimp only [G]; ring
  have h12 : 12 * W ≤ W * (4 * natBitLen (uNumWires c + G) + 14) := by
    have := natBitLen_pos (uNumWires c + G)
    have hmul := Nat.mul_le_mul_left W (show 12 ≤ 4 * natBitLen (uNumWires c + G) + 14 by omega)
    omega
  exact ⟨by omega, by omega, h2l, h2m, by omega⟩

lemma uCircOfCB_mkNegTwosVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) :
    cbUNegTwosVec (uCircOfCB cb) (List.ofFn a) =
      (uCircOfCB (mkNegTwosVec cb W a ha).cb', List.ofFn (mkNegTwosVec cb W a ha).wires) := by
  unfold cbUNegTwosVec mkNegTwosVec
  rw [List.length_ofFn, uConstAllTrue_eq_intToTwosNat, uCircOfCB_mkConstVec]
  dsimp only
  rw [uCircOfCB_mkMulVec]

end CBPrimitives

/-! ## Section 2B: `PLLETRInstance` Parsing, RPN Tokenization, and Parameter Computations -/

section PLLETRParsing

/-- Untyped sparse monomial `(coeff, exps)` matching `encSparseMonomial` bit-for-bit. -/
abbrev UMon := ℤ × List ℕ

def encUMon (m : UMon) : List Bool :=
  encInt m.1 ++ encList encUnary m.2

lemma splitEncUMon : HasPolySplitter encUMon :=
  splitEncInt.append (splitEncList splitEncUnary)

/-- Untyped sparse polynomial `List UMon` matching `encSparsePoly` bit-for-bit. -/
abbrev UPoly := List UMon

def encUPoly : UPoly → List Bool := encList encUMon

lemma splitEncUPoly : HasPolySplitter encUPoly := splitEncList splitEncUMon

def uMonOf {n : ℕ} (mon : SparseMonomial n) : UMon :=
  (mon.coeff, List.ofFn mon.exps)

def uPolyOf {n : ℕ} (f : SparsePoly n) : UPoly :=
  f.map uMonOf

lemma encUMon_uMonOf {n : ℕ} (mon : SparseMonomial n) :
    encUMon (uMonOf mon) = encSparseMonomial mon := rfl

lemma encUPoly_uPolyOf {n : ℕ} (f : SparsePoly n) :
    encUPoly (uPolyOf f) = encSparsePoly f := by
  unfold encUPoly uPolyOf encSparsePoly
  induction f with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encList, encUMon_uMonOf, ih]

/-- Untyped quantifier-free formula matching `encQFFormula` bit-for-bit. -/
inductive UQFFormula : Type
  | eqZero (f : UPoly)
  | geZero (f : UPoly)
  | const (b : Bool)
  | not (ψ : UQFFormula)
  | and (ψ₁ ψ₂ : UQFFormula)
  | or (ψ₁ ψ₂ : UQFFormula)

def encUQFFormula : UQFFormula → List Bool
  | .eqZero f => false :: false :: false :: encUPoly f
  | .geZero f => false :: false :: true :: encUPoly f
  | .const b => false :: true :: [b]
  | .not ψ => true :: false :: false :: encUQFFormula ψ
  | .and ψ₁ ψ₂ => true :: false :: true :: (encUQFFormula ψ₁ ++ encUQFFormula ψ₂)
  | .or ψ₁ ψ₂ => true :: true :: (encUQFFormula ψ₁ ++ encUQFFormula ψ₂)

def uQFFormulaOf {n : ℕ} : QFFormula n → UQFFormula
  | .atom (.eqZero f) => .eqZero (uPolyOf f)
  | .atom (.geZero f) => .geZero (uPolyOf f)
  | .const b => .const b
  | .not ψ => .not (uQFFormulaOf ψ)
  | .and ψ₁ ψ₂ => .and (uQFFormulaOf ψ₁) (uQFFormulaOf ψ₂)
  | .or ψ₁ ψ₂ => .or (uQFFormulaOf ψ₁) (uQFFormulaOf ψ₂)

lemma encUQFFormula_uQFFormulaOf {n : ℕ} (φ : QFFormula n) :
    encUQFFormula (uQFFormulaOf φ) = encQFFormula φ := by
  induction φ with
  | atom a => cases a <;> simp [uQFFormulaOf, encUQFFormula, encQFFormula, encQFAtom, encUPoly_uPolyOf]
  | const b => rfl
  | not ψ ih => simp [uQFFormulaOf, encUQFFormula, encQFFormula, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, encUQFFormula, encQFFormula, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, encUQFFormula, encQFFormula, ih₁, ih₂]

/-- Postfix (RPN) token for a `UQFFormula`:
`0 = eqZero f`, `1 = geZero f`, `2 = const false`, `3 = const true`,
`4 = not`, `5 = and`, `6 = or`. -/
abbrev UQFToken := ℕ × UPoly

def encUQFToken : UQFToken → List Bool := encCat encNat encUPoly

lemma splitEncUQFToken : HasPolySplitter encUQFToken := splitEncNat.append splitEncUPoly

def uQFToRPN : UQFFormula → List UQFToken
  | .eqZero f => [(0, f)]
  | .geZero f => [(1, f)]
  | .const b => [(if b then 3 else 2, [])]
  | .not ψ => uQFToRPN ψ ++ [(4, [])]
  | .and ψ₁ ψ₂ => uQFToRPN ψ₁ ++ uQFToRPN ψ₂ ++ [(5, [])]
  | .or ψ₁ ψ₂ => uQFToRPN ψ₁ ++ uQFToRPN ψ₂ ++ [(6, [])]

def uQFSteps : UQFFormula → ℕ
  | .eqZero _ => 1
  | .geZero _ => 1
  | .const _ => 1
  | .not ψ => 1 + uQFSteps ψ + 1
  | .and ψ₁ ψ₂ => 1 + uQFSteps ψ₁ + uQFSteps ψ₂ + 1
  | .or ψ₁ ψ₂ => 1 + uQFSteps ψ₁ + uQFSteps ψ₂ + 1

lemma uQFSteps_le_encLen (φ : UQFFormula) : uQFSteps φ ≤ (encUQFFormula φ).length := by
  induction φ with
  | eqZero f => simp [uQFSteps, encUQFFormula]
  | geZero f => simp [uQFSteps, encUQFFormula]
  | const b => simp [uQFSteps, encUQFFormula]
  | not ψ ih => simp [uQFSteps, encUQFFormula]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [uQFSteps, encUQFFormula]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [uQFSteps, encUQFFormula]; omega

/-- Single-pass parser state: `(pendingFormulas, opStack, outRev)`. -/
abbrev UParseState := (List UQFFormula × List ℕ) × List UQFToken

def encUQFList (fs : List UQFFormula) : List Bool :=
  fs.flatMap encUQFFormula

def encUParseState : UParseState → List Bool :=
  encProd (encProd encUQFList (encList encNat)) (encList encUQFToken)

def uParseStep (st : UParseState) : UParseState :=
  match st.1.2 with
  | [] => st
  | top :: rest =>
    if top == 0 then
      match st.1.1 with
      | [] => (([], rest), st.2)
      | (.eqZero f) :: fs' => ((fs', rest), (0, f) :: st.2)
      | (.geZero f) :: fs' => ((fs', rest), (1, f) :: st.2)
      | (.const b) :: fs' => ((fs', rest), (if b then 3 else 2, []) :: st.2)
      | (.not ψ) :: fs' => ((ψ :: fs', 0 :: 4 :: rest), st.2)
      | (.and ψ₁ ψ₂) :: fs' => ((ψ₁ :: ψ₂ :: fs', 0 :: 0 :: 5 :: rest), st.2)
      | (.or ψ₁ ψ₂) :: fs' => ((ψ₁ :: ψ₂ :: fs', 0 :: 0 :: 6 :: rest), st.2)
    else
      ((st.1.1, rest), (top, []) :: st.2)

lemma uParseStep_iter_eq (φ : UQFFormula) (fs : List UQFFormula) (rest : List ℕ) (outRev : List UQFToken) :
    uParseStep^[uQFSteps φ] ((φ :: fs, 0 :: rest), outRev) = ((fs, rest), (uQFToRPN φ).reverse ++ outRev) := by
  induction φ generalizing fs rest outRev with
  | eqZero f => simp [uQFSteps, uParseStep, uQFToRPN]
  | geZero f => simp [uQFSteps, uParseStep, uQFToRPN]
  | const b => simp [uQFSteps, uParseStep, uQFToRPN]
  | not ψ ih =>
    have h1 : uQFSteps (.not ψ) = 1 + (uQFSteps ψ + 1) := by dsimp only [uQFSteps]; omega
    rw [h1, add_comm 1 _, Function.iterate_add_apply, Function.iterate_one]
    dsimp only [uParseStep]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [add_comm (uQFSteps ψ) 1, Function.iterate_add_apply, Function.iterate_one, ih]
    simp [uParseStep, uQFToRPN]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 : uQFSteps (.and ψ₁ ψ₂) = 1 + (uQFSteps ψ₁ + (uQFSteps ψ₂ + 1)) := by dsimp only [uQFSteps]; omega
    rw [h1, add_comm 1 _, Function.iterate_add_apply, Function.iterate_one]
    dsimp only [uParseStep]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [add_comm (uQFSteps ψ₁) _, Function.iterate_add_apply, ih₁]
    rw [add_comm (uQFSteps ψ₂) 1, Function.iterate_add_apply, Function.iterate_one, ih₂]
    simp [uParseStep, uQFToRPN, List.append_assoc]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 : uQFSteps (.or ψ₁ ψ₂) = 1 + (uQFSteps ψ₁ + (uQFSteps ψ₂ + 1)) := by dsimp only [uQFSteps]; omega
    rw [h1, add_comm 1 _, Function.iterate_add_apply, Function.iterate_one]
    dsimp only [uParseStep]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [add_comm (uQFSteps ψ₁) _, Function.iterate_add_apply, ih₁]
    rw [add_comm (uQFSteps ψ₂) 1, Function.iterate_add_apply, Function.iterate_one, ih₂]
    simp [uParseStep, uQFToRPN, List.append_assoc]

lemma uParseStep_nil_ops (fs : List UQFFormula) (outRev : List UQFToken) (k : ℕ) :
    uParseStep^[k] ((fs, []), outRev) = ((fs, []), outRev) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma uParseStep_full (φ : UQFFormula) :
    (uParseStep^[(encUQFFormula φ).length] (([φ], [0]), [])).2.reverse = uQFToRPN φ := by
  have hle := uQFSteps_le_encLen φ
  have hsplit : (encUQFFormula φ).length = ((encUQFFormula φ).length - uQFSteps φ) + uQFSteps φ := by omega
  rw [hsplit, Function.iterate_add_apply, uParseStep_iter_eq, uParseStep_nil_ops]
  simp

lemma uParseStep_polyTM : PolyTM encUParseState encUParseState uParseStep := by
  -- Branch on `ops.isEmpty`, then `top == 0`, then `fs.isEmpty`, then first 3 bits of `encUQFList fs`!
  let eFs := encUQFList
  let eOps := encList encNat
  let eOut := encList encUQFToken
  let eSt := encUParseState
  have hOpsEmpty : PolyTM eSt encBool (fun st => st.1.2.isEmpty) :=
    PolyTM.comp' (PolyTM.snd_of PolyTM.fst) (PolyTM.listIsEmpty encNat)
  have hDone : PolyTM eSt eSt id := PolyTM.id eSt
  -- Branch: `ops = top :: rest`
  let eS1 : { st : UParseState // st.1.2.isEmpty = false } → List Bool := fun x => eSt x.1
  have hNonEmptyOps : PolyTM eS1 eSt (fun x => uParseStep x.1) := by
    have hLift : PolyTM eS1 eSt (fun x => x.1) := PolyTM.reindex (fun _ => rfl)
    have hTop : PolyTM eS1 encNat (fun x => x.1.1.2.headD 0) :=
      PolyTM.comp' (PolyTM.snd_of (PolyTM.fst_of hLift)) (PolyTM.listHeadD splitEncNat 0)
    have hRest : PolyTM eS1 eOps (fun x => x.1.1.2.tail) :=
      PolyTM.comp' (PolyTM.snd_of (PolyTM.fst_of hLift)) (PolyTM.listTail splitEncNat)
    have hTopZero : PolyTM eS1 encBool (fun x => x.1.1.2.headD 0 == 0) :=
      PolyTM.comp₂ hTop (PolyTM.const eS1 encNat 0) PolyTM.natBeq
    -- Case `top ≠ 0`: emit `(top, []) :: outRev`
    let eEmit : { x : { st : UParseState // st.1.2.isEmpty = false } // (x.1.1.2.headD 0 == 0) = false } → List Bool := fun y => eS1 y.1
    have hEmitOp : PolyTM eEmit eSt (fun y => uParseStep y.1.1) := by
      let eY := eEmit
      have hL : PolyTM eY eS1 (fun y => y.1) := PolyTM.reindex (fun _ => rfl)
      have hFs := PolyTM.fst_of (PolyTM.fst_of (PolyTM.comp' hL hLift))
      have hR := PolyTM.comp' hL hRest
      have hT := PolyTM.comp' hL hTop
      have hOut := PolyTM.snd_of (PolyTM.comp' hL hLift)
      have hTok : PolyTM eY encUQFToken (fun y => (y.1.1.1.2.headD 0, [])) :=
        PolyTM.concat hT (PolyTM.const eY encUPoly [])
      have hRes := PolyTM.pair (PolyTM.pair hFs hR) (PolyTM.comp₂ hTok hOut (PolyTM.listCons encUQFToken))
      refine PolyTM.of_eq (fun y => ?_) hRes
      rcases y with ⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hnz⟩
      cases ops with
      | nil => simp at hne
      | cons top rest =>
        simp only [List.headD_cons] at hnz
        simp [uParseStep, hnz]
    -- Case `top == 0`: dispatch on `fs` via `encUQFList fs`
    let T2 := { x : { st : UParseState // st.1.2.isEmpty = false } // (x.1.1.2.headD 0 == 0) = true }
    let eY : T2 → List Bool := fun y => eS1 y.1
    have hParseSub : PolyTM eY eSt (fun y => uParseStep y.1.1) := by
      have hL : PolyTM eY eS1 (fun y => y.1) := PolyTM.reindex (fun _ => rfl)
      have hFsRaw : PolyTM eY _root_.id (fun y => encUQFList y.1.1.1.1) :=
        PolyTM.comp' (PolyTM.fst_of (PolyTM.fst_of (PolyTM.comp' hL hLift))) (PolyTM.reindex (eb := _root_.id) (f := encUQFList) (fun _ => rfl))
      have hFsEmpty : PolyTM eY encBool (fun y => (encUQFList y.1.1.1.1).isEmpty) :=
        PolyTM.comp' hFsRaw PolyTM.isNil
      -- Case `fs = []`
      let eZNil : { y : T2 // (encUQFList y.1.1.1.1).isEmpty = true } → List Bool := fun z => eY z.1
      have hCaseNil : PolyTM eZNil eSt (fun z => uParseStep z.1.1.1) := by
        let eZ := eZNil
        have hLz : PolyTM eZ eY (fun z => z.1) := PolyTM.reindex (fun _ => rfl)
        have hRes := PolyTM.pair
          (PolyTM.pair (PolyTM.const eZ eFs []) (PolyTM.comp' (PolyTM.comp' hLz hL) hRest))
          (PolyTM.snd_of (PolyTM.comp' (PolyTM.comp' hLz hL) hLift))
        refine PolyTM.of_eq (fun z => ?_) hRes
        rcases z with ⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfs0⟩
        cases ops with
        | nil => simp at hne
        | cons top rest =>
          simp only [List.headD_cons] at hz
          cases fs with
          | nil => simp [uParseStep, hz]
          | cons u us =>
            exfalso; cases u <;> simp [encUQFList, encUQFFormula] at hfs0
      -- Case `fs = u :: fs'`
      let T3 := { y : T2 // (encUQFList y.1.1.1.1).isEmpty = false }
      let eZ : T3 → List Bool := fun z => eY z.1
      have hCaseCons : PolyTM eZ eSt (fun z => uParseStep z.1.1.1) := by
        have hLz : PolyTM eZ eY (fun z => z.1) := PolyTM.reindex (fun _ => rfl)
        have hRaw0 : PolyTM eZ _root_.id (fun z => encUQFList z.1.1.1.1.1) := by
          have h := PolyTM.comp' hLz hFsRaw
          exact PolyTM.of_eq (fun _ => rfl) h
        have hB0 : PolyTM eZ encBool (fun z => (encUQFList z.1.1.1.1.1).headD false) := PolyTM.comp' hRaw0 (PolyTM.headD false)
        have hRaw1 : PolyTM eZ _root_.id (fun z => (encUQFList z.1.1.1.1.1).tail) := PolyTM.comp' hRaw0 PolyTM.tail
        have hB1 : PolyTM eZ encBool (fun z => (encUQFList z.1.1.1.1.1).tail.headD false) := PolyTM.comp' hRaw1 (PolyTM.headD false)
        have hRaw2 : PolyTM eZ _root_.id (fun z => (encUQFList z.1.1.1.1.1).tail.tail) := PolyTM.comp' hRaw1 PolyTM.tail
        have hB2 : PolyTM eZ encBool (fun z => (encUQFList z.1.1.1.1.1).tail.tail.headD false) := PolyTM.comp' hRaw2 (PolyTM.headD false)
        have hRaw3 : PolyTM eZ _root_.id (fun z => (encUQFList z.1.1.1.1.1).tail.tail.tail) := PolyTM.comp' hRaw2 PolyTM.tail
        -- Subcase `b0 = true`: `.not`, `.and`, or `.or`
        let T4t := { z : T3 // (encUQFList z.1.1.1.1.1).headD false = true }
        let eWt : T4t → List Bool := fun w => eZ w.1
        have hTrue0 : PolyTM eWt eSt (fun w => uParseStep w.1.1.1.1) := by
          let T4 := T4t; let eW := eWt
          have hLw : PolyTM eW eZ (fun w => w.1) := PolyTM.reindex (fun _ => rfl)
          -- Sub-subcase `b1 = true`: `.or ψ₁ ψ₂` (strip 2 bits, push `0 :: 0 :: 6 :: rest`)
          let eVOr : { w : T4 // (encUQFList w.1.1.1.1.1.1).tail.headD false = true } → List Bool := fun v => eW v.1
          have hOr : PolyTM eVOr eSt (fun v => uParseStep v.1.1.1.1.1) := by
            let eV := eVOr
            have hLv : PolyTM eV eW (fun v => v.1) := PolyTM.reindex (fun _ => rfl)
            have hR2 := PolyTM.comp' (PolyTM.comp' hLv hLw) hRaw2
            have hRestV := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hRest
            have hOutV := PolyTM.snd_of (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hLift)
            have hOpsNew := PolyTM.comp₂ (PolyTM.const eV encNat 0)
              (PolyTM.comp₂ (PolyTM.const eV encNat 0) (PolyTM.comp₂ (PolyTM.const eV encNat 6) hRestV (PolyTM.listCons encNat)) (PolyTM.listCons encNat))
              (PolyTM.listCons encNat)
            have hPair := PolyTM.pair (PolyTM.pair hR2 hOpsNew) hOutV
            obtain ⟨m⟩ := hPair
            refine ⟨⟨m.toTM2ComputableAux, m.time, fun v => ?_⟩⟩
            have hm := m.outputsFun v
            convert hm using 1
            rcases v with ⟨⟨⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfsne⟩, hb0⟩, hb1⟩
            cases ops with
            | nil => simp at hne
            | cons top rest =>
              simp only [List.headD_cons] at hz
              cases fs with
              | nil => simp [encUQFList] at hfsne
              | cons u us =>
                cases u <;> simp [encUQFList, encUQFFormula] at hb0 hb1
                simp [eSt, uParseStep, hz, encUParseState, encProd, encUQFList, encUQFFormula, List.append_assoc]
          -- Sub-subcase `b1 = false`: `.not` (`b2 = false`) or `.and` (`b2 = true`)
          let T5na := { w : T4 // (encUQFList w.1.1.1.1.1.1).tail.headD false = false }
          let eVna : T5na → List Bool := fun v => eW v.1
          have hNotAnd : PolyTM eVna eSt (fun v => uParseStep v.1.1.1.1.1) := by
            let eV := eVna
            have hLv : PolyTM eV eW (fun v => v.1) := PolyTM.reindex (fun _ => rfl)
            have hR3 := PolyTM.comp' (PolyTM.comp' hLv hLw) hRaw3
            have hRestV := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hRest
            have hOutV := PolyTM.snd_of (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hLift)
            have hB2V := PolyTM.comp' (PolyTM.comp' hLv hLw) hB2
            have hOpsNot := PolyTM.comp₂ (PolyTM.const eV encNat 0) (PolyTM.comp₂ (PolyTM.const eV encNat 4) hRestV (PolyTM.listCons encNat)) (PolyTM.listCons encNat)
            have hOpsAnd := PolyTM.comp₂ (PolyTM.const eV encNat 0)
              (PolyTM.comp₂ (PolyTM.const eV encNat 0) (PolyTM.comp₂ (PolyTM.const eV encNat 5) hRestV (PolyTM.listCons encNat)) (PolyTM.listCons encNat))
              (PolyTM.listCons encNat)
            have hOpsNew := PolyTM.ite hB2V hOpsAnd hOpsNot
            have hPair := PolyTM.pair (PolyTM.pair hR3 hOpsNew) hOutV
            obtain ⟨m⟩ := hPair
            refine ⟨⟨m.toTM2ComputableAux, m.time, fun v => ?_⟩⟩
            have hm := m.outputsFun v
            convert hm using 1
            rcases v with ⟨⟨⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfsne⟩, hb0⟩, hb1⟩
            cases ops with
            | nil => simp at hne
            | cons top rest =>
              simp only [List.headD_cons] at hz
              cases fs with
              | nil => simp [encUQFList] at hfsne
              | cons u us =>
                cases u <;> simp [encUQFList, encUQFFormula] at hb0 hb1
                · simp [eSt, uParseStep, hz, encUParseState, encProd, encUQFList, encUQFFormula]
                · simp [eSt, uParseStep, hz, encUParseState, encProd, encUQFList, encUQFFormula, List.append_assoc]
          exact PolyTM.of_eq (fun _ => by split_ifs <;> rfl)
            (PolyTM.ite_subtype (f := fun w => uParseStep w.1.1.1.1) (g := fun w => uParseStep w.1.1.1.1) (PolyTM.comp' hLw hB1) hOr hNotAnd)
        -- Subcase `b0 = false`: `.atom` (`b1 = false`) or `.const` (`b1 = true`)
        let T4f := { z : T3 // (encUQFList z.1.1.1.1.1).headD false = false }
        let eWf : T4f → List Bool := fun w => eZ w.1
        have hFalse0 : PolyTM eWf eSt (fun w => uParseStep w.1.1.1.1) := by
          let T4 := T4f; let eW := eWf
          have hLw : PolyTM eW eZ (fun w => w.1) := PolyTM.reindex (fun _ => rfl)
          -- Sub-subcase `b1 = true`: `.const b`
          let eVc : { w : T4 // (encUQFList w.1.1.1.1.1.1).tail.headD false = true } → List Bool := fun v => eW v.1
          have hConst : PolyTM eVc eSt (fun v => uParseStep v.1.1.1.1.1) := by
            let eV := eVc
            have hLv : PolyTM eV eW (fun v => v.1) := PolyTM.reindex (fun _ => rfl)
            have hR3 := PolyTM.comp' (PolyTM.comp' hLv hLw) hRaw3
            have hB2V := PolyTM.comp' (PolyTM.comp' hLv hLw) hB2
            have hRestV := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hRest
            have hOutV := PolyTM.snd_of (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hLift)
            have hTag := PolyTM.ite hB2V (PolyTM.const eV encNat 3) (PolyTM.const eV encNat 2)
            have hTok : PolyTM eV encUQFToken _ := PolyTM.concat hTag (PolyTM.const eV encUPoly [])
            have hPair := PolyTM.pair (PolyTM.pair hR3 hRestV) (PolyTM.comp₂ hTok hOutV (PolyTM.listCons encUQFToken))
            obtain ⟨m⟩ := hPair
            refine ⟨⟨m.toTM2ComputableAux, m.time, fun v => ?_⟩⟩
            have hm := m.outputsFun v
            convert hm using 1
            rcases v with ⟨⟨⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfsne⟩, hb0⟩, hb1⟩
            cases ops with
            | nil => simp at hne
            | cons top rest =>
              simp only [List.headD_cons] at hz
              cases fs with
              | nil => simp [encUQFList] at hfsne
              | cons u us =>
                cases u <;> simp [encUQFList, encUQFFormula] at hb0 hb1
                rename_i b
                simp [eSt, eOps, uParseStep, hz, encUParseState, encProd, encUQFList, encUQFFormula, encUQFToken, encCat, encList]
          -- Sub-subcase `b1 = false`: `.eqZero f` (`b2 = false`) or `.geZero f` (`b2 = true`)
          let T5a := { w : T4 // (encUQFList w.1.1.1.1.1.1).tail.headD false = false }
          let eVa : T5a → List Bool := fun v => eW v.1
          have hAtom : PolyTM eVa eSt (fun v => uParseStep v.1.1.1.1.1) := by
            let eV := eVa
            have hLv : PolyTM eV eW (fun v => v.1) := PolyTM.reindex (fun _ => rfl)
            have hB2V := PolyTM.comp' (PolyTM.comp' hLv hLw) hB2
            have hRestV := PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hRest
            have hOutV := PolyTM.snd_of (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hLv hLw) hLz) hL) hLift)
            -- Extract `(f, fs')` from `hRaw3` using `splitEncUPoly`!
            have hAtomSplit : PolyTM eV (encProd encUPoly eFs) (fun v =>
                match v.1.1.1.1.1.1.1 with
                | (.eqZero f) :: fs' => (f, fs')
                | (.geZero f) :: fs' => (f, fs')
                | _ => ([], [])) := by
              have hRaw3V : PolyTM eV (fun p : UPoly × List UQFFormula => encUPoly p.1 ++ eFs p.2)
                  (fun v => match v.1.1.1.1.1.1.1 with
                    | (.eqZero f) :: fs' => (f, fs')
                    | (.geZero f) :: fs' => (f, fs')
                    | _ => ([], [])) := by
                obtain ⟨m⟩ := PolyTM.comp' (PolyTM.comp' hLv hLw) hRaw3
                refine ⟨⟨m.toTM2ComputableAux, m.time, fun v => ?_⟩⟩
                have hm := m.outputsFun v
                convert hm using 1
                rcases v with ⟨⟨⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfsne⟩, hb0⟩, hb1⟩
                cases fs with
                | nil => simp [encUQFList] at hfsne
                | cons u us =>
                  cases u <;> simp [encUQFList, encUQFFormula, eFs] at hb0 hb1 ⊢
              exact PolyTM.comp' hRaw3V (splitEncUPoly.split_concat (eb := eFs))
            have hTag := PolyTM.ite hB2V (PolyTM.const eV encNat 1) (PolyTM.const eV encNat 0)
            have hTok : PolyTM eV encUQFToken _ := PolyTM.concat hTag (PolyTM.fst_of hAtomSplit)
            have hRes := PolyTM.pair (PolyTM.pair (PolyTM.snd_of hAtomSplit) hRestV)
              (PolyTM.comp₂ hTok hOutV (PolyTM.listCons encUQFToken))
            refine PolyTM.of_eq (fun v => ?_) hRes
            rcases v with ⟨⟨⟨⟨⟨⟨⟨fs, ops⟩, out⟩, hne⟩, hz⟩, hfsne⟩, hb0⟩, hb1⟩
            cases ops with
            | nil => simp at hne
            | cons top rest =>
              simp only [List.headD_cons] at hz
              cases fs with
              | nil => simp [encUQFList] at hfsne
              | cons u us =>
                cases u <;> simp [encUQFList, encUQFFormula] at hb0 hb1
                · simp [uParseStep, hz, encUQFList, encUQFFormula]
                · simp [uParseStep, hz, encUQFList, encUQFFormula]
          exact PolyTM.of_eq (fun _ => by split_ifs <;> rfl)
            (PolyTM.ite_subtype (f := fun w => uParseStep w.1.1.1.1) (g := fun w => uParseStep w.1.1.1.1) (PolyTM.comp' hLw hB1) hConst hAtom)
        exact PolyTM.of_eq (fun _ => by split_ifs <;> rfl)
          (PolyTM.ite_subtype (f := fun z => uParseStep z.1.1.1) (g := fun z => uParseStep z.1.1.1) hB0 hTrue0 hFalse0)
      exact PolyTM.of_eq (fun _ => by split_ifs <;> rfl)
        (PolyTM.ite_subtype (f := fun y => uParseStep y.1.1) (g := fun y => uParseStep y.1.1) hFsEmpty hCaseNil hCaseCons)
    exact PolyTM.of_eq (fun _ => by split_ifs <;> rfl)
      (PolyTM.ite_subtype (f := fun x => uParseStep x.1) (g := fun x => uParseStep x.1) hTopZero hParseSub hEmitOp)
  have hEmptyOps : PolyTM (fun x : { st : UParseState // st.1.2.isEmpty = true } => eSt x.1) eSt (fun x => uParseStep x.1) :=
    PolyTM.of_eq (fun x => by
      rcases x with ⟨⟨⟨fs, ops⟩, out⟩, he⟩
      cases ops with | nil => rfl | cons _ _ => simp at he) (PolyTM.reindex (eb := eSt) (f := Subtype.val) (fun _ => rfl))
  exact PolyTM.of_eq (fun st => by split_ifs <;> rfl) (PolyTM.ite_subtype hOpsEmpty hEmptyOps hNonEmptyOps)

lemma uQFToRPN_polyTM : PolyTM encUQFFormula (encList encUQFToken) uQFToRPN := by
  have hInit : PolyTM encUQFFormula encUParseState (fun φ => (([φ], [0]), [])) := by
    have hFs : PolyTM encUQFFormula encUQFList (fun φ => [φ]) :=
      PolyTM.reindex (fun φ => by simp [encUQFList])
    exact PolyTM.pair (PolyTM.pair hFs (PolyTM.const encUQFFormula (encList encNat) [0]))
      (PolyTM.const encUQFFormula (encList encUQFToken) [])
  have hSteps : PolyTM encUQFFormula encNat (fun φ => (encUQFFormula φ).length) :=
    PolyTM.comp' (PolyTM.reindex (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)) PolyTM.listLength
  -- Weight invariant: `(encUQFList fs).length + ∑ (encUPoly t.2).length` grows by at most `1` per step!
  have hInv : ∀ (t : ℕ) (φ : UQFFormula),
      let st := uParseStep^[t] (([φ], [0]), [])
      (encUQFList st.1.1).length + (st.2.map fun tok => (encUPoly tok.2).length).sum ≤ (encUQFFormula φ).length + t ∧
      st.1.2.length ≤ 2 * t + 1 ∧ (∀ o ∈ st.1.2, o ≤ 6) ∧
      st.2.length ≤ t ∧ (∀ tok ∈ st.2, tok.1 ≤ 6) := by
    intro t φ
    induction t with
    | zero => simp [encUQFList]
    | succ t ih =>
      rcases ih with ⟨hw, hoL, hoM, htL, htM⟩
      dsimp only at hw hoL hoM htL htM ⊢
      rw [Function.iterate_succ_apply']
      rcases hst : uParseStep^[t] (([φ], [0]), []) with ⟨⟨fs, ops⟩, out⟩
      rw [hst] at hw hoL hoM htL htM
      dsimp only at hw hoL hoM htL htM
      cases ops with
      | nil =>
        dsimp only [uParseStep]
        refine ⟨by omega, by omega, hoM, by omega, htM⟩
      | cons top rest =>
        dsimp only [uParseStep]
        by_cases ht0 : (top == 0) = true
        · rw [if_pos ht0]
          cases fs with
          | nil =>
            dsimp only
            simp only [List.length_cons] at hoL
            exact ⟨by omega, by omega, fun o ho => hoM o (List.mem_cons_of_mem _ ho), by omega, htM⟩
          | cons u us =>
            cases u with
            | eqZero f =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons,
                List.map_cons, List.sum_cons] at hw ⊢
              refine ⟨by omega, by simp at hoL; omega, fun o ho => hoM o (List.mem_cons_of_mem _ ho),
                by simp; omega, fun tok htok => ?_⟩
              rcases List.mem_cons.mp htok with rfl | h'
              · simp
              · exact htM tok h'
            | geZero f =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons,
                List.map_cons, List.sum_cons] at hw ⊢
              refine ⟨by omega, by simp at hoL; omega, fun o ho => hoM o (List.mem_cons_of_mem _ ho),
                by simp; omega, fun tok htok => ?_⟩
              rcases List.mem_cons.mp htok with rfl | h'
              · simp
              · exact htM tok h'
            | const b =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons,
                List.length_nil, List.map_cons, List.sum_cons] at hw ⊢
              have hnil : (encUPoly []).length = 1 := rfl
              refine ⟨by rw [hnil]; omega, by simp at hoL; omega, fun o ho => hoM o (List.mem_cons_of_mem _ ho),
                by simp; omega, fun tok htok => ?_⟩
              rcases List.mem_cons.mp htok with rfl | h'
              · cases b <;> simp
              · exact htM tok h'
            | not ψ =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons] at hw ⊢
              refine ⟨by omega, by simp at hoL ⊢; omega, fun o ho => ?_, by omega, htM⟩
              rcases List.mem_cons.mp ho with rfl | ho1
              · simp
              · rcases List.mem_cons.mp ho1 with rfl | ho2
                · simp
                · exact hoM o (List.mem_cons_of_mem _ ho2)
            | and ψ₁ ψ₂ =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons] at hw ⊢
              refine ⟨by omega, by simp at hoL ⊢; omega, fun o ho => ?_, by omega, htM⟩
              rcases List.mem_cons.mp ho with rfl | ho1
              · simp
              · rcases List.mem_cons.mp ho1 with rfl | ho2
                · simp
                · rcases List.mem_cons.mp ho2 with rfl | ho3
                  · simp
                  · exact hoM o (List.mem_cons_of_mem _ ho3)
            | or ψ₁ ψ₂ =>
              simp only [encUQFList, List.flatMap_cons, encUQFFormula, List.length_append, List.length_cons] at hw ⊢
              refine ⟨by omega, by simp at hoL ⊢; omega, fun o ho => ?_, by omega, htM⟩
              rcases List.mem_cons.mp ho with rfl | ho1
              · simp
              · rcases List.mem_cons.mp ho1 with rfl | ho2
                · simp
                · rcases List.mem_cons.mp ho2 with rfl | ho3
                  · simp
                  · exact hoM o (List.mem_cons_of_mem _ ho3)
        · rw [if_neg ht0]
          have hnil : (encUPoly []).length = 1 := rfl
          refine ⟨by simp only [List.map_cons, List.sum_cons, hnil]; omega, by dsimp only; simp at hoL; omega,
            fun o ho => hoM o (List.mem_cons_of_mem _ ho), by simp; omega, fun tok htok => by
              rcases List.mem_cons.mp htok with rfl | h'
              · exact hoM top (List.mem_cons_self ..)
              · exact htM tok h'⟩
  let B : Polynomial ℕ := Polynomial.C 100 * Polynomial.X + Polynomial.C 100
  have hIter := PolyTM.iter hInit uParseStep_polyTM hSteps Polynomial.X B
    (fun φ => by simp only [Polynomial.eval_X, le_refl]) (fun φ k hk => by
    set X := (encUQFFormula φ).length
    obtain ⟨hw, hoL, hoM, htL, htM⟩ := hInv k φ
    set st := uParseStep^[k] (([φ], [0]), [])
    have h6 : natBitLen 6 = 3 := by unfold natBitLen; norm_num
    have hOpsLen : (encList encNat st.1.2).length ≤ (2 * X + 1) * 10 + 1 := by
      have h1 := encList_length_le_of_forall encNat st.1.2 9 (fun o ho => by
        have hle := hoM o ho
        have hbl : natBitLen o ≤ 3 := by have := natBitLen_mono' hle; omega
        have := encNat_length_le o; omega)
      have hmul := Nat.mul_le_mul (by omega : st.1.2.length ≤ 2 * X + 1) (le_refl 10)
      omega
    have hOutLen : (encList encUQFToken st.2).length ≤
        (st.2.map fun tok => (encUPoly tok.2).length).sum + 10 * st.2.length + 1 := by
      have hgen : ∀ (l : List UQFToken), (∀ tok ∈ l, tok.1 ≤ 6) →
          (encList encUQFToken l).length ≤ (l.map fun tok => (encUPoly tok.2).length).sum + 10 * l.length + 1 := by
        intro l; induction l with
        | nil => intro _; simp [encList]
        | cons a t ih =>
          intro hall
          change (true :: (encUQFToken a ++ encList encUQFToken t)).length ≤ _
          rw [List.length_cons, List.length_append]
          have ha_len : (encUQFToken a).length = (encNat a.1).length + (encUPoly a.2).length := by
            unfold encUQFToken encCat; exact List.length_append
          have ha : (encNat a.1).length ≤ 9 := by
            have hle := hall a (List.mem_cons_self ..)
            have hbl : natBitLen a.1 ≤ 3 := by have := natBitLen_mono' hle; omega
            have := encNat_length_le a.1; omega
          have ht := ih (fun tok htok => hall tok (List.mem_cons_of_mem _ htok))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact hgen st.2 htM
    have hLenSt : (encUParseState st).length =
        2 * (2 * (encUQFList st.1.1).length + 1 + (encList encNat st.1.2).length) + 1 + (encList encUQFToken st.2).length := by
      unfold encUParseState
      rw [encProd_length, encProd_length]
    change (encUParseState st).length ≤ B.eval X
    rw [hLenSt]
    have hB : B.eval X = 100 * X + 100 := by simp [B]
    rw [hB]; omega)
  have hRev := PolyTM.comp' (PolyTM.snd_of hIter) (PolyTM.listReverse splitEncUQFToken)
  exact PolyTM.of_eq (fun φ => uParseStep_full φ) hRev

/-- `PLLETRInstance` with a polynomial bound `P` on `X.n` in terms of `|encodePLLETR X|`. -/
def BoundedPLLETR (P : Polynomial ℕ) : Type :=
  { X : PLLETRInstance // X.n ≤ P.eval (encodePLLETR X).length }

def encBoundedPLLETR (P : Polynomial ℕ) (x : BoundedPLLETR P) : List Bool :=
  encodePLLETR x.1

lemma encBoundedPLLETR_split (P : Polynomial ℕ) (x : BoundedPLLETR P) :
    encBoundedPLLETR P x =
      encNat x.1.m ++ (encList encIntVec2 (List.ofFn x.1.pairs) ++ (encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula))) := by
  unfold encBoundedPLLETR encodePLLETR encFinFun
  rw [← encUQFFormula_uQFFormulaOf, List.append_assoc, List.append_assoc]

lemma plletr_m_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedPLLETR P) encNat (fun x => x.1.m) := by
  let eRest := fun x : BoundedPLLETR P => encList encIntVec2 (List.ofFn x.1.pairs) ++ (encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula))
  let ePair : ℕ × BoundedPLLETR P → List Bool := fun p => encNat p.1 ++ eRest p.2
  have h1 : PolyTM (encBoundedPLLETR P) ePair (fun x => (x.1.m, x)) :=
    PolyTM.reindex (encBoundedPLLETR_split P)
  have h2 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := eRest))
  exact PolyTM.of_eq (fun _ => rfl) h2

lemma plletr_pairs_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) (encList encIntVec2) (fun x => List.ofFn x.1.pairs) := by
  let eT1 := fun x : BoundedPLLETR P => encList encIntVec2 (List.ofFn x.1.pairs) ++ (encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula))
  let eT2 := fun x : BoundedPLLETR P => encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula)
  let eP1 : ℕ × BoundedPLLETR P → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × BoundedPLLETR P → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  have h1 : PolyTM (encBoundedPLLETR P) eT1 id := by
    have h0 : PolyTM (encBoundedPLLETR P) eP1 (fun x => (x.1.m, x)) :=
      PolyTM.reindex (encBoundedPLLETR_split P)
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eP2 (fun x => (List.ofFn x.1.pairs, x)) :=
    PolyTM.reindex (fun _ => rfl)
  have h3 := PolyTM.comp' (PolyTM.comp' h1 h2) ((splitEncList splitEncIntVec2).fst_concat (eb := eT2))
  exact PolyTM.of_eq (fun _ => rfl) h3

lemma plletr_n_polyTM (P : Polynomial ℕ) : PolyTM (encBoundedPLLETR P) encNat (fun x => x.1.n) := by
  let eT1 := fun x : BoundedPLLETR P => encList encIntVec2 (List.ofFn x.1.pairs) ++ (encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula))
  let eT2 := fun x : BoundedPLLETR P => encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula)
  let eP1 : ℕ × BoundedPLLETR P → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × BoundedPLLETR P → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encNat p.1 ++ encUQFFormula p.2
  have h1 : PolyTM (encBoundedPLLETR P) eT1 id := by
    have h0 : PolyTM (encBoundedPLLETR P) eP1 (fun x => (x.1.m, x)) :=
      PolyTM.reindex (encBoundedPLLETR_split P)
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun x : BoundedPLLETR P => (List.ofFn x.1.pairs, x)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encNat (fun x => x.1.n) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun x : BoundedPLLETR P => (x.1.n, uQFFormulaOf x.1.formula)) (fun _ => rfl))
      (splitEncNat.fst_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

lemma plletr_uFormula_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encUQFFormula (fun x => uQFFormulaOf x.1.formula) := by
  let eT1 := fun x : BoundedPLLETR P => encList encIntVec2 (List.ofFn x.1.pairs) ++ (encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula))
  let eT2 := fun x : BoundedPLLETR P => encNat x.1.n ++ encUQFFormula (uQFFormulaOf x.1.formula)
  let eP1 : ℕ × BoundedPLLETR P → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × BoundedPLLETR P → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encNat p.1 ++ encUQFFormula p.2
  have h1 : PolyTM (encBoundedPLLETR P) eT1 id := by
    have h0 : PolyTM (encBoundedPLLETR P) eP1 (fun x => (x.1.m, x)) :=
      PolyTM.reindex (encBoundedPLLETR_split P)
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp' (PolyTM.reindex (eb := eP2) (f := fun x : BoundedPLLETR P => (List.ofFn x.1.pairs, x)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUQFFormula (fun x => uQFFormulaOf x.1.formula) := by
    have h3' := PolyTM.comp' (PolyTM.reindex (eb := eP3) (f := fun x : BoundedPLLETR P => (x.1.n, uQFFormulaOf x.1.formula)) (fun _ => rfl))
      (splitEncNat.snd_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

lemma plletr_rpn_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) (encList encUQFToken) (fun x => uQFToRPN (uQFFormulaOf x.1.formula)) :=
  PolyTM.comp' (plletr_uFormula_polyTM P) uQFToRPN_polyTM

/-- `evalZeroVarFormula` via stack fold over RPN tokens. -/
def uEvalZeroVarStep (stk : List Bool) (tok : UQFToken) : List Bool :=
  if tok.1 == 0 then
    decide ((tok.2.map Prod.fst).sum = 0) :: stk
  else if tok.1 == 1 then
    decide (0 ≤ (tok.2.map Prod.fst).sum) :: stk
  else if tok.1 == 2 then
    false :: stk
  else if tok.1 == 3 then
    true :: stk
  else if tok.1 == 4 then
    (!(stk.headD false)) :: stk.tail
  else if tok.1 == 5 then
    let b2 := stk.headD false
    let r1 := stk.tail
    (r1.headD false && b2) :: r1.tail
  else
    let b2 := stk.headD false
    let r1 := stk.tail
    (r1.headD false || b2) :: r1.tail

def uEvalZeroVar (toks : List UQFToken) : Bool :=
  (toks.foldl uEvalZeroVarStep []).headD false

lemma uEvalZeroVar_eq (φ : QFFormula 0) :
    uEvalZeroVar (uQFToRPN (uQFFormulaOf φ)) = evalZeroVarFormula φ := by
  have hgen : ∀ (ψ : QFFormula 0) (stk : List Bool),
      (uQFToRPN (uQFFormulaOf ψ)).foldl uEvalZeroVarStep stk = evalZeroVarFormula ψ :: stk := by
    intro ψ; induction ψ with
    | atom a =>
      intro stk; cases a with
      | eqZero f =>
        simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, uEvalZeroVarStep,
          beq_self_eq_true, ↓reduceIte, evalZeroVarFormula, evalZeroVarPoly, uPolyOf, List.map_map]
        rfl
      | geZero f =>
        simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, uEvalZeroVarStep,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, evalZeroVarFormula,
          evalZeroVarPoly, uPolyOf, List.map_map]
        rfl
    | const b => intro stk; cases b <;> simp [uQFFormulaOf, uQFToRPN, uEvalZeroVarStep, evalZeroVarFormula]
    | not ψ ih =>
      intro stk
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        uEvalZeroVarStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.headD_cons, List.tail_cons, evalZeroVarFormula]
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro stk
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
        uEvalZeroVarStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.headD_cons, List.tail_cons, evalZeroVarFormula]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro stk
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
        uEvalZeroVarStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, evalZeroVarFormula]
  unfold uEvalZeroVar
  rw [hgen φ []]; rfl

lemma uEvalZeroVar_polyTM : PolyTM (encList encUQFToken) encBool uEvalZeroVar := by
  let eU : Unit → List Bool := fun _ => []
  let eSt := encList encBool
  let eQ := encProd eU (encProd eSt encUQFToken)
  have hStep : PolyTM eQ eSt (fun q => uEvalZeroVarStep q.2.1 q.2.2) := by
    have hStk : PolyTM eQ eSt (fun q => q.2.1) := PolyTM.fst_of PolyTM.snd
    have hTok : PolyTM eQ encUQFToken (fun q => q.2.2) := PolyTM.snd_of PolyTM.snd
    have hTag : PolyTM eQ encNat (fun q => q.2.2.1) := PolyTM.comp' hTok (PolyTM.fst_cat splitEncNat)
    have hPol : PolyTM eQ encUPoly (fun q => q.2.2.2) := PolyTM.comp' hTok (PolyTM.snd_cat splitEncNat)
    have hCoeffs : PolyTM eQ (encList encInt) (fun q => q.2.2.2.map Prod.fst) :=
      PolyTM.comp' hPol (PolyTM.listMap0 splitEncUMon (PolyTM.fst_cat splitEncInt))
    have hSum : PolyTM eQ encInt (fun q => (q.2.2.2.map Prod.fst).sum) :=
      PolyTM.comp' hCoeffs PolyTM.listSumInt
    have hEq0 := PolyTM.comp₂ (PolyTM.comp₂ hSum (PolyTM.const eQ encInt 0) PolyTM.intBeq) hStk (PolyTM.listCons encBool)
    have hEq0' : PolyTM eQ eSt (fun q => decide ((q.2.2.2.map Prod.fst).sum = 0) :: q.2.1) :=
      PolyTM.of_eq (fun q => by by_cases h : (q.2.2.2.map Prod.fst).sum = 0 <;> simp [h]) hEq0
    have hGe0 := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const eQ encInt 0) hSum PolyTM.intBle) hStk (PolyTM.listCons encBool)
    have hC0 := PolyTM.comp₂ (PolyTM.const eQ encBool false) hStk (PolyTM.listCons encBool)
    have hC1 := PolyTM.comp₂ (PolyTM.const eQ encBool true) hStk (PolyTM.listCons encBool)
    have hHead := PolyTM.comp' hStk (PolyTM.listHeadD splitEncBool false)
    have hTail := PolyTM.comp' hStk (PolyTM.listTail splitEncBool)
    have hHead2 := PolyTM.comp' hTail (PolyTM.listHeadD splitEncBool false)
    have hTail2 := PolyTM.comp' hTail (PolyTM.listTail splitEncBool)
    have hNot := PolyTM.comp₂ (PolyTM.comp' hHead PolyTM.bnot) hTail (PolyTM.listCons encBool)
    have hAnd := PolyTM.comp₂ (PolyTM.comp₂ hHead2 hHead PolyTM.band) hTail2 (PolyTM.listCons encBool)
    have hOr := PolyTM.comp₂ (PolyTM.comp₂ hHead2 hHead PolyTM.bor) hTail2 (PolyTM.listCons encBool)
    have h5 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 5) PolyTM.natBeq) hAnd hOr
    have h4 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 4) PolyTM.natBeq) hNot h5
    have h3 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 3) PolyTM.natBeq) hC1 h4
    have h2 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 2) PolyTM.natBeq) hC0 h3
    have h1 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 1) PolyTM.natBeq) hGe0 h2
    exact PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 0) PolyTM.natBeq) hEq0' h1
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  have hFold := PolyTM.listFoldl_on (ea := eU) (es := eSt) (encA := encUQFToken) (eg := encList encUQFToken)
    splitEncUQFToken (PolyTM.const _ eU ()) (PolyTM.const _ eSt []) (PolyTM.id _) hStep B (fun toks k _ => by
      have hlen : ∀ (l : List UQFToken) (s : List Bool), (l.foldl uEvalZeroVarStep s).length ≤ s.length + l.length := by
        intro l; induction l with
        | nil => intro s; simp
        | cons a t ih =>
          intro s; simp only [List.foldl_cons, List.length_cons]
          have h1 : (uEvalZeroVarStep s a).length ≤ s.length + 1 := by
            unfold uEvalZeroVarStep; split_ifs <;> simp <;> omega
          have h2 := ih (uEvalZeroVarStep s a); omega
      have h1 := hlen (toks.take k) []
      have h2 := encList_length_le_of_forall encBool ((toks.take k).foldl uEvalZeroVarStep []) 1 (fun _ _ => by simp [encBool])
      have h3 := encList_length_ge encUQFToken toks
      have hB : B.eval (encList encUQFToken toks).length = 4 * (encList encUQFToken toks).length + 4 := by simp [B]
      change (encList encBool ((toks.take k).foldl uEvalZeroVarStep [])).length ≤ B.eval _
      rw [hB]; simp at h1; omega)
  have hRes := PolyTM.comp' hFold (PolyTM.listHeadD splitEncBool false)
  exact PolyTM.of_eq (fun _ => rfl) hRes

/-- Collect all polynomials from RPN tokens (matches `collectAllPolys` order!). -/
def uCollectAllPolys (toks : List UQFToken) : List UPoly :=
  (toks.filter fun t => t.1 == 0 || t.1 == 1).map Prod.snd

lemma uCollectAllPolys_eq {n : ℕ} (φ : QFFormula n) :
    uCollectAllPolys (uQFToRPN (uQFFormulaOf φ)) = (collectAllPolys φ).map uPolyOf := by
  unfold uCollectAllPolys
  induction φ with
  | atom a => cases a <;> simp [uQFFormulaOf, uQFToRPN, collectAllPolys]
  | const b => cases b <;> simp [uQFFormulaOf, uQFToRPN, collectAllPolys]
  | not ψ ih => simp [uQFFormulaOf, uQFToRPN, collectAllPolys, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, collectAllPolys, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, collectAllPolys, ih₁, ih₂]

lemma uCollectAllPolys_polyTM :
    PolyTM (encList encUQFToken) (encList encUPoly) uCollectAllPolys := by
  have hPred : PolyTM encUQFToken encBool (fun t => t.1 == 0 || t.1 == 1) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.fst_cat splitEncNat) (PolyTM.const encUQFToken encNat 0) PolyTM.natBeq)
      (PolyTM.comp₂ (PolyTM.fst_cat splitEncNat) (PolyTM.const encUQFToken encNat 1) PolyTM.natBeq)
      PolyTM.bor
  have hRes := PolyTM.comp' (PolyTM.listFilter0 splitEncUQFToken hPred)
    (PolyTM.listMap0 splitEncUQFToken (PolyTM.snd_cat splitEncNat))
  exact PolyTM.of_eq (fun _ => rfl) hRes

/-- Count `geZero` atoms from RPN tokens (matches `(collectGeAtoms φ).length`). -/
def uGeCount (toks : List UQFToken) : ℕ :=
  (toks.filter fun t => t.1 == 1).length

lemma uGeCount_eq {n : ℕ} (φ : QFFormula n) :
    uGeCount (uQFToRPN (uQFFormulaOf φ)) = (collectGeAtoms φ).length := by
  unfold uGeCount
  induction φ with
  | atom a => cases a <;> simp [uQFFormulaOf, uQFToRPN, collectGeAtoms]
  | const b => cases b <;> simp [uQFFormulaOf, uQFToRPN, collectGeAtoms]
  | not ψ ih => simp [uQFFormulaOf, uQFToRPN, collectGeAtoms, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, collectGeAtoms, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, collectGeAtoms, ih₁, ih₂]

lemma uGeCount_polyTM : PolyTM (encList encUQFToken) encNat uGeCount := by
  have hPred : PolyTM encUQFToken encBool (fun t => t.1 == 1) :=
    PolyTM.comp₂ (PolyTM.fst_cat splitEncNat) (PolyTM.const encUQFToken encNat 1) PolyTM.natBeq
  have hRes := PolyTM.comp' (PolyTM.listFilter0 splitEncUQFToken hPred) (PolyTM.listLen splitEncUQFToken)
  exact PolyTM.of_eq (fun _ => rfl) hRes

lemma plletr_geCount_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encNat (fun x => (collectGeAtoms x.1.formula).length) :=
  PolyTM.of_eq (fun x => uGeCount_eq x.1.formula) (PolyTM.comp' (plletr_rpn_polyTM P) uGeCount_polyTM)

lemma plletr_witnessLen_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encNat (fun x => witnessLen x.1) :=
  PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp₂ (plletr_n_polyTM P) (plletr_m_polyTM P) PolyTM.natMul) (plletr_n_polyTM P) PolyTM.natAdd)
    (plletr_geCount_polyTM P) PolyTM.natAdd

lemma plletr_maxNormSqProd_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encNat (fun x => maxNormSqProd x.1) := by
  have hNorms := PolyTM.comp' (plletr_pairs_polyTM P) (PolyTM.listMap0 splitEncIntVec2 intVec2_normSq_polyTM)
  have hProd := PolyTM.comp' hNorms PolyTM.listProdNat
  refine PolyTM.of_eq (fun x => ?_) hProd
  unfold maxNormSqProd
  rw [List.map_ofFn, Fin.prod_ofFn]; rfl

/-- `max` on `encNat`. -/
lemma PolyTM.natMax : PolyTM (encProd encNat encNat) encNat (fun p => max p.1 p.2) := by
  have h := PolyTM.ite (PolyTM.comp₂ PolyTM.fst PolyTM.snd PolyTM.natBle) PolyTM.snd PolyTM.fst
  exact PolyTM.of_eq (fun p => by rw [max_def]; by_cases hle : p.1 ≤ p.2 <;> simp [hle]) h

/-- Untyped `polyMaxDeg`, `polyMaxCoeff`, `polyCoeffBound`, `uniformBitWidth`. -/
def uPolyMaxDeg (f : UPoly) : ℕ :=
  f.foldl (fun acc mon => max acc mon.2.sum) 0

def uPolyMaxCoeff (f : UPoly) : ℕ :=
  f.foldl (fun acc mon => max acc mon.1.natAbs) 0

lemma foldl_max_eq_foldr_max {α : Type*} (g : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc a => max acc (g a)) init = max init (l.foldr (fun a acc => max (g a) acc) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]
    omega

lemma uPolyMaxDeg_eq {n : ℕ} (f : SparsePoly n) : uPolyMaxDeg (uPolyOf f) = polyMaxDeg f := by
  unfold uPolyMaxDeg uPolyOf polyMaxDeg
  rw [foldl_max_eq_foldr_max, Nat.zero_max, List.foldr_map]
  congr 1; funext mon acc
  simp [uMonOf, Fin.sum_ofFn]

lemma uPolyMaxCoeff_eq {n : ℕ} (f : SparsePoly n) : uPolyMaxCoeff (uPolyOf f) = polyMaxCoeff f := by
  unfold uPolyMaxCoeff uPolyOf polyMaxCoeff
  rw [foldl_max_eq_foldr_max, Nat.zero_max, List.foldr_map]
  rfl

lemma uPolyMaxDeg_le_encLen (f : UPoly) : uPolyMaxDeg f ≤ (encUPoly f).length := by
  have hsum_le : ∀ (exps : List ℕ), exps.sum ≤ (encList encUnary exps).length := by
    intro l; induction l with
    | nil => simp [encList]
    | cons e t ih =>
      simp only [List.sum_cons, encList, List.length_cons, List.length_append, encUnary, List.length_replicate]
      omega
  have hgen : ∀ (l : UPoly) (init : ℕ), l.foldl (fun acc m => max acc m.2.sum) init ≤ max init (encUPoly l).length := by
    intro l; induction l with
    | nil => intro init; simp [encUPoly, encList]
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (max init a.2.sum)
      have h2 := hsum_le a.2
      have h3 : (encUPoly (a :: t)).length = 1 + (encInt a.1).length + (encList encUnary a.2).length + (encUPoly t).length := by
        simp [encUPoly, encList, encUMon]; omega
      omega
  have := hgen f 0; unfold uPolyMaxDeg; simpa using this

lemma uPolyMaxDeg_polyTM : PolyTM encUPoly encNat uPolyMaxDeg := by
  let eU : Unit → List Bool := fun _ => []
  let eQ := encProd eU (encProd encNat encUMon)
  have hStep : PolyTM eQ encNat (fun q => max q.2.1 q.2.2.2.sum) := by
    have hExps : PolyTM eQ (encList encUnary) (fun q => q.2.2.2) :=
      PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_cat splitEncInt)
    have hExpsNat : PolyTM eQ (encList encNat) (fun q => q.2.2.2) :=
      PolyTM.of_eq (fun q => by simp) (PolyTM.comp' hExps (PolyTM.listMap0 splitEncUnary PolyTM.unaryToNat))
    exact PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp' hExpsNat PolyTM.listSumNat) PolyTM.natMax
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.listFoldl_on (ea := eU) (es := encNat) (encA := encUMon) (eg := encUPoly)
    splitEncUMon (PolyTM.const _ eU ()) (PolyTM.const _ encNat 0) (PolyTM.id _) hStep B (fun f k _ => by
      have hle_take : ∀ (l : UPoly) (k : ℕ), (encUPoly (l.take k)).length ≤ (encUPoly l).length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro k; cases k with
          | zero => simp [encUPoly, encList]
          | succ k => have := ih k; simp only [List.take_succ_cons, encUPoly, encList, List.length_cons, List.length_append] at this ⊢; omega
      have h1 := le_trans (uPolyMaxDeg_le_encLen (f.take k)) (hle_take f k)
      have h2 := encNat_length_le (uPolyMaxDeg (f.take k))
      have h3 : natBitLen (uPolyMaxDeg (f.take k)) ≤ (encUPoly f).length + 1 := by
        unfold natBitLen; have := Nat.log_le_self 2 (uPolyMaxDeg (f.take k)); omega
      have hB : B.eval (encUPoly f).length = 4 * (encUPoly f).length + 4 := by simp [B]
      change (encNat (uPolyMaxDeg (f.take k))).length ≤ B.eval _
      rw [hB]; omega))

lemma uPolyMaxCoeff_polyTM : PolyTM encUPoly encNat uPolyMaxCoeff := by
  let eU : Unit → List Bool := fun _ => []
  let eQ := encProd eU (encProd encNat encUMon)
  have hStep : PolyTM eQ encNat (fun q => max q.2.1 q.2.2.1.natAbs) :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd)
      (PolyTM.comp' (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_cat splitEncInt)) PolyTM.intNatAbs)
      PolyTM.natMax
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.listFoldl_on (ea := eU) (es := encNat) (encA := encUMon) (eg := encUPoly)
    splitEncUMon (PolyTM.const _ eU ()) (PolyTM.const _ encNat 0) (PolyTM.id _) hStep B (fun f k _ => by
      have hbl : ∀ (l : UPoly) (init : ℕ), natBitLen (l.foldl (fun acc m => max acc m.1.natAbs) init) ≤
          max (natBitLen init) (encUPoly l).length := by
        intro l; induction l with
        | nil => intro init; simp [encUPoly, encList]
        | cons a t ih =>
          intro init
          simp only [List.foldl_cons]
          have h1 := ih (max init a.1.natAbs)
          have h2 : natBitLen (max init a.1.natAbs) = max (natBitLen init) (natBitLen a.1.natAbs) := by
            by_cases hle : init ≤ a.1.natAbs
            · rw [max_eq_right hle, max_eq_right (natBitLen_mono' hle)]
            · rw [max_eq_left (by omega), max_eq_left (natBitLen_mono' (by omega))]
          have h3 : natBitLen a.1.natAbs ≤ (encInt a.1).length := by
            unfold encInt; simp only [List.length_cons]; have := natBitLen_le_encNat_length a.1.natAbs; omega
          have h4 : (encUPoly (a :: t)).length = 1 + (encInt a.1).length + (encList encUnary a.2).length + (encUPoly t).length := by
            simp [encUPoly, encList, encUMon]; omega
          omega
      have hle_take : ∀ (l : UPoly) (k : ℕ), (encUPoly (l.take k)).length ≤ (encUPoly l).length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro k; cases k with
          | zero => simp [encUPoly, encList]
          | succ k => have := ih k; simp only [List.take_succ_cons, encUPoly, encList, List.length_cons, List.length_append] at this ⊢; omega
      have h1 := hbl (f.take k) 0
      have h0 : natBitLen 0 = 1 := rfl
      have h2 := encNat_length_le (uPolyMaxCoeff (f.take k))
      have h3 := hle_take f k
      have hB : B.eval (encUPoly f).length = 4 * (encUPoly f).length + 4 := by simp [B]
      change (encNat (uPolyMaxCoeff (f.take k))).length ≤ B.eval _
      unfold uPolyMaxCoeff at h2 ⊢
      rw [hB]; omega))

/-- Compute `uniformBitWidth X` in `PolyTM` on `BoundedPLLETR P`! -/
lemma plletr_uniformBitWidth_polyTM (P : Polynomial ℕ) :
    PolyTM (encBoundedPLLETR P) encNat (fun x => uniformBitWidth x.1) := by
  let eIn := encBoundedPLLETR P
  have hPolys : PolyTM eIn (encList encUPoly) (fun x => (collectAllPolys x.1.formula).map uPolyOf) :=
    PolyTM.of_eq (fun x => uCollectAllPolys_eq x.1.formula)
      (PolyTM.comp' (plletr_rpn_polyTM P) uCollectAllPolys_polyTM)
  have hMaxD0 := plletr_maxNormSqProd_polyTM P
  have hMaxD : PolyTM eIn encNat (fun x => maxNormSqProd x.1 + 1) := PolyTM.comp' hMaxD0 PolyTM.natSucc
  -- `maxLen = max 1 (polys.foldl (fun acc f => max acc f.length) 0)`
  have hMaxLen : PolyTM eIn encNat (fun x => (collectAllPolys x.1.formula).foldr (fun f acc => max f.length acc) 1) := by
    let eU : Unit → List Bool := fun _ => []
    let eQ := encProd eU (encProd encNat encUPoly)
    have hStep : PolyTM eQ encNat (fun q => max q.2.1 q.2.2.length) :=
      PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.listLen splitEncUMon)) PolyTM.natMax
    let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
    have hFold : PolyTM (encList encUPoly) encNat (fun ps => ps.foldl (fun acc f => max acc f.length) 1) :=
      PolyTM.listFoldl_on (ea := eU) (es := encNat) (encA := encUPoly) (eg := encList encUPoly)
        splitEncUPoly (PolyTM.const _ eU ()) (PolyTM.const _ encNat 1) (PolyTM.id _) hStep B (fun ps k _ => by
          have hle : ∀ (l : List UPoly) (init : ℕ), l.foldl (fun acc f => max acc f.length) init ≤ max init (encList encUPoly l).length := by
            intro l; induction l with
            | nil => intro init; simp [encList]
            | cons a t ih =>
              intro init; simp only [List.foldl_cons]
              have h1 := ih (max init a.length)
              have h2 : a.length < (encUPoly a).length := encList_length_ge encUMon a
              have h3 : (encList encUPoly (a :: t)).length = 1 + (encUPoly a).length + (encList encUPoly t).length := by
                simp [encList]; omega
              omega
          have htake : ∀ (l : List UPoly) (k : ℕ), (encList encUPoly (l.take k)).length ≤ (encList encUPoly l).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro k; cases k with
              | zero => simp [encList]
              | succ k => simp only [List.take_succ_cons, encList, List.length_cons, List.length_append]; have := ih k; omega
          have h1 := le_trans (hle (ps.take k) 1) (max_le_max_left 1 (htake ps k))
          have h2 := encNat_length_le ((ps.take k).foldl (fun acc f => max acc f.length) 1)
          have h3 : natBitLen ((ps.take k).foldl (fun acc f => max acc f.length) 1) ≤ (encList encUPoly ps).length + 2 := by
            unfold natBitLen; have := Nat.log_le_self 2 ((ps.take k).foldl (fun acc f => max acc f.length) 1); omega
          have hB : B.eval (encList encUPoly ps).length = 4 * (encList encUPoly ps).length + 8 := by simp [B]
          dsimp only [id]
          change (encNat ((ps.take k).foldl (fun acc f => max acc f.length) 1)).length ≤ B.eval _
          rw [hB]; omega)
    refine PolyTM.of_eq (fun x => ?_) (PolyTM.comp' hPolys hFold)
    rw [foldl_max_eq_foldr_max, List.foldr_map]
    have hfold_one : ∀ (l : List (SparsePoly x.1.n)),
        max 1 (l.foldr (fun f acc => max (uPolyOf f).length acc) 0) =
        l.foldr (fun f acc => max f.length acc) 1 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, ← ih, uPolyOf, List.length_map]; omega
    exact hfold_one (collectAllPolys x.1.formula)
  -- `maxC`: fold over `(collectAllPolys x.1.formula).map uPolyOf` with env `maxD = maxNormSqProd x.1 + 1`!
  have hMaxC : PolyTM eIn encNat (fun x => (collectAllPolys x.1.formula).foldr (fun f acc => max (polyCoeffBound x.1 f) acc) 1) := by
    let eQ := encProd encNat (encProd encNat encUPoly)
    have hStep : PolyTM eQ encNat (fun q => max q.2.1 ((uPolyMaxCoeff q.2.2 + 1) * q.1 ^ (uPolyMaxDeg q.2.2 + 1))) := by
      have hDeg1 : PolyTM eQ encNat (fun q => uPolyMaxDeg q.2.2 + 1) :=
        PolyTM.comp' (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) uPolyMaxDeg_polyTM) PolyTM.natSucc
      have hPow : PolyTM eQ encNat (fun q => q.1 ^ (uPolyMaxDeg q.2.2 + 1)) :=
        PolyTM.natPow_on PolyTM.fst hDeg1 (Polynomial.X + Polynomial.C 1) (fun q => by
          have h1 := uPolyMaxDeg_le_encLen q.2.2
          have h2 : (encUPoly q.2.2).length ≤ (eQ q).length :=
            le_trans (right_le_encProd_length encNat encUPoly q.2) (right_le_encProd_length encNat (encProd encNat encUPoly) q)
          dsimp only [eQ] at h2 ⊢; simp; omega)
      have hCoeff1 : PolyTM eQ encNat (fun q => uPolyMaxCoeff q.2.2 + 1) :=
        PolyTM.comp' (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) uPolyMaxCoeff_polyTM) PolyTM.natSucc
      exact PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) (PolyTM.comp₂ hCoeff1 hPow PolyTM.natMul) PolyTM.natMax
    -- Bound on intermediate `maxC`: each `polyCoeffBound X f` has bitlen `≤ |encodePLLETR X| * (4 * |encodePLLETR X| + 4)`!
    let B : Polynomial ℕ := Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 20
    have hFold := PolyTM.listFoldl_on (ea := encNat) (es := encNat) (encA := encUPoly) (eg := eIn)
      splitEncUPoly hMaxD (PolyTM.const eIn encNat 1) hPolys hStep B (fun x k _ => by
        set N := (eIn x).length
        -- Bound `natBitLen (maxNormSqProd x.1 + 1) ≤ 3 * N + 3`
        have hD_bl : natBitLen (maxNormSqProd x.1 + 1) ≤ 3 * N + 3 := by
          have hprod_bl : ∀ (l : List IntVec2), natBitLen (l.map IntVec2.normSq).prod ≤ 3 * (encList encIntVec2 l).length + 1 := by
            intro l; induction l with
            | nil => simp [natBitLen, encList]
            | cons u t ih =>
              simp only [List.map_cons, List.prod_cons, encList, List.length_cons, List.length_append]
              have hmul := natBitLen_mul_le' u.normSq (t.map IntVec2.normSq).prod
              have hu : natBitLen u.normSq ≤ 2 * (encIntVec2 u).length + 1 := by
                have h1 : natBitLen u.a.natAbs ≤ (encInt u.a).length := by
                  unfold encInt; simp; have := natBitLen_le_encNat_length u.a.natAbs; omega
                have h2 : natBitLen u.b.natAbs ≤ (encInt u.b).length := by
                  unfold encInt; simp; have := natBitLen_le_encNat_length u.b.natAbs; omega
                have hsq1 := natBitLen_mul_le' u.a.natAbs u.a.natAbs
                have hsq2 := natBitLen_mul_le' u.b.natAbs u.b.natAbs
                have hadd := natBitLen_add_le' (u.a.natAbs * u.a.natAbs) (u.b.natAbs * u.b.natAbs)
                unfold IntVec2.normSq encIntVec2; simp only [pow_two, List.length_append]; omega
              omega
          have hpairs_le : (encList encIntVec2 (List.ofFn x.1.pairs)).length ≤ N := by
            change _ ≤ (encBoundedPLLETR P x).length
            rw [encBoundedPLLETR_split]; simp only [List.length_append]; omega
          have hmax_eq : maxNormSqProd x.1 = ((List.ofFn x.1.pairs).map IntVec2.normSq).prod := by
            unfold maxNormSqProd; rw [List.map_ofFn, Fin.prod_ofFn]; rfl
          have h1 := hprod_bl (List.ofFn x.1.pairs)
          have h2 := natBitLen_add_le' (maxNormSqProd x.1) 1
          have h3 : natBitLen 1 = 1 := rfl
          rw [hmax_eq] at h2 ⊢; omega
        -- Bound every `f ∈ collectAllPolys x.1.formula`: `(encUPoly (uPolyOf f)).length ≤ N`
        have hPol_le : ∀ f ∈ collectAllPolys x.1.formula, (encUPoly (uPolyOf f)).length ≤ N := by
          have hgen : ∀ {n : ℕ} (φ : QFFormula n) (f : SparsePoly n), f ∈ collectAllPolys φ → (encSparsePoly f).length ≤ (encQFFormula φ).length := by
            intro n φ; induction φ with
            | atom a => intro f hf; cases a <;> simp [collectAllPolys] at hf <;> subst hf <;> simp [encQFFormula, encQFAtom] <;> omega
            | const _ => intro f hf; simp [collectAllPolys] at hf
            | not ψ ih => intro f hf; simp [collectAllPolys] at hf; have := ih f hf; simp [encQFFormula]; omega
            | and ψ₁ ψ₂ ih₁ ih₂ =>
              intro f hf; simp [collectAllPolys] at hf
              rcases hf with h1 | h2
              · have := ih₁ f h1; simp [encQFFormula]; omega
              · have := ih₂ f h2; simp [encQFFormula]; omega
            | or ψ₁ ψ₂ ih₁ ih₂ =>
              intro f hf; simp [collectAllPolys] at hf
              rcases hf with h1 | h2
              · have := ih₁ f h1; simp [encQFFormula]; omega
              · have := ih₂ f h2; simp [encQFFormula]; omega
          intro f hf
          rw [encUPoly_uPolyOf]
          have h1 := hgen x.1.formula f hf
          have h2 : (encQFFormula x.1.formula).length ≤ N := by
            change _ ≤ (encBoundedPLLETR P x).length
            unfold encBoundedPLLETR encodePLLETR; simp only [List.length_append]; omega
          omega
        -- Bound `natBitLen` of foldl over `((collectAllPolys x.1.formula).map uPolyOf).take k`
        have hFold_bl : ∀ (l : List UPoly) (init : ℕ),
            (∀ f ∈ l, (encUPoly f).length ≤ N) →
            natBitLen init ≤ (N + 1) * (3 * N + 3) + N + 5 →
            natBitLen (l.foldl (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))) init) ≤
              (N + 1) * (3 * N + 3) + N + 5 := by
          intro l; induction l with
          | nil => intro init _ hinit; simpa using hinit
          | cons f t ih =>
            intro init hall hinit
            simp only [List.foldl_cons]
            apply ih _ (fun g hg => hall g (List.mem_cons_of_mem _ hg))
            have hf := hall f (List.mem_cons_self ..)
            have hdeg : uPolyMaxDeg f ≤ N := le_trans (uPolyMaxDeg_le_encLen f) hf
            have hcoeff : natBitLen (uPolyMaxCoeff f + 1) ≤ N + 3 := by
              have hbl_c : ∀ (ms : UPoly) (i0 : ℕ), natBitLen (ms.foldl (fun acc m => max acc m.1.natAbs) i0) ≤ max (natBitLen i0) (encUPoly ms).length := by
                intro ms; induction ms with
                | nil => intro i0; simp [encUPoly, encList]
                | cons a t ih =>
                  intro i0; simp only [List.foldl_cons]
                  have h1 := ih (max i0 a.1.natAbs)
                  have h2 : natBitLen (max i0 a.1.natAbs) = max (natBitLen i0) (natBitLen a.1.natAbs) := by
                    by_cases hle : i0 ≤ a.1.natAbs
                    · rw [max_eq_right hle, max_eq_right (natBitLen_mono' hle)]
                    · rw [max_eq_left (by omega), max_eq_left (natBitLen_mono' (by omega))]
                  have h3 : natBitLen a.1.natAbs ≤ (encInt a.1).length := by
                    unfold encInt; simp; have := natBitLen_le_encNat_length a.1.natAbs; omega
                  have h4 : (encUPoly (a :: t)).length = 1 + (encInt a.1).length + (encList encUnary a.2).length + (encUPoly t).length := by
                    simp [encUPoly, encList, encUMon]; omega
                  omega
              have h1 : natBitLen (uPolyMaxCoeff f) ≤ max (natBitLen 0) (encUPoly f).length := hbl_c f 0
              have h2 := natBitLen_add_le' (uPolyMaxCoeff f) 1
              have h0 : natBitLen 0 = 1 := rfl
              have h1' : natBitLen 1 = 1 := rfl
              omega
            have hpow : natBitLen ((maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1)) ≤ (N + 1) * (3 * N + 3) + 1 := by
              have h1 := natBitLen_pow_le (maxNormSqProd x.1 + 1) (uPolyMaxDeg f + 1)
              have h2 := Nat.mul_le_mul (by omega : uPolyMaxDeg f + 1 ≤ N + 1) hD_bl
              omega
            have hmul := natBitLen_mul_le' (uPolyMaxCoeff f + 1) ((maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))
            have hmax : natBitLen (max init ((uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))) ≤
                max (natBitLen init) (natBitLen ((uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))) := by
              by_cases hle : init ≤ (uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1)
              · rw [max_eq_right hle]; exact le_max_right _ _
              · rw [max_eq_left (by omega)]; exact le_max_left _ _
            omega
        have hall_take : ∀ f ∈ ((collectAllPolys x.1.formula).map uPolyOf).take k, (encUPoly f).length ≤ N := by
          intro f hf
          have hmem := List.mem_of_mem_take hf
          rcases List.mem_map.mp hmem with ⟨g, hg, rfl⟩
          exact hPol_le g hg
        have hbl := hFold_bl (((collectAllPolys x.1.formula).map uPolyOf).take k) 1 hall_take (by
          have : natBitLen 1 = 1 := rfl; omega)
        have hEnc := encNat_length_le ((((collectAllPolys x.1.formula).map uPolyOf).take k).foldl
          (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))) 1)
        have hB : B.eval N = 20 * N ^ 2 + 20 * N + 20 := by simp [B]
        dsimp only
        change (encNat ((((collectAllPolys x.1.formula).map uPolyOf).take k).foldl
          (fun acc f => max acc ((uPolyMaxCoeff f + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg f + 1))) 1)).length ≤ B.eval N
        rw [hB]
        have hring : (N + 1) * (3 * N + 3) = 3 * N ^ 2 + 6 * N + 3 := by ring
        omega)
    refine PolyTM.of_eq (fun x => ?_) hFold
    dsimp only
    rw [foldl_max_eq_foldr_max, List.foldr_map]
    have hfold_one : ∀ (l : List (SparsePoly x.1.n)),
        max 1 (l.foldr (fun f acc => max ((uPolyMaxCoeff (uPolyOf f) + 1) * (maxNormSqProd x.1 + 1) ^ (uPolyMaxDeg (uPolyOf f) + 1)) acc) 0) =
        l.foldr (fun f acc => max (polyCoeffBound x.1 f) acc) 1 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldr_cons, ← ih, uPolyMaxCoeff_eq, uPolyMaxDeg_eq]
        unfold polyCoeffBound; omega
    exact hfold_one (collectAllPolys x.1.formula)
  have hBVal := PolyTM.comp' (g := fun n => n + 4)
    (PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ hMaxLen hMaxC PolyTM.natMul) hMaxD PolyTM.natMul)
      (PolyTM.comp₂ hMaxD hMaxD PolyTM.natMul) PolyTM.natAdd)
    (PolyTM.natAddConst 4)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp' (g := fun n => n + 4) (PolyTM.comp' hBVal PolyTM.natLog2) (PolyTM.natAddConst 4))

end PLLETRParsing

/-! ## Section 2C: Untyped `toWeakRowSystem` Compiler (`PolyTM` + `uCircOfCB` equivalence) -/

section ToWeakRowSystemPolyTM

open CircuitBuilder

/-! ### 2C.0 Basic Utilities (`uIntToTwosNat`, `listSet_nat`) -/

lemma PolyTM.toNat_of {α : Type} {ea : α → List Bool} {f : α → ℕ} (h : PolyTM ea encUnary f) :
    PolyTM ea encNat f := by
  have h' := PolyTM.comp' h PolyTM.unaryToNat
  exact PolyTM.of_eq (fun _ => rfl) h'

lemma uIntToTwosNat_polyTM :
    PolyTM (encProd encUnary encInt) encNat (fun p => intToTwosNat p.1 p.2) := by
  let eIn := encProd encUnary encInt
  have hW : PolyTM eIn encNat Prod.fst := PolyTM.toNat_of PolyTM.fst
  have h2W : PolyTM eIn encNat (fun p => 2 ^ p.1) :=
    PolyTM.natPow_on (PolyTM.const eIn encNat 2) hW Polynomial.X (fun p => by
      have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
      have h2 := left_le_encProd_length encUnary encInt p
      dsimp only [eIn]; simp; omega)
  have hAbs : PolyTM eIn encNat (fun p => p.2.natAbs) := PolyTM.comp' PolyTM.snd PolyTM.intNatAbs
  have hMod : PolyTM eIn encNat (fun p => p.2.natAbs % 2 ^ p.1) := PolyTM.comp₂ hAbs h2W PolyTM.natMod
  have hNeg : PolyTM eIn encNat (fun p => (2 ^ p.1 - p.2.natAbs % 2 ^ p.1) % 2 ^ p.1) :=
    PolyTM.comp₂ (PolyTM.comp₂ h2W hMod PolyTM.natSub) h2W PolyTM.natMod
  have hNonNeg : PolyTM eIn encBool (fun p => decide (0 ≤ p.2)) :=
    PolyTM.comp₂ (PolyTM.const eIn encInt 0) PolyTM.snd PolyTM.intBle
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hNonNeg hMod hNeg)
  unfold intToTwosNat
  by_cases hz : 0 ≤ p.2
  · simp only [hz, decide_true, ↓reduceIte]
    have : p.2.natAbs = p.2.toNat := by omega
    rw [this]
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    have : p.2.natAbs = (-p.2).toNat := by omega
    rw [this]

lemma listSet_nat_polyTM :
    PolyTM (encProd (encList encNat) (encProd encNat encNat)) (encList encNat)
      (fun p => p.1.set p.2.1 p.2.2) := by
  let eIn := encProd (encList encNat) (encProd encNat encNat)
  let eEnv := encProd encNat encNat
  let eItem := encCat encNat encNat
  have hStep : PolyTM (encProd eEnv eItem) encNat (fun q => if q.2.2 == q.1.1 then q.1.2 else q.2.1) :=
    PolyTM.ite
      (PolyTM.comp₂ (PolyTM.comp' PolyTM.snd (PolyTM.snd_cat splitEncNat)) (PolyTM.fst_of PolyTM.fst) PolyTM.natBeq)
      (PolyTM.snd_of PolyTM.fst)
      (PolyTM.comp' PolyTM.snd (PolyTM.fst_cat splitEncNat))
  have hZip : PolyTM eIn (encProd eEnv (encList eItem)) (fun p => (p.2, p.1.zipIdx)) :=
    PolyTM.pair PolyTM.snd (PolyTM.comp' PolyTM.fst (PolyTM.listZipIdx splitEncNat))
  have hMap := PolyTM.comp' hZip (PolyTM.listMap (f := fun env item => if item.2 == env.1 then env.2 else item.1)
    (HasPolySplitter.append splitEncNat splitEncNat) hStep)
  refine PolyTM.of_eq (fun p => ?_) hMap
  rcases p with ⟨l, idx, val⟩
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_set]
    by_cases heq : i = idx
    · subst heq; simp
    · have hne : idx ≠ i := Ne.symm heq
      simp [heq, hne]

/-! ### 2C.1 `uBuildValidSel` -/

def uExistsBitStep (m i : ℕ) (st : UCirc × ℕ) (k : ℕ) : UCirc × ℕ :=
  uOr st.1 st.2 (i * m + k)

def uExistsBit (m i : ℕ) (c : UCirc) : UCirc × ℕ :=
  (List.range m).foldl (uExistsBitStep m i) (uConst c false)

def uAtMostOnePairsStep (m i e₁ : ℕ) (st : UCirc × ℕ) (k : ℕ) : UCirc × ℕ :=
  if e₁ < k then
    let r1 := uAnd st.1 (i * m + e₁) (i * m + k)
    let r2 := uNot r1.1 r1.2
    uAnd r2.1 st.2 r2.2
  else st

def uAtMostOnePairs (m i e₁ : ℕ) (c : UCirc) : UCirc × ℕ :=
  (List.range m).foldl (uAtMostOnePairsStep m i e₁) (uConst c true)

def uAtMostOneStep (m i : ℕ) (st : UCirc × ℕ) (k : ℕ) : UCirc × ℕ :=
  let r := uAtMostOnePairs m i k st.1
  uAnd r.1 st.2 r.2

def uAtMostOne (m i : ℕ) (c : UCirc) : UCirc × ℕ :=
  (List.range m).foldl (uAtMostOneStep m i) (uConst c true)

def uBuildValidSelStep (m : ℕ) (st : UCirc × ℕ) (k : ℕ) : UCirc × ℕ :=
  let r1 := uExistsBit m k st.1
  let r2 := uAtMostOne m k r1.1
  let r3 := uAnd r2.1 r1.2 r2.2
  uAnd r3.1 st.2 r3.2

def uBuildValidSel (m n : ℕ) (c : UCirc) : UCirc × ℕ :=
  (List.range n).foldl (uBuildValidSelStep m) (uConst c true)

-- Wire-count and encoding-length bounds for `uBuildValidSel`
lemma uExistsBit_numWires (m i : ℕ) (c : UCirc) (k : ℕ) :
    uNumWires ((List.range k).foldl (uExistsBitStep m i) (uConst c false)).1 = uNumWires c + 1 + 4 * k := by
  induction k with
  | zero => simp [uConst, uPushGate, uNumWires]; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uExistsBitStep m i) (uConst c false)
    obtain ⟨ha, hb, _, _⟩ := uOr_enc_le prev.1 prev.2 (i * m + k)
    change uNumWires (uOr prev.1 prev.2 (i * m + k)).1 = _
    unfold uNumWires at ih ⊢; omega

lemma uExistsBit_enc_le (m i : ℕ) (c : UCirc) (k : ℕ) :
    let r := (List.range k).foldl (uExistsBitStep m i) (uConst c false)
    (encUCirc r.1).length ≤ (encUCirc c).length + (1 + 4 * k) * (4 * natBitLen (uNumWires c + 1 + 4 * k + i * m + k + 4) + 16) + 8 ∧
    r.2 ≤ uNumWires c + 1 + 4 * k := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    obtain ⟨_, _, hw, h1e⟩ := uConst_enc_le c false
    unfold uNumWires at *; constructor <;> omega
  | succ k ih =>
    rcases ih with ⟨he, hw⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uExistsBitStep m i) (uConst c false)
    have hnw : uNumWires prev.1 = uNumWires c + 1 + 4 * k := uExistsBit_numWires m i c k
    obtain ⟨_, _, hw', hor⟩ := uOr_enc_le prev.1 prev.2 (i * m + k)
    set B := natBitLen (uNumWires c + 1 + 4 * (k + 1) + i * m + (k + 1) + 4)
    have hbl1 : natBitLen (uNumWires prev.1 + 4) ≤ B := natBitLen_mono' (by omega)
    have hbl4 : natBitLen (uNumWires c + 1 + 4 * k + i * m + k + 4) ≤ B := natBitLen_mono' (by omega)
    have hmul : (1 + 4 * k) * (4 * natBitLen (uNumWires c + 1 + 4 * k + i * m + k + 4) + 16) ≤
        (1 + 4 * k) * (4 * B + 16) := Nat.mul_le_mul_left _ (by omega)
    change (encUCirc (uOr prev.1 prev.2 (i * m + k)).1).length ≤ _ ∧ (uOr prev.1 prev.2 (i * m + k)).2 ≤ _
    constructor
    · have hring : (1 + 4 * (k + 1)) * (4 * B + 16) = (1 + 4 * k) * (4 * B + 16) + 16 * B + 64 := by ring
      linarith only [he, hor, hbl1, hmul, hring]
    · unfold uNumWires at hnw ⊢; omega

lemma uAtMostOnePairs_numWires_le (m i e₁ : ℕ) (c : UCirc) (k : ℕ) :
    uNumWires ((List.range k).foldl (uAtMostOnePairsStep m i e₁) (uConst c true)).1 ≤ uNumWires c + 1 + 3 * k := by
  induction k with
  | zero => simp [uConst, uPushGate, uNumWires]; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [uAtMostOnePairsStep]
    split_ifs
    · simp only [uAnd, uNot, uPushGate, uNumWires] at ih ⊢; omega
    · omega

lemma uAtMostOnePairs_enc_le (m i e₁ : ℕ) (c : UCirc) (k : ℕ) :
    let r := (List.range k).foldl (uAtMostOnePairsStep m i e₁) (uConst c true)
    (encUCirc r.1).length ≤ (encUCirc c).length + (1 + 3 * k) * (4 * natBitLen (uNumWires c + 1 + 3 * k + i * m + e₁ + k + 4) + 16) + 8 ∧
    r.2 ≤ uNumWires c + 1 + 3 * k := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    obtain ⟨_, _, hw, h1e⟩ := uConst_enc_le c true
    unfold uNumWires at *; constructor <;> omega
  | succ k ih =>
    rcases ih with ⟨he, hw⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uAtMostOnePairsStep m i e₁) (uConst c true)
    have hnw : uNumWires prev.1 ≤ uNumWires c + 1 + 3 * k := uAtMostOnePairs_numWires_le m i e₁ c k
    set B := natBitLen (uNumWires c + 1 + 3 * (k + 1) + i * m + e₁ + (k + 1) + 4)
    have hbl4 : natBitLen (uNumWires c + 1 + 3 * k + i * m + e₁ + k + 4) ≤ B := natBitLen_mono' (by omega)
    have hmul : (1 + 3 * k) * (4 * natBitLen (uNumWires c + 1 + 3 * k + i * m + e₁ + k + 4) + 16) ≤
        (1 + 3 * k) * (4 * B + 16) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [uAtMostOnePairsStep]
    split_ifs with hlt
    · set r1 := uAnd prev.1 (i * m + e₁) (i * m + k)
      set r2 := uNot r1.1 r1.2
      obtain ⟨h1a, h1b, hr1w, he1⟩ := uAnd_enc_le prev.1 (i * m + e₁) (i * m + k)
      obtain ⟨h2a, h2b, hr2w, he2⟩ := uNot_enc_le r1.1 r1.2
      obtain ⟨_, _, hw', he3⟩ := uAnd_enc_le r2.1 prev.2 r2.2
      have hnw1 : uNumWires r1.1 = uNumWires prev.1 + 1 := by
        dsimp only [r1] at h1a h1b ⊢; unfold uNumWires; omega
      have hnw2 : uNumWires r2.1 = uNumWires prev.1 + 2 := by
        dsimp only [r2] at h2a h2b ⊢; unfold uNumWires at hnw1 ⊢; omega
      have h1 : natBitLen (uNumWires prev.1) ≤ B := natBitLen_mono' (by omega)
      have h2 : natBitLen (uNumWires r1.1) ≤ B := natBitLen_mono' (by omega)
      have h3 : natBitLen (uNumWires r2.1) ≤ B := natBitLen_mono' (by omega)
      have hring : (1 + 3 * (k + 1)) * (4 * B + 16) = (1 + 3 * k) * (4 * B + 16) + 12 * B + 48 := by ring
      constructor
      · linarith only [he, he1, he2, he3, hmul, h1, h2, h3, hring]
      · unfold uNumWires at hnw hnw2 ⊢; omega
    · have hring : (1 + 3 * (k + 1)) * (4 * B + 16) = (1 + 3 * k) * (4 * B + 16) + 12 * B + 48 := by ring
      constructor
      · linarith only [he, hmul, hring]
      · omega

lemma uAtMostOne_numWires_le (m i : ℕ) (c : UCirc) (k : ℕ) :
    uNumWires ((List.range k).foldl (uAtMostOneStep m i) (uConst c true)).1 ≤ uNumWires c + 1 + k * (3 * m + 2) := by
  induction k with
  | zero => simp [uConst, uPushGate, uNumWires]; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uAtMostOneStep m i) (uConst c true)
    dsimp only [uAtMostOneStep]
    have h1 := uAtMostOnePairs_numWires_le m i k prev.1 m
    have h2 : uNumWires (uAnd (uAtMostOnePairs m i k prev.1).1 prev.2 (uAtMostOnePairs m i k prev.1).2).1 =
        uNumWires (uAtMostOnePairs m i k prev.1).1 + 1 := by simp [uAnd, uPushGate, uNumWires]; omega
    change uNumWires (uAnd _ _ _).1 ≤ _
    rw [h2]; dsimp only [uAtMostOnePairs]; nlinarith

lemma uAtMostOne_enc_le (m i : ℕ) (c : UCirc) (k : ℕ) :
    let r := (List.range k).foldl (uAtMostOneStep m i) (uConst c true)
    (encUCirc r.1).length ≤
      (encUCirc c).length + (1 + k * (3 * m + 2)) * (4 * natBitLen (uNumWires c + 1 + k * (3 * m + 2) + i * m + k + m + 8) + 24) + 8 ∧
    r.2 ≤ uNumWires c + 1 + k * (3 * m + 2) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    obtain ⟨_, _, hw, h1e⟩ := uConst_enc_le c true
    unfold uNumWires at *; constructor <;> omega
  | succ k ih =>
    rcases ih with ⟨he, hw⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uAtMostOneStep m i) (uConst c true)
    have hnw : uNumWires prev.1 ≤ uNumWires c + 1 + k * (3 * m + 2) := uAtMostOne_numWires_le m i c k
    set r1 := uAtMostOnePairs m i k prev.1
    obtain ⟨he1, hr1w⟩ := uAtMostOnePairs_enc_le m i k prev.1 m
    have hnw1 : uNumWires r1.1 ≤ uNumWires prev.1 + 1 + 3 * m := uAtMostOnePairs_numWires_le m i k prev.1 m
    change (encUCirc r1.1).length ≤ _ at he1
    change r1.2 ≤ _ at hr1w
    obtain ⟨_, _, _, he2⟩ := uAnd_enc_le r1.1 prev.2 r1.2
    set B := natBitLen (uNumWires c + 1 + (k + 1) * (3 * m + 2) + i * m + (k + 1) + m + 8)
    have hbl_prev : natBitLen (uNumWires c + 1 + k * (3 * m + 2) + i * m + k + m + 8) ≤ B :=
      natBitLen_mono' (by nlinarith)
    have hbl_r1 : natBitLen (uNumWires prev.1 + 1 + 3 * m + i * m + k + m + 4) ≤ B :=
      natBitLen_mono' (by nlinarith)
    have hbl_a1 : natBitLen (uNumWires r1.1) ≤ B := natBitLen_mono' (by nlinarith)
    have hmul1 : (1 + k * (3 * m + 2)) * (4 * natBitLen (uNumWires c + 1 + k * (3 * m + 2) + i * m + k + m + 8) + 24) ≤
        (1 + k * (3 * m + 2)) * (4 * B + 24) := Nat.mul_le_mul_left _ (by omega)
    have hmul2 : (1 + 3 * m) * (4 * natBitLen (uNumWires prev.1 + 1 + 3 * m + i * m + k + m + 4) + 16) ≤
        (1 + 3 * m) * (4 * B + 16) := Nat.mul_le_mul_left _ (by omega)
    have hw' : (uAtMostOneStep m i prev k).2 = uNumWires r1.1 := rfl
    change (encUCirc (uAnd r1.1 prev.2 r1.2).1).length ≤ _ ∧ (uAtMostOneStep m i prev k).2 ≤ _
    constructor
    · have hring : (1 + (k + 1) * (3 * m + 2)) * (4 * B + 24) =
          (1 + k * (3 * m + 2)) * (4 * B + 24) + (1 + 3 * m) * (4 * B + 24) + (4 * B + 24) := by ring
      have hring2 : (1 + 3 * m) * (4 * B + 24) = (1 + 3 * m) * (4 * B + 16) + 8 * (1 + 3 * m) := by ring
      have hm0 : 0 ≤ m := Nat.zero_le m
      linarith only [he, he1, he2, hmul1, hmul2, hbl_a1, hring, hring2, hm0]
    · nlinarith

lemma uBuildValidSel_numWires_le (m : ℕ) (c : UCirc) (k : ℕ) :
    uNumWires ((List.range k).foldl (uBuildValidSelStep m) (uConst c true)).1 ≤
      uNumWires c + 1 + k * (m * (3 * m + 2) + 4 * m + 4) := by
  induction k with
  | zero => simp [uConst, uPushGate, uNumWires]; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uBuildValidSelStep m) (uConst c true)
    dsimp only [uBuildValidSelStep]
    have h1 := uExistsBit_numWires m k prev.1 m
    have h2 := uAtMostOne_numWires_le m k (uExistsBit m k prev.1).1 m
    have h3 : uNumWires (uAnd (uAnd (uAtMostOne m k (uExistsBit m k prev.1).1).1 (uExistsBit m k prev.1).2 (uAtMostOne m k (uExistsBit m k prev.1).1).2).1
        prev.2 (uAnd (uAtMostOne m k (uExistsBit m k prev.1).1).1 (uExistsBit m k prev.1).2 (uAtMostOne m k (uExistsBit m k prev.1).1).2).2).1 =
        uNumWires (uAtMostOne m k (uExistsBit m k prev.1).1).1 + 2 := by
      simp [uAnd, uPushGate, uNumWires]; omega
    change uNumWires (uAnd _ _ _).1 ≤ _
    rw [h3]; dsimp only [uAtMostOne, uExistsBit] at h1 h2 ⊢; nlinarith

lemma uBuildValidSel_enc_le (m : ℕ) (c : UCirc) (k : ℕ) :
    let r := (List.range k).foldl (uBuildValidSelStep m) (uConst c true)
    (encUCirc r.1).length ≤
      (encUCirc c).length + (1 + k * (m * (3 * m + 2) + 4 * m + 4)) *
        (4 * natBitLen (uNumWires c + 1 + k * (m * (3 * m + 2) + 4 * m + 4) + k * m + 2 * m + 16) + 32) + 8 ∧
    r.2 ≤ uNumWires c + 1 + k * (m * (3 * m + 2) + 4 * m + 4) := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    obtain ⟨_, _, hw, h1e⟩ := uConst_enc_le c true
    unfold uNumWires at *; constructor <;> omega
  | succ k ih =>
    rcases ih with ⟨he, hw⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uBuildValidSelStep m) (uConst c true)
    have hnw : uNumWires prev.1 ≤ uNumWires c + 1 + k * (m * (3 * m + 2) + 4 * m + 4) := uBuildValidSel_numWires_le m c k
    set r1 := uExistsBit m k prev.1
    set r2 := uAtMostOne m k r1.1
    set r3 := uAnd r2.1 r1.2 r2.2
    obtain ⟨he1, hr1w⟩ := uExistsBit_enc_le m k prev.1 m
    have hnw1 : uNumWires r1.1 = uNumWires prev.1 + 1 + 4 * m := uExistsBit_numWires m k prev.1 m
    obtain ⟨he2, hr2w⟩ := uAtMostOne_enc_le m k r1.1 m
    have hnw2 : uNumWires r2.1 ≤ uNumWires r1.1 + 1 + m * (3 * m + 2) := uAtMostOne_numWires_le m k r1.1 m
    change (encUCirc r1.1).length ≤ _ at he1
    change (encUCirc r2.1).length ≤ _ at he2
    obtain ⟨_, _, hr3w, he3⟩ := uAnd_enc_le r2.1 r1.2 r2.2
    obtain ⟨_, _, _, he4⟩ := uAnd_enc_le r3.1 prev.2 r3.2
    have hnw3 : uNumWires r3.1 = uNumWires r2.1 + 1 := by simp [r3, uAnd, uPushGate, uNumWires]; omega
    set S := m * (3 * m + 2) + 4 * m + 4
    have hkS : (k + 1) * S = k * S + S := by ring
    have hkm : (k + 1) * m = k * m + m := by ring
    have hSdef : S = m * (3 * m + 2) + 4 * m + 4 := rfl
    set B := natBitLen (uNumWires c + 1 + (k + 1) * S + (k + 1) * m + 2 * m + 16)
    have hbl_p : natBitLen (uNumWires c + 1 + k * S + k * m + 2 * m + 16) ≤ B := natBitLen_mono' (by omega)
    have hbl_1 : natBitLen (uNumWires prev.1 + 1 + 4 * m + k * m + m + 4) ≤ B := natBitLen_mono' (by omega)
    have hbl_2 : natBitLen (uNumWires r1.1 + 1 + m * (3 * m + 2) + k * m + m + m + 8) ≤ B := natBitLen_mono' (by omega)
    have hbl_a1 : natBitLen (uNumWires r2.1) ≤ B := natBitLen_mono' (by omega)
    have hbl_a4 : natBitLen (uNumWires r3.1) ≤ B := natBitLen_mono' (by omega)
    have hm0 : (1 + k * S) * (4 * natBitLen (uNumWires c + 1 + k * S + k * m + 2 * m + 16) + 32) ≤
        (1 + k * S) * (4 * B + 32) := Nat.mul_le_mul_left _ (by omega)
    have hm1 : (1 + 4 * m) * (4 * natBitLen (uNumWires prev.1 + 1 + 4 * m + k * m + m + 4) + 16) ≤
        (1 + 4 * m) * (4 * B + 16) := Nat.mul_le_mul_left _ (by omega)
    have hm2 : (1 + m * (3 * m + 2)) * (4 * natBitLen (uNumWires r1.1 + 1 + m * (3 * m + 2) + k * m + m + m + 8) + 24) ≤
        (1 + m * (3 * m + 2)) * (4 * B + 24) := Nat.mul_le_mul_left _ (by omega)
    have hw' : (uBuildValidSelStep m prev k).2 = uNumWires r3.1 := rfl
    change (encUCirc (uAnd r3.1 prev.2 r3.2).1).length ≤ _ ∧ (uBuildValidSelStep m prev k).2 ≤ _
    constructor
    · have hring : (1 + (k + 1) * S) * (4 * B + 32) =
          (1 + k * S) * (4 * B + 32) + (1 + 4 * m) * (4 * B + 32) + (1 + m * (3 * m + 2)) * (4 * B + 32) + 2 * (4 * B + 32) := by
        dsimp only [S]; ring
      have h16 : (1 + 4 * m) * (4 * B + 32) = (1 + 4 * m) * (4 * B + 16) + 16 * (1 + 4 * m) := by ring
      have h24 : (1 + m * (3 * m + 2)) * (4 * B + 32) = (1 + m * (3 * m + 2)) * (4 * B + 24) + 8 * (1 + m * (3 * m + 2)) := by ring
      have hm_ge : 0 ≤ m := Nat.zero_le m
      have hm2_ge : 0 ≤ m * (3 * m + 2) := Nat.zero_le _
      linarith only [he, he1, he2, he3, he4, hm0, hm1, hm2, hbl_a1, hbl_a4, hring, h16, h24, hm_ge, hm2_ge]
    · omega

-- `PolyTM` proofs for `uExistsBit`, `uAtMostOnePairs`, `uAtMostOne`, `uBuildValidSel`
lemma uExistsBit_polyTM :
    PolyTM (encProd encUnary (encProd encNat encUCirc)) (encProd encUCirc encNat)
      (fun p => uExistsBit p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUnary (encProd encNat encUCirc)
  let eEnv := encProd encNat encNat
  let eS := encProd encUCirc encNat
  let eStepIn := encProd eEnv (encProd eS encNat)
  have hStep : PolyTM eStepIn eS (fun t => uExistsBitStep t.1.1 t.1.2 t.2.1 t.2.2) := by
    have hIdx : PolyTM eStepIn encNat (fun t => t.1.2 * t.1.1 + t.2.2) :=
      PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.snd_of PolyTM.fst) (PolyTM.fst_of PolyTM.fst) PolyTM.natMul)
        (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd
    exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
      (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)) hIdx)) uOr_polyTM
  have hEnv : PolyTM eIn eEnv (fun p => (p.1, p.2.1)) :=
    PolyTM.pair (PolyTM.toNat_of PolyTM.fst) (PolyTM.fst_of PolyTM.snd)
  have hInit : PolyTM eIn eS (fun p => uConst p.2.2 false) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.const eIn encBool false)) uConst_polyTM
  have hM : PolyTM eIn encNat (fun p => p.1) := PolyTM.toNat_of PolyTM.fst
  let B : Polynomial ℕ := Polynomial.C 400 * Polynomial.X ^ 2 + Polynomial.C 1200 * Polynomial.X + Polynomial.C 1000
  have hLoop := PolyTM.natLoop_on hEnv hInit hM Polynomial.X (fun p => by
    have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
    have h2 := left_le_encProd_length encUnary (encProd encNat encUCirc) p
    dsimp only [eIn]; simp; omega) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hm : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary (encProd encNat encUCirc) p)
      have hc : (encUCirc p.2.2).length ≤ N :=
        le_trans (right_le_encProd_length encNat encUCirc p.2) (right_le_encProd_length encUnary (encProd encNat encUCirc) p)
      have hi : natBitLen p.2.1 ≤ N :=
        le_trans (natBitLen_le_encNat_length p.2.1)
          (le_trans (left_le_encProd_length encNat encUCirc p.2) (right_le_encProd_length encUnary (encProd encNat encUCirc) p))
      have hnw : natBitLen (uNumWires p.2.2) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.2) (by omega)
      obtain ⟨he, hw⟩ := uExistsBit_enc_le p.1 p.2.1 p.2.2 k
      have hbl_all : natBitLen (uNumWires p.2.2 + 1 + 4 * k + p.2.1 * p.1 + k + 4) ≤ 8 * N + 20 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.2) (p.2.1 * p.1 + (1 + 4 * k + k + 4))
        have h2 := natBitLen_add_le' (p.2.1 * p.1) (1 + 4 * k + k + 4)
        have h3 := natBitLen_mul_le' p.2.1 p.1
        have h4 : natBitLen p.1 ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 p.1; omega
        have h5 : natBitLen (1 + 4 * k + k + 4) ≤ 5 * N + 6 := by
          unfold natBitLen; have := Nat.log_le_self 2 (1 + 4 * k + k + 4); omega
        have hord : uNumWires p.2.2 + 1 + 4 * k + p.2.1 * p.1 + k + 4 =
            uNumWires p.2.2 + (p.2.1 * p.1 + (1 + 4 * k + k + 4)) := by omega
        rw [hord]; omega
      set r := (List.range k).foldl (uExistsBitStep p.1 p.2.1) (uConst p.2.2 false)
      have he_r : (encUCirc r.1).length ≤ N + (1 + 4 * N) * (4 * (8 * N + 20) + 16) + 8 := by
        have hm1 : (1 + 4 * k) * (4 * natBitLen (uNumWires p.2.2 + 1 + 4 * k + p.2.1 * p.1 + k + 4) + 16) ≤
            (1 + 4 * N) * (4 * (8 * N + 20) + 16) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hw_r : (encNat r.2).length ≤ 2 * (8 * N + 20) + 1 := by
        have h1 := encNat_length_le r.2
        have h2 : natBitLen r.2 ≤ natBitLen (uNumWires p.2.2 + 1 + 4 * k + p.2.1 * p.1 + k + 4) := natBitLen_mono' (by omega)
        omega
      have hpair := encProd_length encUCirc encNat r
      have hB : B.eval N = 400 * N ^ 2 + 1200 * N + 1000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]
      rw [hB]
      have hring : (1 + 4 * N) * (4 * (8 * N + 20) + 16) = 128 * N ^ 2 + 416 * N + 96 := by ring
      omega)
  exact hLoop

lemma uAtMostOnePairs_polyTM :
    PolyTM (encProd encUnary (encProd encNat (encProd encNat encUCirc))) (encProd encUCirc encNat)
      (fun p => uAtMostOnePairs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUnary (encProd encNat (encProd encNat encUCirc))
  let eEnv := encProd encNat (encProd encNat encNat)
  let eS := encProd encUCirc encNat
  let eStepIn := encProd eEnv (encProd eS encNat)
  have hStep : PolyTM eStepIn eS (fun t => uAtMostOnePairsStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
    have hLt : PolyTM eStepIn encBool (fun t => decide (t.1.2.2 < t.2.2)) :=
      PolyTM.comp₂ (PolyTM.comp' (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natSucc)
        (PolyTM.snd_of PolyTM.snd) PolyTM.natBle
    -- Linear pipeline for true branch: `(t) -> (t, r1) -> (t, r2) -> r3`
    have hS1 : PolyTM eStepIn (encProd eStepIn eS)
        (fun t => (t, uAnd t.2.1.1 (t.1.2.1 * t.1.1 + t.1.2.2) (t.1.2.1 * t.1.1 + t.2.2))) := by
      have hBase : PolyTM eStepIn encNat (fun t => t.1.2.1 * t.1.1) :=
        PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.fst_of PolyTM.fst) PolyTM.natMul
      have hIdx1 : PolyTM eStepIn encNat (fun t => t.1.2.1 * t.1.1 + t.1.2.2) :=
        PolyTM.comp₂ hBase (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natAdd
      have hIdx2 : PolyTM eStepIn encNat (fun t => t.1.2.1 * t.1.1 + t.2.2) :=
        PolyTM.comp₂ hBase (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd
      exact PolyTM.pair (PolyTM.id eStepIn)
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.pair hIdx1 hIdx2)) uAnd_polyTM)
    have hS2 : PolyTM (encProd eStepIn eS) (encProd eStepIn eS) (fun p => (p.1, uNot p.2.1 p.2.2)) :=
      PolyTM.pair PolyTM.fst (PolyTM.comp' PolyTM.snd uNot_polyTM)
    have hS3 : PolyTM (encProd eStepIn eS) eS (fun p => uAnd p.2.1 p.1.2.1.2 p.2.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM
    have hThen := PolyTM.comp' (PolyTM.comp' hS1 hS2) hS3
    exact PolyTM.of_eq (fun t => by unfold uAtMostOnePairsStep; by_cases h : t.1.2.2 < t.2.2 <;> simp [h])
      (PolyTM.ite hLt hThen (PolyTM.fst_of PolyTM.snd))
  have hEnv : PolyTM eIn eEnv (fun p => (p.1, (p.2.1, p.2.2.1))) :=
    PolyTM.pair (PolyTM.toNat_of PolyTM.fst)
      (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
  have hInit : PolyTM eIn eS (fun p => uConst p.2.2.2 true) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.const eIn encBool true)) uConst_polyTM
  have hM : PolyTM eIn encNat (fun p => p.1) := PolyTM.toNat_of PolyTM.fst
  let B : Polynomial ℕ := Polynomial.C 400 * Polynomial.X ^ 2 + Polynomial.C 1200 * Polynomial.X + Polynomial.C 1000
  exact PolyTM.natLoop_on hEnv hInit hM Polynomial.X (fun p => by
    have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
    have h2 := left_le_encProd_length encUnary (encProd encNat (encProd encNat encUCirc)) p
    dsimp only [eIn]; simp; omega) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hm : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary _ p)
      have hi : natBitLen p.2.1 ≤ N :=
        le_trans (natBitLen_le_encNat_length p.2.1)
          (le_trans (left_le_encProd_length encNat _ p.2) (right_le_encProd_length encUnary _ p))
      have he1 : natBitLen p.2.2.1 ≤ N :=
        le_trans (natBitLen_le_encNat_length p.2.2.1)
          (le_trans (left_le_encProd_length encNat encUCirc p.2.2)
            (le_trans (right_le_encProd_length encNat _ p.2) (right_le_encProd_length encUnary _ p)))
      have hc : (encUCirc p.2.2.2).length ≤ N :=
        le_trans (right_le_encProd_length encNat encUCirc p.2.2)
          (le_trans (right_le_encProd_length encNat _ p.2) (right_le_encProd_length encUnary _ p))
      have hnw : natBitLen (uNumWires p.2.2.2) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.2.2) (by omega)
      obtain ⟨he, hw⟩ := uAtMostOnePairs_enc_le p.1 p.2.1 p.2.2.1 p.2.2.2 k
      have hbl_all : natBitLen (uNumWires p.2.2.2 + 1 + 3 * k + p.2.1 * p.1 + p.2.2.1 + k + 4) ≤ 8 * N + 25 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.2.2) (p.2.1 * p.1 + p.2.2.1 + (1 + 3 * k + k + 4))
        have h2 := natBitLen_add_le' (p.2.1 * p.1) (p.2.2.1 + (1 + 3 * k + k + 4))
        have h3 := natBitLen_add_le' p.2.2.1 (1 + 3 * k + k + 4)
        have h4 := natBitLen_mul_le' p.2.1 p.1
        have h5 : natBitLen p.1 ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 p.1; omega
        have h6 : natBitLen (1 + 3 * k + k + 4) ≤ 4 * N + 6 := by
          unfold natBitLen; have := Nat.log_le_self 2 (1 + 3 * k + k + 4); omega
        have hord : uNumWires p.2.2.2 + 1 + 3 * k + p.2.1 * p.1 + p.2.2.1 + k + 4 =
            uNumWires p.2.2.2 + (p.2.1 * p.1 + (p.2.2.1 + (1 + 3 * k + k + 4))) := by omega
        have hord2 : p.2.1 * p.1 + p.2.2.1 + (1 + 3 * k + k + 4) = p.2.1 * p.1 + (p.2.2.1 + (1 + 3 * k + k + 4)) := by omega
        rw [hord]; rw [hord2] at h1; omega
      set r := (List.range k).foldl (uAtMostOnePairsStep p.1 p.2.1 p.2.2.1) (uConst p.2.2.2 true)
      have he_r : (encUCirc r.1).length ≤ N + (1 + 3 * N) * (4 * (8 * N + 25) + 16) + 8 := by
        have hm1 : (1 + 3 * k) * (4 * natBitLen (uNumWires p.2.2.2 + 1 + 3 * k + p.2.1 * p.1 + p.2.2.1 + k + 4) + 16) ≤
            (1 + 3 * N) * (4 * (8 * N + 25) + 16) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hw_r : (encNat r.2).length ≤ 2 * (8 * N + 25) + 1 := by
        have h1 := encNat_length_le r.2
        have h2 : natBitLen r.2 ≤ natBitLen (uNumWires p.2.2.2 + 1 + 3 * k + p.2.1 * p.1 + p.2.2.1 + k + 4) := natBitLen_mono' (by omega)
        omega
      have hpair := encProd_length encUCirc encNat r
      have hB : B.eval N = 400 * N ^ 2 + 1200 * N + 1000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]; rw [hB]
      have hring : (1 + 3 * N) * (4 * (8 * N + 25) + 16) = 96 * N ^ 2 + 380 * N + 116 := by ring
      omega)

lemma uAtMostOne_polyTM :
    PolyTM (encProd encUnary (encProd encNat encUCirc)) (encProd encUCirc encNat)
      (fun p => uAtMostOne p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUnary (encProd encNat encUCirc)
  let eEnv := encProd encUnary encNat
  let eS := encProd encUCirc encNat
  let eStepIn := encProd eEnv (encProd eS encNat)
  have hStep : PolyTM eStepIn eS (fun t => uAtMostOneStep t.1.1 t.1.2 t.2.1 t.2.2) := by
    have hS1 : PolyTM eStepIn (encProd encNat eS) (fun t => (t.2.1.2, uAtMostOnePairs t.1.1 t.1.2 t.2.2 t.2.1.1)) :=
      PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
          (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))))
          uAtMostOnePairs_polyTM)
    have hS2 : PolyTM (encProd encNat eS) eS (fun q => uAnd q.2.1 q.1 q.2.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM
    exact PolyTM.comp' hS1 hS2
  have hEnv : PolyTM eIn eEnv (fun p => (p.1, p.2.1)) := PolyTM.pair PolyTM.fst (PolyTM.fst_of PolyTM.snd)
  have hInit : PolyTM eIn eS (fun p => uConst p.2.2 true) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.const eIn encBool true)) uConst_polyTM
  have hM : PolyTM eIn encNat (fun p => p.1) := PolyTM.toNat_of PolyTM.fst
  let B : Polynomial ℕ := Polynomial.C 400 * Polynomial.X ^ 3 + Polynomial.C 1200 * Polynomial.X ^ 2 + Polynomial.C 1200 * Polynomial.X + Polynomial.C 1000
  exact PolyTM.natLoop_on hEnv hInit hM Polynomial.X (fun p => by
    have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
    have h2 := left_le_encProd_length encUnary (encProd encNat encUCirc) p
    dsimp only [eIn]; simp; omega) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hm : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary _ p)
      have hc : (encUCirc p.2.2).length ≤ N :=
        le_trans (right_le_encProd_length encNat encUCirc p.2) (right_le_encProd_length encUnary _ p)
      have hi : natBitLen p.2.1 ≤ N :=
        le_trans (natBitLen_le_encNat_length p.2.1)
          (le_trans (left_le_encProd_length encNat encUCirc p.2) (right_le_encProd_length encUnary _ p))
      have hnw : natBitLen (uNumWires p.2.2) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.2) (by omega)
      obtain ⟨he, hw⟩ := uAtMostOne_enc_le p.1 p.2.1 p.2.2 k
      have hbl_all : natBitLen (uNumWires p.2.2 + 1 + k * (3 * p.1 + 2) + p.2.1 * p.1 + k + p.1 + 8) ≤ 8 * N + 30 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.2) (p.2.1 * p.1 + (k * (3 * p.1 + 2) + 1 + k + p.1 + 8))
        have h2 := natBitLen_add_le' (p.2.1 * p.1) (k * (3 * p.1 + 2) + 1 + k + p.1 + 8)
        have h3 := natBitLen_mul_le' p.2.1 p.1
        have h4 : natBitLen p.1 ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 p.1; omega
        have h5 : natBitLen (k * (3 * p.1 + 2) + 1 + k + p.1 + 8) ≤ 5 * N + 15 := by
          have hle : k * (3 * p.1 + 2) + 1 + k + p.1 + 8 ≤ (N + 1) * (3 * N + 10) := by nlinarith
          have ha := natBitLen_mono' hle
          have hb := natBitLen_mul_le' (N + 1) (3 * N + 10)
          have hc' : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
          have hd : natBitLen (3 * N + 10) ≤ 3 * N + 11 := by unfold natBitLen; have := Nat.log_le_self 2 (3 * N + 10); omega
          omega
        have hord : uNumWires p.2.2 + 1 + k * (3 * p.1 + 2) + p.2.1 * p.1 + k + p.1 + 8 =
            uNumWires p.2.2 + (p.2.1 * p.1 + (k * (3 * p.1 + 2) + 1 + k + p.1 + 8)) := by omega
        rw [hord]; omega
      set r := (List.range k).foldl (uAtMostOneStep p.1 p.2.1) (uConst p.2.2 true)
      have he_r : (encUCirc r.1).length ≤ N + (1 + N * (3 * N + 2)) * (4 * (8 * N + 30) + 24) + 8 := by
        have hm1 : (1 + k * (3 * p.1 + 2)) * (4 * natBitLen (uNumWires p.2.2 + 1 + k * (3 * p.1 + 2) + p.2.1 * p.1 + k + p.1 + 8) + 24) ≤
            (1 + N * (3 * N + 2)) * (4 * (8 * N + 30) + 24) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
        omega
      have hw_r : (encNat r.2).length ≤ 2 * (8 * N + 30) + 1 := by
        have h1 := encNat_length_le r.2
        have h2 : natBitLen r.2 ≤ natBitLen (uNumWires p.2.2 + 1 + k * (3 * p.1 + 2) + p.2.1 * p.1 + k + p.1 + 8) := natBitLen_mono' (by omega)
        omega
      have hpair := encProd_length encUCirc encNat r
      have hB : B.eval N = 400 * N ^ 3 + 1200 * N ^ 2 + 1200 * N + 1000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]; rw [hB]
      have hring : (1 + N * (3 * N + 2)) * (4 * (8 * N + 30) + 24) = 96 * N ^ 3 + 496 * N ^ 2 + 320 * N + 144 := by ring
      omega)

lemma uBuildValidSel_polyTM :
    PolyTM (encProd encUnary (encProd encUnary encUCirc)) (encProd encUCirc encNat)
      (fun p => uBuildValidSel p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUnary (encProd encUnary encUCirc)
  let eS := encProd encUCirc encNat
  let eStepIn := encProd encUnary (encProd eS encNat)
  have hStep : PolyTM eStepIn eS (fun t => uBuildValidSelStep t.1 t.2.1 t.2.2) := by
    -- Linear pipeline: `t -> (t, r1) -> ((t.2.1.2, r1.2), r2) -> (t.2.1.2, r3) -> r4`
    have hS1 : PolyTM eStepIn (encProd eStepIn eS) (fun t => (t, uExistsBit t.1 t.2.2 t.2.1.1)) :=
      PolyTM.pair (PolyTM.id eStepIn)
        (PolyTM.comp' (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))) uExistsBit_polyTM)
    have hS2 : PolyTM (encProd eStepIn eS) (encProd (encProd encNat encNat) eS)
        (fun p => ((p.1.2.1.2, p.2.2), uAtMostOne p.1.1 p.1.2.2 p.2.1)) :=
      PolyTM.pair (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
          (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.fst_of PolyTM.snd))) uAtMostOne_polyTM)
    have hS3 : PolyTM (encProd (encProd encNat encNat) eS) (encProd encNat eS)
        (fun p => (p.1.1, uAnd p.2.1 p.1.2 p.2.2)) :=
      PolyTM.pair (PolyTM.fst_of PolyTM.fst)
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM)
    have hS4 : PolyTM (encProd encNat eS) eS (fun p => uAnd p.2.1 p.1 p.2.2) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM
    exact PolyTM.comp' (PolyTM.comp' (PolyTM.comp' hS1 hS2) hS3) hS4
  have hInit : PolyTM eIn eS (fun p => uConst p.2.2 true) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.const eIn encBool true)) uConst_polyTM
  have hN : PolyTM eIn encNat (fun p => p.2.1) := PolyTM.toNat_of (PolyTM.fst_of PolyTM.snd)
  let B : Polynomial ℕ := Polynomial.C 400 * Polynomial.X ^ 4 + Polynomial.C 2000 * Polynomial.X ^ 3 +
    Polynomial.C 4000 * Polynomial.X ^ 2 + Polynomial.C 3000 * Polynomial.X + Polynomial.C 2000
  exact PolyTM.natLoop_on PolyTM.fst hInit hN Polynomial.X (fun p => by
    have h1 : p.2.1 ≤ (encUnary p.2.1).length := by simp [encUnary]
    have h2 : (encUnary p.2.1).length ≤ (eIn p).length :=
      le_trans (left_le_encProd_length encUnary encUCirc p.2) (right_le_encProd_length encUnary _ p)
    simpa only [Polynomial.eval_X] using le_trans h1 h2) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hm : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary _ p)
      have hn : p.2.1 ≤ N :=
        le_trans (by simp [encUnary]) (le_trans (left_le_encProd_length encUnary encUCirc p.2) (right_le_encProd_length encUnary _ p))
      have hc : (encUCirc p.2.2).length ≤ N :=
        le_trans (right_le_encProd_length encUnary encUCirc p.2) (right_le_encProd_length encUnary _ p)
      have hnw : natBitLen (uNumWires p.2.2) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.2) (by omega)
      obtain ⟨he, hw⟩ := uBuildValidSel_enc_le p.1 p.2.2 k
      set S := p.1 * (3 * p.1 + 2) + 4 * p.1 + 4
      have hS_le : S ≤ 3 * N ^ 2 + 6 * N + 4 := by dsimp only [S]; nlinarith
      have hbl_all : natBitLen (uNumWires p.2.2 + 1 + k * S + k * p.1 + 2 * p.1 + 16) ≤ 8 * N + 40 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.2) (1 + k * S + k * p.1 + 2 * p.1 + 16)
        have h2 : 1 + k * S + k * p.1 + 2 * p.1 + 16 ≤ (N + 1) * (3 * N + 6) * (N + 17) := by
          have hks : k * S ≤ N * (3 * N ^ 2 + 6 * N + 4) := Nat.mul_le_mul (by omega) hS_le
          have hring : (N + 1) * (3 * N + 6) * (N + 17) = 3 * N ^ 3 + 60 * N ^ 2 + 159 * N + 102 := by ring
          nlinarith
        have h6 := natBitLen_mono' h2
        have h7 := natBitLen_mul_le' ((N + 1) * (3 * N + 6)) (N + 17)
        have h8 := natBitLen_mul_le' (N + 1) (3 * N + 6)
        have hb : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have hc' : natBitLen (3 * N + 6) ≤ 3 * N + 7 := by unfold natBitLen; have := Nat.log_le_self 2 (3 * N + 6); omega
        have hd : natBitLen (N + 17) ≤ N + 18 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 17); omega
        have hord : uNumWires p.2.2 + 1 + k * S + k * p.1 + 2 * p.1 + 16 =
            uNumWires p.2.2 + (1 + k * S + k * p.1 + 2 * p.1 + 16) := by omega
        rw [hord]; omega
      set r := (List.range k).foldl (uBuildValidSelStep p.1) (uConst p.2.2 true)
      have he_r : (encUCirc r.1).length ≤ N + (1 + N * (3 * N ^ 2 + 6 * N + 4)) * (4 * (8 * N + 40) + 32) + 8 := by
        have hm1 : (1 + k * S) * (4 * natBitLen (uNumWires p.2.2 + 1 + k * S + k * p.1 + 2 * p.1 + 16) + 32) ≤
            (1 + N * (3 * N ^ 2 + 6 * N + 4)) * (4 * (8 * N + 40) + 32) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
        omega
      have hw_r : (encNat r.2).length ≤ 2 * (8 * N + 40) + 1 := by
        have h1 := encNat_length_le r.2
        have h2 : natBitLen r.2 ≤ natBitLen (uNumWires p.2.2 + 1 + k * S + k * p.1 + 2 * p.1 + 16) := natBitLen_mono' (by omega)
        omega
      have hpair := encProd_length encUCirc encNat r
      have hB : B.eval N = 400 * N ^ 4 + 2000 * N ^ 3 + 4000 * N ^ 2 + 3000 * N + 2000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]; rw [hB]
      have hring : (1 + N * (3 * N ^ 2 + 6 * N + 4)) * (4 * (8 * N + 40) + 32) =
          96 * N ^ 4 + 768 * N ^ 3 + 1280 * N ^ 2 + 800 * N + 192 := by ring
      omega)

/-! #### Projection lemmas `uCircOfCB_mk*_cb` / `_wire(s)` for 1-line `simp only` compilation proofs -/

lemma uCircOfCB_mkConst_cb {n} (cb : CircuitBuilder n) (b : Bool) :
    uCircOfCB (cb.mkConst b).cb' = (uConst (uCircOfCB cb) b).1 := (congrArg Prod.fst (uCircOfCB_mkConst cb b)).symm
lemma uCircOfCB_mkConst_wire {n} (cb : CircuitBuilder n) (b : Bool) :
    (cb.mkConst b).wire = (uConst (uCircOfCB cb) b).2 := (congrArg Prod.snd (uCircOfCB_mkConst cb b)).symm
lemma uCircOfCB_mkNot_cb {n} (cb : CircuitBuilder n) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin n → Bool) → Bool} (hspec : ∀ w, cb.eval w s hs = spec w) :
    uCircOfCB (cb.mkNot s hs hspec).cb' = (uNot (uCircOfCB cb) s).1 := (congrArg Prod.fst (uCircOfCB_mkNot cb s hs hspec)).symm
lemma uCircOfCB_mkNot_wire {n} (cb : CircuitBuilder n) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin n → Bool) → Bool} (hspec : ∀ w, cb.eval w s hs = spec w) :
    (cb.mkNot s hs hspec).wire = (uNot (uCircOfCB cb) s).2 := (congrArg Prod.snd (uCircOfCB_mkNot cb s hs hspec)).symm
lemma uCircOfCB_mkAnd_cb {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    uCircOfCB (cb.mkAnd s₁ s₂ h₁ h₂ hc₁ hc₂).cb' = (uAnd (uCircOfCB cb) s₁ s₂).1 := (congrArg Prod.fst (uCircOfCB_mkAnd cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkAnd_wire {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    (cb.mkAnd s₁ s₂ h₁ h₂ hc₁ hc₂).wire = (uAnd (uCircOfCB cb) s₁ s₂).2 := (congrArg Prod.snd (uCircOfCB_mkAnd cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkOr_cb {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    uCircOfCB (cb.mkOr s₁ s₂ h₁ h₂ hc₁ hc₂).cb' = (uOr (uCircOfCB cb) s₁ s₂).1 := (congrArg Prod.fst (uCircOfCB_mkOr cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkOr_wire {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    (cb.mkOr s₁ s₂ h₁ h₂ hc₁ hc₂).wire = (uOr (uCircOfCB cb) s₁ s₂).2 := (congrArg Prod.snd (uCircOfCB_mkOr cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkXor_cb {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    uCircOfCB (cb.mkXor s₁ s₂ h₁ h₂ hc₁ hc₂).cb' = (cbUXor (uCircOfCB cb) s₁ s₂).1 := (congrArg Prod.fst (uCircOfCB_mkXor cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkXor_wire {n} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (h₁ h₂)
    {sp₁ sp₂ : (Fin n → Bool) → Bool} (hc₁ : ∀ w, cb.eval w s₁ h₁ = sp₁ w) (hc₂ : ∀ w, cb.eval w s₂ h₂ = sp₂ w) :
    (cb.mkXor s₁ s₂ h₁ h₂ hc₁ hc₂).wire = (cbUXor (uCircOfCB cb) s₁ s₂).2 := (congrArg Prod.snd (uCircOfCB_mkXor cb s₁ s₂ h₁ h₂ hc₁ hc₂)).symm
lemma uCircOfCB_mkConstVec_cb {n} (cb : CircuitBuilder n) (W v : ℕ) :
    uCircOfCB (cb.mkConstVec W v).cb' = (uConstNat (uCircOfCB cb) W v).1 := (congrArg Prod.fst (uCircOfCB_mkConstVec cb W v)).symm
lemma uCircOfCB_mkConstVec_wires {n} (cb : CircuitBuilder n) (W v : ℕ) :
    List.ofFn (cb.mkConstVec W v).wires = (uConstNat (uCircOfCB cb) W v).2 := (congrArg Prod.snd (uCircOfCB_mkConstVec cb W v)).symm
lemma uCircOfCB_mkMuxVec_cb {n} (cb : CircuitBuilder n) (W c : ℕ) (hc)
    {sc : (Fin n → Bool) → Bool} (hcorc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    uCircOfCB (cb.mkMuxVec W c hc hcorc a b ha hb hcora hcorb).cb' = (uMuxVec (uCircOfCB cb) c (List.ofFn a) (List.ofFn b)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkMuxVec cb W c hc hcorc a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkMuxVec_wires {n} (cb : CircuitBuilder n) (W c : ℕ) (hc)
    {sc : (Fin n → Bool) → Bool} (hcorc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    List.ofFn (cb.mkMuxVec W c hc hcorc a b ha hb hcora hcorb).wires = (uMuxVec (uCircOfCB cb) c (List.ofFn a) (List.ofFn b)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkMuxVec cb W c hc hcorc a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkAddVec_cb {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    uCircOfCB (cb.mkAddVec W a b ha hb hcora hcorb).cb' = (cbUAddVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkAddVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkAddVec_wires {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    List.ofFn (cb.mkAddVec W a b ha hb hcora hcorb).wires = (cbUAddVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkAddVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkEqVec_cb {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    uCircOfCB (cb.mkEqVec W a b ha hb hcora hcorb).cb' = (cbUEqVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkEqVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkEqVec_wire {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkEqVec W a b ha hb hcora hcorb).wire = (cbUEqVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkEqVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkMulVec_cb {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    uCircOfCB (cb.mkMulVec W a b ha hb hcora hcorb).cb' = (cbUMulVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkMulVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkMulVec_wires {n} (cb : CircuitBuilder n) (W : ℕ) (a b : Fin W → ℕ) (ha hb) {sa sb : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hcorb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    List.ofFn (cb.mkMulVec W a b ha hb hcora hcorb).wires = (cbUMulVec (uCircOfCB cb) (List.ofFn a) (List.ofFn b)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkMulVec cb W a b ha hb hcora hcorb)).symm
lemma uCircOfCB_mkSqrtVec_cb {n} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) (ha) {sa : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hlt : ∀ w, sa w < 2 ^ W) :
    uCircOfCB (cb.mkSqrtVec W a ha hcora hlt).cb' = (cbUSqrtVec (uCircOfCB cb) (List.ofFn a)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkSqrtVec cb W a ha hcora hlt)).symm
lemma uCircOfCB_mkSqrtVec_wires {n} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) (ha) {sa : (Fin n → Bool) → ℕ}
    (hcora : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hlt : ∀ w, sa w < 2 ^ W) :
    List.ofFn (cb.mkSqrtVec W a ha hcora hlt).wires = (cbUSqrtVec (uCircOfCB cb) (List.ofFn a)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkSqrtVec cb W a ha hcora hlt)).symm
lemma uCircOfCB_mkNegTwosVec_cb {n} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) (ha) :
    uCircOfCB (mkNegTwosVec cb W a ha).cb' = (cbUNegTwosVec (uCircOfCB cb) (List.ofFn a)).1 :=
  (congrArg Prod.fst (uCircOfCB_mkNegTwosVec cb W a ha)).symm
lemma uCircOfCB_mkNegTwosVec_wires {n} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) (ha) :
    List.ofFn (mkNegTwosVec cb W a ha).wires = (cbUNegTwosVec (uCircOfCB cb) (List.ofFn a)).2 :=
  (congrArg Prod.snd (uCircOfCB_mkNegTwosVec cb W a ha)).symm
lemma uCircOfCB_mkInput_cb {n} (cb : CircuitBuilder n) (i : Fin n) :
    (cb.mkInput i).cb' = cb := rfl
lemma uCircOfCB_mkInput_wire {n} (cb : CircuitBuilder n) (i : Fin n) :
    (cb.mkInput i).wire = i.1 := rfl

-- Exact equivalence `uCircOfCB_buildValidSel`
lemma uCircOfCB_buildValidSel (X : PLLETRInstance) (cb : CircuitBuilder (witnessLen X)) :
    uBuildValidSel X.m X.n (uCircOfCB cb) =
      (uCircOfCB (buildValidSel X cb).cb', (buildValidSel X cb).wire) := by
  have hEx : ∀ (i : Fin X.n) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (List.range k).foldl (uExistsBitStep X.m i.1) (uConst (uCircOfCB c) false) =
        (uCircOfCB (buildValidSel.existsBit X i k hk c).cb', (buildValidSel.existsBit X i k hk c).wire) := by
    intro i k
    induction k with
    | zero =>
      intro _ c; simp only [List.range_zero, List.foldl_nil]
      rw [buildValidSel.existsBit.eq_1]; exact uCircOfCB_mkConst c false
    | succ k ih =>
      intro hk c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) c]
      rw [buildValidSel.existsBit.eq_2]; dsimp only [uExistsBitStep]
      simp only [uCircOfCB_mkInput_cb, uCircOfCB_mkInput_wire, uCircOfCB_mkOr_cb, uCircOfCB_mkOr_wire]
  have hPairs : ∀ (i : Fin X.n) (e₁ : Fin X.m) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (List.range k).foldl (uAtMostOnePairsStep X.m i.1 e₁.1) (uConst (uCircOfCB c) true) =
        (uCircOfCB (buildValidSel.atMostOnePairs X i e₁ k hk c).cb', (buildValidSel.atMostOnePairs X i e₁ k hk c).wire) := by
    intro i e₁ k
    induction k with
    | zero =>
      intro _ c; simp only [List.range_zero, List.foldl_nil]
      rw [buildValidSel.atMostOnePairs.eq_1]; exact uCircOfCB_mkConst c true
    | succ k ih =>
      intro hk c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) c]
      rw [buildValidSel.atMostOnePairs.eq_2]; dsimp only [uAtMostOnePairsStep]
      split_ifs
      · simp only [uCircOfCB_mkInput_cb, uCircOfCB_mkInput_wire, uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire,
          uCircOfCB_mkNot_cb, uCircOfCB_mkNot_wire]
      · rfl
  have hAMO : ∀ (i : Fin X.n) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (List.range k).foldl (uAtMostOneStep X.m i.1) (uConst (uCircOfCB c) true) =
        (uCircOfCB (buildValidSel.atMostOne X i k hk c).cb', (buildValidSel.atMostOne X i k hk c).wire) := by
    intro i k
    induction k with
    | zero =>
      intro _ c; simp only [List.range_zero, List.foldl_nil]
      rw [buildValidSel.atMostOne.eq_1]; exact uCircOfCB_mkConst c true
    | succ k ih =>
      intro hk c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) c]
      rw [buildValidSel.atMostOne.eq_2]; dsimp only [uAtMostOneStep, uAtMostOnePairs]
      rw [hPairs i ⟨k, hk⟩ X.m le_rfl _]
      simp only [uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire]
  have hAll : ∀ (k : ℕ) (hk : k ≤ X.n) (c : CircuitBuilder (witnessLen X)),
      (List.range k).foldl (uBuildValidSelStep X.m) (uConst (uCircOfCB c) true) =
        (uCircOfCB (buildValidSel.allVars X k hk c).cb', (buildValidSel.allVars X k hk c).wire) := by
    intro k
    induction k with
    | zero =>
      intro _ c; simp only [List.range_zero, List.foldl_nil]
      rw [buildValidSel.allVars.eq_1]; exact uCircOfCB_mkConst c true
    | succ k ih =>
      intro hk c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) c]
      rw [buildValidSel.allVars.eq_2]; dsimp only [uBuildValidSelStep, uExistsBit, uAtMostOne]
      rw [hEx ⟨k, hk⟩ X.m le_rfl _, hAMO ⟨k, hk⟩ X.m le_rfl _]
      simp only [uCircOfCB_mkAnd_cb, uCircOfCB_mkAnd_wire]
  exact hAll X.n le_rfl cb

/-! ### 2C.2 Universal Encoding-Growth Helper & `uBuildRadicand` -/

lemma uCirc_enc_step_add {e0 e1 e2 G1 G2 B1 B2 C1 C2 : ℕ}
    (h1 : e1 ≤ e0 + G1 * (4 * B1 + C1))
    (h2 : e2 ≤ e1 + G2 * (4 * B2 + C2))
    {B C : ℕ} (hB1 : B1 ≤ B) (hB2 : B2 ≤ B) (hC1 : C1 ≤ C) (hC2 : C2 ≤ C) :
    e2 ≤ e0 + (G1 + G2) * (4 * B + C) := by
  have hm1 := Nat.mul_le_mul_left G1 (show 4 * B1 + C1 ≤ 4 * B + C by omega)
  have hm2 := Nat.mul_le_mul_left G2 (show 4 * B2 + C2 ≤ 4 * B + C by omega)
  have hring : (G1 + G2) * (4 * B + C) = G1 * (4 * B + C) + G2 * (4 * B + C) := by ring
  linarith only [h1, h2, hm1, hm2, hring]

lemma cbUMulVec_enc_le' (c : UCirc) (a b : List ℕ) :
    let W := a.length
    let r := cbUMulVec c a b
    let G := W + W * (28 * W + 2)
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) :=
  cbUMulVec_enc_le c a b a.length le_rfl

def uBuildRadicandStep (W : ℕ) (ds aw : List ℕ) (st : UCirc × List ℕ) (r : ℕ) : UCirc × List ℕ :=
  let r1 := uConstNat st.1 W (ds.getD r 0)
  let r2 := cbUMulVec r1.1 st.2 r1.2
  uMuxVec r2.1 (aw.getD r 0) r2.2 st.2

def uBuildRadicand (W : ℕ) (ds : List ℕ) (c : UCirc) (aw : List ℕ) : UCirc × List ℕ :=
  (List.range ds.length).foldl (uBuildRadicandStep W ds aw) (uConstNat c W 1)

lemma uBuildRadicand_enc_le (W : ℕ) (ds aw : List ℕ) (c : UCirc) (k : ℕ) :
    let r := (List.range k).foldl (uBuildRadicandStep W ds aw) (uConstNat c W 1)
    let G := W + k * (28 * W ^ 2 + 11 * W)
    r.1.1 = c.1 ∧ r.1.2.1 = c.2.1 + G ∧ r.2.length = W ∧
    (∀ w ∈ r.2, w < uNumWires c + G) ∧
    (encUCirc r.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction k with
  | zero =>
    obtain ⟨h1a, h1b, h1l, h1m, h1e⟩ := uConstNat_enc_le c W 1
    refine ⟨h1a, by simpa using h1b, h1l, by simpa using h1m, ?_⟩
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    have hm := Nat.mul_le_mul_left W (show 12 ≤ 4 * natBitLen (uNumWires c + W) + 14 by omega)
    omega
  | succ k ih =>
    rcases ih with ⟨ha, hb, hl, hm, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (uBuildRadicandStep W ds aw) (uConstNat c W 1)
    set G0 := W + k * (28 * W ^ 2 + 11 * W)
    set Gstep := 28 * W ^ 2 + 11 * W
    set G1 := W + (k + 1) * (28 * W ^ 2 + 11 * W)
    have hG1 : G1 = G0 + Gstep := by dsimp only [G1, G0, Gstep]; ring
    dsimp only [uBuildRadicandStep]
    set r1 := uConstNat prev.1 W (ds.getD k 0)
    set r2 := cbUMulVec r1.1 prev.2 r1.2
    set r3 := uMuxVec r2.1 (aw.getD k 0) r2.2 prev.2
    obtain ⟨h1a, h1b, h1l, _, h1e⟩ := uConstNat_enc_le prev.1 W (ds.getD k 0)
    obtain ⟨h2a, h2b, h2l, _, h2e⟩ := cbUMulVec_enc_le' r1.1 prev.2 r1.2
    obtain ⟨h3a, h3b, h3l, h3m, h3e⟩ := uMuxVec_enc_le r2.1 (aw.getD k 0) r2.2 prev.2
    change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change (encUCirc r1.1).length ≤ _ at h1e
    change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change (encUCirc r2.1).length ≤ _ at h2e
    change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change r3.2.length = _ at h3l; change ∀ w ∈ r3.2, _ at h3m; change (encUCirc r3.1).length ≤ _ at h3e
    rw [hl] at h2b h2l h2e
    rw [h2l] at h3b h3l h3m h3e
    have hnw_p : uNumWires prev.1 = uNumWires c + G0 := by unfold uNumWires; omega
    have hnw_1 : uNumWires r1.1 = uNumWires c + G0 + W := by unfold uNumWires; omega
    have hnw_2 : uNumWires r2.1 = uNumWires c + G0 + W + (W + W * (28 * W + 2)) := by unfold uNumWires; omega
    have hstep_eq : W + (W + W * (28 * W + 2)) + 7 * W = Gstep := by dsimp only [Gstep]; ring
    refine ⟨by omega, by omega, h3l, fun w hw => by have := h3m w hw; omega, ?_⟩
    set B := natBitLen (uNumWires c + G1)
    have h1e' : (encUCirc r1.1).length ≤ (encUCirc prev.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + (7 * W) * (4 * natBitLen (uNumWires r2.1 + 7 * W) + 14) := by
      have hring : W * (28 * natBitLen (uNumWires r2.1 + 7 * W) + 98) = (7 * W) * (4 * natBitLen (uNumWires r2.1 + 7 * W) + 14) := by ring
      linarith only [h3e, hring]
    have hstep1 := uCirc_enc_step_add he h1e' (B := B) (C := 14) (natBitLen_mono' (by omega)) le_rfl le_rfl le_rfl
    have hstep2 := uCirc_enc_step_add hstep1 h2e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have hstep3 := uCirc_enc_step_add hstep2 h3e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have hsum : G0 + W + (W + W * (28 * W + 2)) + 7 * W = G1 := by omega
    rw [hsum] at hstep3; exact hstep3

lemma uBuildRadicand_polyTM :
    PolyTM (encProd encUnary (encProd (encList encNat) (encProd encUCirc (encList encNat))))
      (encProd encUCirc (encList encNat))
      (fun p => uBuildRadicand p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let eIn := encProd encUnary (encProd (encList encNat) (encProd encUCirc (encList encNat)))
  let eEnv := encProd encUnary (encProd (encList encNat) (encList encNat))
  let eS := encProd encUCirc (encList encNat)
  let eStepIn := encProd eEnv (encProd eS encNat)
  have hStep : PolyTM eStepIn eS (fun t => uBuildRadicandStep t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
    -- Linear pipeline: `t -> (t, r1) -> (t, r2) -> r3`
    have hS1 : PolyTM eStepIn (encProd eStepIn eS)
        (fun t => (t, uConstNat t.2.1.1 t.1.1 (t.1.2.1.getD t.2.2 0))) := by
      have hD : PolyTM eStepIn encNat (fun t => t.1.2.1.getD t.2.2 0) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))
          (PolyTM.listGetD splitEncNat 0)
      exact PolyTM.pair (PolyTM.id eStepIn)
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.pair (PolyTM.fst_of PolyTM.fst) hD)) uConstNat_polyTM)
    have hS2 : PolyTM (encProd eStepIn eS) (encProd eStepIn eS)
        (fun p => (p.1, cbUMulVec p.2.1 p.1.2.1.2 p.2.2)) :=
      PolyTM.pair PolyTM.fst
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
          (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.snd_of PolyTM.snd))) cbUMulVec_polyTM)
    have hS3 : PolyTM (encProd eStepIn eS) eS
        (fun p => uMuxVec p.2.1 (p.1.1.2.2.getD p.1.2.2 0) p.2.2 p.1.2.1.2) := by
      have hAw : PolyTM (encProd eStepIn eS) encNat (fun p => p.1.1.2.2.getD p.1.2.2 0) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))) (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
          (PolyTM.listGetD splitEncNat 0)
      exact PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair hAw (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)))))) uMuxVec_polyTM
    exact PolyTM.comp' (PolyTM.comp' hS1 hS2) hS3
  have hEnv : PolyTM eIn eEnv (fun p => (p.1, (p.2.1, p.2.2.2))) :=
    PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))
  have hInit : PolyTM eIn eS (fun p => uConstNat p.2.2.1 p.1 1) :=
    PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)) (PolyTM.pair PolyTM.fst (PolyTM.const eIn encNat 1))) uConstNat_polyTM
  have hLen : PolyTM eIn encNat (fun p => p.2.1.length) :=
    PolyTM.comp' (PolyTM.fst_of PolyTM.snd) (PolyTM.listLen splitEncNat)
  let B : Polynomial ℕ := Polynomial.C 4000 * Polynomial.X ^ 4 + Polynomial.C 8000 * Polynomial.X ^ 3 +
    Polynomial.C 4000 * Polynomial.X ^ 2 + Polynomial.C 4000 * Polynomial.X + Polynomial.C 4000
  exact PolyTM.natLoop_on hEnv hInit hLen Polynomial.X (fun p => by
    have h1 := encList_length_ge encNat p.2.1
    have h2 : (encList encNat p.2.1).length ≤ (eIn p).length :=
      le_trans (left_le_encProd_length (encList encNat) _ p.2) (right_le_encProd_length encUnary _ p)
    simpa only [Polynomial.eval_X] using le_trans (le_of_lt h1) h2) hStep B (fun p k hk => by
      set N := (eIn p).length
      have hW : p.1 ≤ N := le_trans (by simp [encUnary]) (left_le_encProd_length encUnary _ p)
      have hds : p.2.1.length ≤ N :=
        le_trans (le_of_lt (encList_length_ge encNat p.2.1))
          (le_trans (left_le_encProd_length (encList encNat) _ p.2) (right_le_encProd_length encUnary _ p))
      have hc : (encUCirc p.2.2.1).length ≤ N :=
        le_trans (left_le_encProd_length encUCirc _ p.2.2)
          (le_trans (right_le_encProd_length (encList encNat) _ p.2) (right_le_encProd_length encUnary _ p))
      have hnw : natBitLen (uNumWires p.2.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.2.1) (by omega)
      set r := (List.range k).foldl (uBuildRadicandStep p.1 p.2.1 p.2.2.2) (uConstNat p.2.2.1 p.1 1)
      obtain ⟨_, _, hl, hm, he⟩ := uBuildRadicand_enc_le p.1 p.2.1 p.2.2.2 p.2.2.1 k
      set G := p.1 + k * (28 * p.1 ^ 2 + 11 * p.1)
      have hG_le : G ≤ 28 * N ^ 3 + 11 * N ^ 2 + N := by
        have h1 : 28 * p.1 ^ 2 + 11 * p.1 ≤ 28 * N ^ 2 + 11 * N := by nlinarith
        have h2 : k * (28 * p.1 ^ 2 + 11 * p.1) ≤ N * (28 * N ^ 2 + 11 * N) := Nat.mul_le_mul (by omega) h1
        dsimp only [G]; nlinarith
      have hblG : natBitLen (uNumWires p.2.2.1 + G) ≤ 10 * N + 20 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.2.1) G
        have h2 : G ≤ (N + 1) * (N + 1) * (28 * N + 12) := by
          have hring : (N + 1) * (N + 1) * (28 * N + 12) = 28 * N ^ 3 + 68 * N ^ 2 + 52 * N + 12 := by ring
          omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) (28 * N + 12)
        have h5 := natBitLen_mul_le' (N + 1) (N + 1)
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h28 : 28 * N + 12 ≤ 28 * (N + 1) := by omega
        have h28b := le_trans (natBitLen_mono' h28) (natBitLen_mul_le' 28 (N + 1))
        have h28c : natBitLen 28 = 5 := by unfold natBitLen; norm_num
        omega
      have he_r : (encUCirc r.1).length ≤ N + (28 * N ^ 3 + 11 * N ^ 2 + N) * (4 * (10 * N + 20) + 14) := by
        have hm1 : G * (4 * natBitLen (uNumWires p.2.2.1 + G) + 14) ≤ (28 * N ^ 3 + 11 * N ^ 2 + N) * (4 * (10 * N + 20) + 14) :=
          Nat.mul_le_mul hG_le (by omega)
        change (encUCirc r.1).length ≤ _ at he
        omega
      have hl_r : (encList encNat r.2).length ≤ N * (2 * (10 * N + 20) + 2) + 1 := by
        have h1 := encList_length_le_of_forall encNat r.2 (2 * (10 * N + 20) + 1) (fun w hw => by
          have := encNat_length_le w
          have := natBitLen_mono' (le_of_lt (hm w hw))
          omega)
        have hrl : r.2.length = p.1 := hl
        have hm1 := Nat.mul_le_mul (show r.2.length ≤ N by omega) (le_refl (2 * (10 * N + 20) + 2))
        linarith only [h1, hm1]
      have hpair := encProd_length encUCirc (encList encNat) r
      have hB : B.eval N = 4000 * N ^ 4 + 8000 * N ^ 3 + 4000 * N ^ 2 + 4000 * N + 4000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]; rw [hB]
      have hring1 : (28 * N ^ 3 + 11 * N ^ 2 + N) * (4 * (10 * N + 20) + 14) =
          1120 * N ^ 4 + 3072 * N ^ 3 + 1074 * N ^ 2 + 94 * N := by ring
      have hring2 : N * (2 * (10 * N + 20) + 2) = 20 * N ^ 2 + 42 * N := by ring
      omega)

lemma uCircOfCB_buildRadicand (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n)
    (aw : Fin X.m → ℕ) (haw : ∀ e, aw e < cb.numWires)
    (hcorA : ∀ w, validSelSpec X w = true → ∀ e, cb.eval w (aw e) (haw e) = monAlphaW X hm mon w e) :
    uBuildRadicand W ((List.ofFn X.pairs).map IntVec2.normSq) (uCircOfCB cb) (List.ofFn aw) =
      (uCircOfCB (buildRadicand X hm W cb mon aw haw hcorA).1.1,
       List.ofFn (buildRadicand X hm W cb mon aw haw hcorA).1.2) := by
  set ds := (List.ofFn X.pairs).map IntVec2.normSq
  have hdsLen : ds.length = X.m := by simp [ds]
  have hdsGet : ∀ (r : ℕ) (hr : r < X.m), ds.getD r 0 = (X.pairs ⟨r, hr⟩).normSq := by
    intro r hr; simp [ds, List.getD_eq_getElem?_getD, hr]
  have hawGet : ∀ (r : ℕ) (hr : r < X.m), (List.ofFn aw).getD r 0 = aw ⟨r, hr⟩ := by
    intro r hr; simp [List.getD_eq_getElem?_getD, hr]
  have hGo : ∀ (k : ℕ) (hk : k ≤ X.m),
      (List.range k).foldl (uBuildRadicandStep W ds (List.ofFn aw)) (uConstNat (uCircOfCB cb) W 1) =
        (uCircOfCB (buildRadicand.go X hm W cb mon aw haw hcorA k hk).1.1,
         List.ofFn (buildRadicand.go X hm W cb mon aw haw hcorA k hk).1.2) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [List.range_zero, List.foldl_nil]
      unfold buildRadicand.go; exact uCircOfCB_mkConstVec cb W 1
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      rw [buildRadicand.go.eq_2]; dsimp only [uBuildRadicandStep]
      rw [hdsGet k hk, hawGet k hk]
      rcases buildRadicand.go X hm W cb mon aw haw hcorA k (by omega) with ⟨⟨cb1, wp⟩, ext1, ltp, corp⟩
      dsimp only []
      simp only [uCircOfCB_mkConstVec_cb, uCircOfCB_mkConstVec_wires,
        uCircOfCB_mkMulVec_cb, uCircOfCB_mkMulVec_wires,
        uCircOfCB_mkMuxVec_cb, uCircOfCB_mkMuxVec_wires]
  unfold uBuildRadicand buildRadicand; dsimp only []
  rw [hdsLen]
  have hFinal := hGo X.m le_rfl
  rcases hEq : buildRadicand.go X hm W cb mon aw haw hcorA X.m le_rfl with ⟨⟨cbF, wF⟩, extF, ltF, corF⟩
  rw [hEq] at hFinal
  exact hFinal

/-! ### 2C.3 `uBuildMonomial` -/

def uApplyVarStep (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) (r : ℕ) :
    UCirc × List ℕ × List ℕ :=
  let d := ds.getD r 0
  let selIdx := k * m + r
  let r1 := uConstNat st.1 W (d ^ (ν / 2))
  let r2 := cbUMulVec r1.1 st.2.1 r1.2
  let r3 := uConstNat r2.1 W d
  let r4 := cbUMulVec r3.1 r2.2 r3.2
  let r5 := uConst r4.1 (ν % 2 == 1)
  let r6 := uAnd r5.1 r5.2 (st.2.2.getD r 0)
  let r7 := uMuxVec r6.1 r6.2 r4.2 r2.2
  let r8 := uMuxVec r7.1 selIdx r7.2 st.2.1
  let r9 := uAnd r8.1 selIdx r5.2
  let r10 := cbUXor r9.1 (st.2.2.getD r 0) r9.2
  (r10.1, r8.2, st.2.2.set r r10.2)

def uApplyVar (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) :
    UCirc × List ℕ × List ℕ :=
  (List.range m).foldl (uApplyVarStep m W k ν ds) st

def uLoopVarsStep (m n W : ℕ) (ds exps : List ℕ) (st : UCirc × List ℕ × List ℕ) (k : ℕ) :
    UCirc × List ℕ × List ℕ :=
  let ν := exps.getD k 0
  let sgnIdx := n * m + k
  let r1 := cbUNegTwosVec st.1 st.2.1
  let r2 := uConst r1.1 (ν % 2 == 1)
  let r3 := uNot r2.1 sgnIdx
  let r4 := uAnd r3.1 r2.2 r3.2
  let r5 := uMuxVec r4.1 r4.2 r1.2 st.2.1
  uApplyVar m W k ν ds (r5.1, r5.2, st.2.2)

def uLoopVars (m n W : ℕ) (ds : List ℕ) (c : UCirc) (mon : UMon) :
    UCirc × List ℕ × List ℕ :=
  let r0 := uConstNat c W (intToTwosNat W mon.1)
  let rf := uConst r0.1 false
  (List.range n).foldl (uLoopVarsStep m n W ds mon.2) (rf.1, r0.2, List.replicate m rf.2)

def uBuildMonomial (m n W : ℕ) (ds : List ℕ) (c : UCirc) (mon : UMon) :
    UCirc × List ℕ × List ℕ × List ℕ :=
  let lv := uLoopVars m n W ds c mon
  let rad := uBuildRadicand W ds lv.1 lv.2.2
  (rad.1, lv.2.1, lv.2.2, rad.2)

set_option maxHeartbeats 800000 in
lemma uApplyVarStep_enc_le (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) (r : ℕ)
    (hcw : st.2.1.length = W) (hawM : ∀ w ∈ st.2.2, w < uNumWires st.1) :
    let res := uApplyVarStep m W k ν ds st r
    let G := 56 * W ^ 2 + 22 * W + 10
    res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + G ∧
    res.2.1.length = W ∧ res.2.2.length = st.2.2.length ∧
    (∀ w ∈ res.2.1, w < uNumWires st.1 + G) ∧
    (∀ w ∈ res.2.2, w < uNumWires st.1 + G) ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  unfold uApplyVarStep; dsimp only
  set d := ds.getD r 0
  set selIdx := k * m + r
  set r1 := uConstNat st.1 W (d ^ (ν / 2))
  set r2 := cbUMulVec r1.1 st.2.1 r1.2
  set r3 := uConstNat r2.1 W d
  set r4 := cbUMulVec r3.1 r2.2 r3.2
  set r5 := uConst r4.1 (ν % 2 == 1)
  set r6 := uAnd r5.1 r5.2 (st.2.2.getD r 0)
  set r7 := uMuxVec r6.1 r6.2 r4.2 r2.2
  set r8 := uMuxVec r7.1 selIdx r7.2 st.2.1
  set r9 := uAnd r8.1 selIdx r5.2
  set r10 := cbUXor r9.1 (st.2.2.getD r 0) r9.2
  obtain ⟨h1a, h1b, h1l, _, h1e⟩ := uConstNat_enc_le st.1 W (d ^ (ν / 2))
  obtain ⟨h2a, h2b, h2l, _, h2e⟩ := cbUMulVec_enc_le' r1.1 st.2.1 r1.2
  obtain ⟨h3a, h3b, h3l, _, h3e⟩ := uConstNat_enc_le r2.1 W d
  obtain ⟨h4a, h4b, h4l, _, h4e⟩ := cbUMulVec_enc_le' r3.1 r2.2 r3.2
  obtain ⟨h5a, h5b, _, h5e⟩ := uConst_enc_le r4.1 (ν % 2 == 1)
  obtain ⟨h6a, h6b, _, h6e⟩ := uAnd_enc_le r5.1 r5.2 (st.2.2.getD r 0)
  obtain ⟨h7a, h7b, h7l, _, h7e⟩ := uMuxVec_enc_le r6.1 r6.2 r4.2 r2.2
  obtain ⟨h8a, h8b, h8l, h8m, h8e⟩ := uMuxVec_enc_le r7.1 selIdx r7.2 st.2.1
  obtain ⟨h9a, h9b, _, h9e⟩ := uAnd_enc_le r8.1 selIdx r5.2
  obtain ⟨h10a, h10b, h10w, h10e⟩ := cbUXor_enc_le r9.1 (st.2.2.getD r 0) r9.2
  change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change (encUCirc r1.1).length ≤ _ at h1e
  change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change (encUCirc r2.1).length ≤ _ at h2e
  change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change (encUCirc r3.1).length ≤ _ at h3e
  change r4.1.1 = _ at h4a; change r4.1.2.1 = _ at h4b; change r4.2.length = _ at h4l; change (encUCirc r4.1).length ≤ _ at h4e
  change r5.1.1 = _ at h5a; change r5.1.2.1 = _ at h5b; change (encUCirc r5.1).length ≤ _ at h5e
  change r6.1.1 = _ at h6a; change r6.1.2.1 = _ at h6b; change (encUCirc r6.1).length ≤ _ at h6e
  change r7.1.1 = _ at h7a; change r7.1.2.1 = _ at h7b; change r7.2.length = _ at h7l; change (encUCirc r7.1).length ≤ _ at h7e
  change r8.1.1 = _ at h8a; change r8.1.2.1 = _ at h8b; change r8.2.length = _ at h8l; change ∀ w ∈ r8.2, _ at h8m; change (encUCirc r8.1).length ≤ _ at h8e
  change r9.1.1 = _ at h9a; change r9.1.2.1 = _ at h9b; change (encUCirc r9.1).length ≤ _ at h9e
  change r10.1.1 = _ at h10a; change r10.1.2.1 = _ at h10b; change r10.2 = _ at h10w; change (encUCirc r10.1).length ≤ _ at h10e
  clear_value r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  rw [hcw] at h2b h2l h2e
  rw [h2l] at h4b h4l h4e
  rw [h4l] at h7b h7l h7e
  rw [h7l] at h8b h8l h8m h8e
  set Gm := W + W * (28 * W + 2)
  set G := 56 * W ^ 2 + 22 * W + 10
  have hGeq : W + Gm + W + Gm + 1 + 1 + 7 * W + 7 * W + 1 + 7 = G := by dsimp only [Gm, G]; ring
  have hnw1 : uNumWires r1.1 = uNumWires st.1 + W := by unfold uNumWires; omega
  have hnw2 : uNumWires r2.1 = uNumWires st.1 + W + Gm := by unfold uNumWires; omega
  have hnw3 : uNumWires r3.1 = uNumWires st.1 + W + Gm + W := by unfold uNumWires; omega
  have hnw4 : uNumWires r4.1 = uNumWires st.1 + W + Gm + W + Gm := by unfold uNumWires; omega
  have hnw5 : uNumWires r5.1 = uNumWires st.1 + W + Gm + W + Gm + 1 := by unfold uNumWires; omega
  have hnw6 : uNumWires r6.1 = uNumWires st.1 + W + Gm + W + Gm + 2 := by unfold uNumWires; omega
  have hnw7 : uNumWires r7.1 = uNumWires st.1 + W + Gm + W + Gm + 2 + 7 * W := by unfold uNumWires; omega
  have hnw8 : uNumWires r8.1 = uNumWires st.1 + W + Gm + W + Gm + 2 + 14 * W := by unfold uNumWires; omega
  have hnw9 : uNumWires r9.1 = uNumWires st.1 + W + Gm + W + Gm + 3 + 14 * W := by unfold uNumWires; omega
  refine ⟨by omega, by omega, h8l, List.length_set, fun w hw => by have := h8m w hw; omega, fun w hw => ?_, ?_⟩
  · rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨i, hi, rfl⟩
    rw [List.getElem_set]
    split_ifs
    · unfold uNumWires at hnw9 ⊢; omega
    · have hi' : i < st.2.2.length := by rw [List.length_set] at hi; exact hi
      have := hawM st.2.2[i] (List.getElem_mem hi'); omega
  · set B := natBitLen (uNumWires st.1 + G)
    have hs1 : (encUCirc r1.1).length ≤ (encUCirc st.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have hs2 := uCirc_enc_step_add hs1 h2e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have hs3 := uCirc_enc_step_add hs2 h3e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have hs4 := uCirc_enc_step_add hs3 h4e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h5e' : (encUCirc r5.1).length ≤ (encUCirc r4.1).length + 1 * (4 * B + 14) := by omega
    have hs5 := uCirc_enc_step_add hs4 h5e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have h6e' : (encUCirc r6.1).length ≤ (encUCirc r5.1).length + 1 * (4 * natBitLen (uNumWires r5.1) + 14) := by omega
    have hs6 := uCirc_enc_step_add hs5 h6e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h7e' : (encUCirc r7.1).length ≤ (encUCirc r6.1).length + (7 * W) * (4 * natBitLen (uNumWires r6.1 + 7 * W) + 14) := by
      have hring : W * (28 * natBitLen (uNumWires r6.1 + 7 * W) + 98) = (7 * W) * (4 * natBitLen (uNumWires r6.1 + 7 * W) + 14) := by ring
      linarith only [h7e, hring]
    have hs7 := uCirc_enc_step_add hs6 h7e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h8e' : (encUCirc r8.1).length ≤ (encUCirc r7.1).length + (7 * W) * (4 * natBitLen (uNumWires r7.1 + 7 * W) + 14) := by
      have hring : W * (28 * natBitLen (uNumWires r7.1 + 7 * W) + 98) = (7 * W) * (4 * natBitLen (uNumWires r7.1 + 7 * W) + 14) := by ring
      linarith only [h8e, hring]
    have hs8 := uCirc_enc_step_add hs7 h8e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h9e' : (encUCirc r9.1).length ≤ (encUCirc r8.1).length + 1 * (4 * natBitLen (uNumWires r8.1) + 14) := by omega
    have hs9 := uCirc_enc_step_add hs8 h9e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h10e' : (encUCirc r10.1).length ≤ (encUCirc r9.1).length + 7 * (4 * natBitLen (uNumWires r9.1 + 7) + 14) := by omega
    have hs10 := uCirc_enc_step_add hs9 h10e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at hs10; exact hs10

lemma uApplyVar_enc_le (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) (t : ℕ)
    (hcw : st.2.1.length = W) (hcwM : ∀ w ∈ st.2.1, w < uNumWires st.1) (hawM : ∀ w ∈ st.2.2, w < uNumWires st.1) :
    let res := (List.range t).foldl (uApplyVarStep m W k ν ds) st
    let G := t * (56 * W ^ 2 + 22 * W + 10)
    res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + G ∧
    res.2.1.length = W ∧ res.2.2.length = st.2.2.length ∧
    (∀ w ∈ res.2.1, w < uNumWires st.1 + G) ∧
    (∀ w ∈ res.2.2, w < uNumWires st.1 + G) ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  induction t with
  | zero => exact ⟨rfl, by simp, hcw, rfl, by simpa using hcwM, by simpa using hawM, by simp⟩
  | succ t ih =>
    rcases ih with ⟨ha, hb, hl1, hl2, hm1, hm2, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range t).foldl (uApplyVarStep m W k ν ds) st
    set Gs := 56 * W ^ 2 + 22 * W + 10
    have hnw_p : uNumWires prev.1 = uNumWires st.1 + t * Gs := by unfold uNumWires; omega
    obtain ⟨h1a, h1b, h1l1, h1l2, h1m1, h1m2, h1e⟩ :=
      uApplyVarStep_enc_le m W k ν ds prev t hl1 (fun w hw => by rw [hnw_p]; exact hm2 w hw)
    have hGeq : t * Gs + Gs = (t + 1) * Gs := by ring
    refine ⟨by omega, by omega, h1l1, by omega, fun w hw => by have := h1m1 w hw; omega, fun w hw => by have := h1m2 w hw; omega, ?_⟩
    have htot := uCirc_enc_step_add he h1e (B := natBitLen (uNumWires st.1 + (t + 1) * Gs)) (C := 14)
      (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at htot; exact htot

lemma uLoopVars_enc_le (m n W : ℕ) (ds : List ℕ) (c : UCirc) (mon : UMon) (t : ℕ) :
    let res := (List.range t).foldl (uLoopVarsStep m n W ds mon.2)
      ((uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).1,
       (uConstNat c W (intToTwosNat W mon.1)).2,
       List.replicate m (uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).2)
    let Gstep := (28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)
    let G := (W + 1) + t * Gstep
    res.1.1 = c.1 ∧ res.1.2.1 = c.2.1 + G ∧
    res.2.1.length = W ∧ res.2.2.length = m ∧
    (∀ w ∈ res.2.1, w < uNumWires c + G) ∧
    (∀ w ∈ res.2.2, w < uNumWires c + G) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  induction t with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, zero_mul, add_zero]
    obtain ⟨h0a, h0b, h0l, h0m, h0e⟩ := uConstNat_enc_le c W (intToTwosNat W mon.1)
    obtain ⟨hfa, hfb, hfw, hfe⟩ := uConst_enc_le (uConstNat c W (intToTwosNat W mon.1)).1 false
    refine ⟨by omega, by omega, h0l, List.length_replicate, fun w hw => by have := h0m w hw; omega, ?_, ?_⟩
    · intro w hw; rw [List.mem_replicate] at hw; rcases hw with ⟨_, rfl⟩; unfold uNumWires; omega
    · set B := natBitLen (uNumWires c + (W + 1))
      have h0e' : (encUCirc (uConstNat c W (intToTwosNat W mon.1)).1).length ≤ (encUCirc c).length + W * (4 * B + 14) := by
        have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
      have hfe' : (encUCirc (uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).1).length ≤
          (encUCirc (uConstNat c W (intToTwosNat W mon.1)).1).length + 1 * (4 * B + 14) := by omega
      exact uCirc_enc_step_add h0e' hfe' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
  | succ t ih =>
    rcases ih with ⟨ha, hb, hl1, hl2, hm1, hm2, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set init := ((uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).1,
      (uConstNat c W (intToTwosNat W mon.1)).2,
      List.replicate m (uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).2)
    set prev := (List.range t).foldl (uLoopVarsStep m n W ds mon.2) init
    set Gstep := (28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)
    set G0 := (W + 1) + t * Gstep
    set G1 := (W + 1) + (t + 1) * Gstep
    have hG1 : G1 = G0 + Gstep := by dsimp only [G1, G0]; ring
    dsimp only [uLoopVarsStep]
    set ν := mon.2.getD t 0
    set sgnIdx := n * m + t
    set r1 := cbUNegTwosVec prev.1 prev.2.1
    set r2 := uConst r1.1 (ν % 2 == 1)
    set r3 := uNot r2.1 sgnIdx
    set r4 := uAnd r3.1 r2.2 r3.2
    set r5 := uMuxVec r4.1 r4.2 r1.2 prev.2.1
    obtain ⟨h1a, h1b, h1l, _, h1e⟩ := cbUNegTwosVec_enc_le prev.1 prev.2.1
    obtain ⟨h2a, h2b, _, h2e⟩ := uConst_enc_le r1.1 (ν % 2 == 1)
    obtain ⟨h3a, h3b, _, h3e⟩ := uNot_enc_le r2.1 sgnIdx
    obtain ⟨h4a, h4b, _, h4e⟩ := uAnd_enc_le r3.1 r2.2 r3.2
    obtain ⟨h5a, h5b, h5l, h5m, h5e⟩ := uMuxVec_enc_le r4.1 r4.2 r1.2 prev.2.1
    change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change r1.2.length = _ at h1l; change (encUCirc r1.1).length ≤ _ at h1e
    change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change (encUCirc r2.1).length ≤ _ at h2e
    change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change (encUCirc r3.1).length ≤ _ at h3e
    change r4.1.1 = _ at h4a; change r4.1.2.1 = _ at h4b; change (encUCirc r4.1).length ≤ _ at h4e
    change r5.1.1 = _ at h5a; change r5.1.2.1 = _ at h5b; change r5.2.length = _ at h5l; change ∀ w ∈ r5.2, _ at h5m; change (encUCirc r5.1).length ≤ _ at h5e
    clear_value r1 r2 r3 r4 r5
    rw [hl1] at h1b h1l h1e
    rw [h1l] at h5b h5l h5m h5e
    set Gneg := 2 * W + W * (28 * W + 2)
    have hpre_eq : Gneg + 1 + 1 + 1 + 7 * W = 28 * W ^ 2 + 11 * W + 3 := by dsimp only [Gneg]; ring
    have hnw_p : uNumWires prev.1 = uNumWires c + G0 := by unfold uNumWires; omega
    have hnw1 : uNumWires r1.1 = uNumWires prev.1 + Gneg := by unfold uNumWires; omega
    have hnw2 : uNumWires r2.1 = uNumWires prev.1 + Gneg + 1 := by unfold uNumWires; omega
    have hnw3 : uNumWires r3.1 = uNumWires prev.1 + Gneg + 2 := by unfold uNumWires; omega
    have hnw4 : uNumWires r4.1 = uNumWires prev.1 + Gneg + 3 := by unfold uNumWires; omega
    have hnw5 : uNumWires r5.1 = uNumWires prev.1 + (28 * W ^ 2 + 11 * W + 3) := by unfold uNumWires; omega
    dsimp only [uApplyVar]
    obtain ⟨h6a, h6b, h6l1, h6l2, h6m1, h6m2, h6e⟩ := uApplyVar_enc_le m W t ν ds (r5.1, r5.2, prev.2.2) m
      h5l (fun w hw => by dsimp only; have := h5m w hw; omega) (fun w hw => by dsimp only; have := hm2 w hw; omega)
    dsimp only at h6a h6b h6l1 h6l2 h6m1 h6m2 h6e
    refine ⟨by omega, by omega, h6l1, by omega, fun w hw => by have := h6m1 w hw; omega, fun w hw => by have := h6m2 w hw; omega, ?_⟩
    set B := natBitLen (uNumWires c + G1)
    have hs1 := uCirc_enc_step_add he h1e (B := B) (C := 14) (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h2e' : (encUCirc r2.1).length ≤ (encUCirc r1.1).length + 1 * (4 * B + 14) := by omega
    have hs2 := uCirc_enc_step_add hs1 h2e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + 1 * (4 * natBitLen (uNumWires r2.1) + 14) := by omega
    have hs3 := uCirc_enc_step_add hs2 h3e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h4e' : (encUCirc r4.1).length ≤ (encUCirc r3.1).length + 1 * (4 * natBitLen (uNumWires r3.1) + 14) := by omega
    have hs4 := uCirc_enc_step_add hs3 h4e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h5e' : (encUCirc r5.1).length ≤ (encUCirc r4.1).length + (7 * W) * (4 * natBitLen (uNumWires r4.1 + 7 * W) + 14) := by
      have hring : W * (28 * natBitLen (uNumWires r4.1 + 7 * W) + 98) = (7 * W) * (4 * natBitLen (uNumWires r4.1 + 7 * W) + 14) := by ring
      linarith only [h5e, hring]
    have hs5 := uCirc_enc_step_add hs4 h5e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have hs6 := uCirc_enc_step_add hs5 h6e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have hsum : G0 + Gneg + 1 + 1 + 1 + 7 * W + m * (56 * W ^ 2 + 22 * W + 10) = G1 := by omega
    rw [hsum] at hs6; exact hs6

lemma uBuildMonomial_enc_le (m n W : ℕ) (ds : List ℕ) (c : UCirc) (mon : UMon) :
    let res := uBuildMonomial m n W ds c mon
    let G := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10)) +
      (W + ds.length * (28 * W ^ 2 + 11 * W))
    res.1.1 = c.1 ∧ res.1.2.1 = c.2.1 + G ∧
    res.2.1.length = W ∧ res.2.2.1.length = m ∧ res.2.2.2.length = W ∧
    (∀ w ∈ res.2.1, w < uNumWires c + G) ∧
    (∀ w ∈ res.2.2.1, w < uNumWires c + G) ∧
    (∀ w ∈ res.2.2.2, w < uNumWires c + G) ∧
    (encUCirc res.1).length ≤ (encUCirc c).length + G * (4 * natBitLen (uNumWires c + G) + 14) := by
  unfold uBuildMonomial uLoopVars uBuildRadicand; dsimp only
  set lv := (List.range n).foldl (uLoopVarsStep m n W ds mon.2)
    ((uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).1,
     (uConstNat c W (intToTwosNat W mon.1)).2,
     List.replicate m (uConst (uConstNat c W (intToTwosNat W mon.1)).1 false).2)
  obtain ⟨h1a, h1b, h1l1, h1l2, h1m1, h1m2, h1e⟩ := uLoopVars_enc_le m n W ds c mon n
  change lv.1.1 = _ at h1a; change lv.1.2.1 = _ at h1b; change lv.2.1.length = _ at h1l1; change lv.2.2.length = _ at h1l2
  change ∀ w ∈ lv.2.1, _ at h1m1; change ∀ w ∈ lv.2.2, _ at h1m2; change (encUCirc lv.1).length ≤ _ at h1e
  obtain ⟨h2a, h2b, h2l, h2m, h2e⟩ := uBuildRadicand_enc_le W ds lv.2.2 lv.1 ds.length
  set G1 := (W + 1) + n * ((28 * W ^ 2 + 11 * W + 3) + m * (56 * W ^ 2 + 22 * W + 10))
  set G2 := W + ds.length * (28 * W ^ 2 + 11 * W)
  have hnw1 : uNumWires lv.1 = uNumWires c + G1 := by unfold uNumWires; omega
  refine ⟨by omega, by omega, h1l1, h1l2, h2l,
    fun w hw => by have := h1m1 w hw; omega,
    fun w hw => by have := h1m2 w hw; omega,
    fun w hw => by have := h2m w hw; omega, ?_⟩
  exact uCirc_enc_step_add h1e h2e (B := natBitLen (uNumWires c + (G1 + G2))) (C := 14)
    (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl

-- `PolyTM` for `uApplyVarStep`, `uApplyVar`, `uLoopVarsStep`, `uBuildMonomial` (strictly linear pipelines!)
lemma uApplyVarStep_polyTM :
    PolyTM
      (encProd (encProd encNat (encProd encUnary (encProd encNat (encProd encUnary (encList encNat)))))
        (encProd (encProd encUCirc (encProd (encList encNat) (encList encNat))) encNat))
      (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (fun t => uApplyVarStep t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 t.2.1 t.2.2) := by
  let eEnv := encProd encNat (encProd encUnary (encProd encNat (encProd encUnary (encList encNat))))
  let eS := encProd encUCirc (encProd (encList encNat) (encList encNat))
  let eIn := encProd eEnv (encProd eS encNat)
  let eL := encList encNat
  -- Stage 0: compute `(W_u, d, selIdx, ν_u, r, cw, aw, c)` as a flat tuple `eD`
  -- Wait: keep `(d, selIdx, odd, awr, r, cw, aw, W_u, powVal)` in a compact carrier!
  -- Carrier `D := (ℕ × ℕ × Bool × ℕ × ℕ) × (List ℕ × List ℕ) × ℕ` = `((d, selIdx, odd, awr, r), (cw, aw), W_u)`
  let eD := encProd (encProd encNat (encProd encNat (encProd encBool (encProd encNat encNat)))) (encProd (encProd eL eL) encUnary)
  -- Stage 1: `(t) -> (D, r1)` where `r1 = uConstNat c W (d ^ (ν / 2))`
  have hS1 : PolyTM eIn (encProd eD (encProd encUCirc eL))
      (fun t =>
        let d := t.1.2.2.2.2.getD t.2.2 0
        let selIdx := t.1.2.2.1 * t.1.1 + t.2.2
        let ν := t.1.2.2.2.1
        let awr := t.2.1.2.2.getD t.2.2 0
        (((d, (selIdx, (ν % 2 == 1, (awr, t.2.2)))), ((t.2.1.2.1, t.2.1.2.2), t.1.2.1)),
          uConstNat t.2.1.1 t.1.2.1 (d ^ (ν / 2)))) := by
    have hD : PolyTM eIn encNat (fun t => t.1.2.2.2.2.getD t.2.2 0) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.listGetD splitEncNat 0)
    have hSel : PolyTM eIn encNat (fun t => t.1.2.2.1 * t.1.1 + t.2.2) :=
      PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.fst_of PolyTM.fst) PolyTM.natMul)
        (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd
    have hNu : PolyTM eIn encNat (fun t => t.1.2.2.2.1) :=
      PolyTM.toNat_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
    have hOdd : PolyTM eIn encBool (fun t => t.1.2.2.2.1 % 2 == 1) :=
      PolyTM.comp₂ (PolyTM.comp' hNu PolyTM.natMod2) (PolyTM.const eIn encNat 1) PolyTM.natBeq
    have hHalf : PolyTM eIn encNat (fun t => t.1.2.2.2.1 / 2) := PolyTM.comp' hNu PolyTM.natDiv2
    have hPow : PolyTM eIn encNat (fun t => (t.1.2.2.2.2.getD t.2.2 0) ^ (t.1.2.2.2.1 / 2)) :=
      PolyTM.natPow_on hD hHalf Polynomial.X (fun t => by
        have h1 : t.1.2.2.2.1 ≤ (encUnary t.1.2.2.2.1).length := by simp [encUnary]
        have h2 : (encUnary t.1.2.2.2.1).length ≤ (eIn t).length :=
          le_trans (left_le_encProd_length encUnary (encList encNat) t.1.2.2.2)
            (le_trans (right_le_encProd_length encNat _ t.1.2.2)
              (le_trans (right_le_encProd_length encUnary _ t.1.2)
                (le_trans (right_le_encProd_length encNat _ t.1) (left_le_encProd_length eEnv _ t))))
        simp; omega)
    have hAwr : PolyTM eIn encNat (fun t => t.2.1.2.2.getD t.2.2 0) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))) (PolyTM.snd_of PolyTM.snd))
        (PolyTM.listGetD splitEncNat 0)
    have hPack : PolyTM eIn eD _ :=
      PolyTM.pair (PolyTM.pair hD (PolyTM.pair hSel (PolyTM.pair hOdd (PolyTM.pair hAwr (PolyTM.snd_of PolyTM.snd)))))
        (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)) (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)))
    have hR1 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
      (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) hPow)) uConstNat_polyTM
    exact PolyTM.pair hPack hR1
  -- Stage 2: `(D, r1) -> (D, r2)` where `r2 = cbUMulVec r1.1 cw r1.2`
  have hS2 : PolyTM (encProd eD (encProd encUCirc eL)) (encProd eD (encProd encUCirc eL))
      (fun p => (p.1, cbUMulVec p.2.1 p.1.2.1.1 p.2.2)) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.snd_of PolyTM.snd))) cbUMulVec_polyTM)
  -- Stage 3: `(D, r2) -> ((D, r2.2), r3)` where `r3 = uConstNat r2.1 W d`
  have hS3 : PolyTM (encProd eD (encProd encUCirc eL)) (encProd (encProd eD eL) (encProd encUCirc eL))
      (fun p => ((p.1, p.2.2), uConstNat p.2.1 p.1.2.2 p.1.1.1)) :=
    PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))) uConstNat_polyTM)
  -- Stage 4: `((D, wMul1), r3) -> ((D, wMul1), r4)` where `r4 = cbUMulVec r3.1 wMul1 r3.2`
  have hS4 : PolyTM (encProd (encProd eD eL) (encProd encUCirc eL)) (encProd (encProd eD eL) (encProd encUCirc eL))
      (fun p => (p.1, cbUMulVec p.2.1 p.1.2 p.2.2)) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))) cbUMulVec_polyTM)
  -- Stage 5: `((D, wMul1), r4) -> ((D, (wMul1, r4.2)), r5)` where `r5 = uConst r4.1 odd`
  have hS5 : PolyTM (encProd (encProd eD eL) (encProd encUCirc eL)) (encProd (encProd eD (encProd eL eL)) (encProd encUCirc encNat))
      (fun p => ((p.1.1, (p.1.2, p.2.2)), uConst p.2.1 p.1.1.1.2.2.1)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))) uConst_polyTM)
  -- Stage 6: `((D, (wMul1, wMul2)), r5) -> ((D, (wMul1, (wMul2, r5.2))), r6)` where `r6 = uAnd r5.1 r5.2 awr`
  have hS6 : PolyTM (encProd (encProd eD (encProd eL eL)) (encProd encUCirc encNat))
      (encProd (encProd eD (encProd eL (encProd eL encNat))) (encProd encUCirc encNat))
      (fun p => ((p.1.1, (p.1.2.1, (p.1.2.2, p.2.2))), uAnd p.2.1 p.2.2 p.1.1.1.2.2.2.1)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))))) uAnd_polyTM)
  -- Stage 7: `((D, (wMul1, (wMul2, wOdd))), r6) -> ((D, wOdd), r7)` where `r7 = uMuxVec r6.1 r6.2 wMul2 wMul1`
  have hS7 : PolyTM (encProd (encProd eD (encProd eL (encProd eL encNat))) (encProd encUCirc encNat))
      (encProd (encProd eD encNat) (encProd encUCirc eL))
      (fun p => ((p.1.1, p.1.2.2.2), uMuxVec p.2.1 p.2.2 p.1.2.2.1 p.1.2.1)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.snd_of PolyTM.snd)
          (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))) (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))))) uMuxVec_polyTM)
  -- Stage 8: `((D, wOdd), r7) -> ((D, wOdd), r8)` where `r8 = uMuxVec r7.1 selIdx r7.2 cw`
  have hS8 : PolyTM (encProd (encProd eD encNat) (encProd encUCirc eL))
      (encProd (encProd eD encNat) (encProd encUCirc eL))
      (fun p => (p.1, uMuxVec p.2.1 p.1.1.1.2.1 p.2.2 p.1.1.2.1.1)) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))
          (PolyTM.pair (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))))) uMuxVec_polyTM)
  -- Stage 9: `((D, wOdd), r8) -> ((D, r8.2), r9)` where `r9 = uAnd r8.1 selIdx wOdd`
  have hS9 : PolyTM (encProd (encProd eD encNat) (encProd encUCirc eL))
      (encProd (encProd eD eL) (encProd encUCirc encNat))
      (fun p => ((p.1.1, p.2.2), uAnd p.2.1 p.1.1.1.2.1 p.1.2)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd))
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))) (PolyTM.snd_of PolyTM.fst))) uAnd_polyTM)
  -- Stage 10: `((D, cwNext), r9) -> ((D, cwNext), r10)` where `r10 = cbUXor r9.1 awr r9.2`
  have hS10 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat))
      (encProd (encProd eD eL) (encProd encUCirc encNat))
      (fun p => (p.1, cbUXor p.2.1 p.1.1.1.2.2.2.1 p.2.2)) :=
    PolyTM.pair PolyTM.fst
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
        (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))) (PolyTM.snd_of PolyTM.snd))) cbUXor_polyTM)
  -- Stage 11: `((D, cwNext), r10) -> (r10.1, cwNext, aw.set r r10.2)`
  have hS11 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat)) eS
      (fun p => (p.2.1, (p.1.2, p.1.1.2.1.2.set p.1.1.1.2.2.2.2 p.2.2))) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.snd_of PolyTM.fst)
        (PolyTM.comp' (PolyTM.pair (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
          (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))))) (PolyTM.snd_of PolyTM.snd)))
          listSet_nat_polyTM))
  have hAll := (((((((((hS1.comp' hS2).comp' hS3).comp' hS4).comp' hS5).comp' hS6).comp' hS7).comp' hS8).comp' hS9).comp' hS10).comp' hS11
  exact PolyTM.of_eq (fun _ => rfl) hAll

lemma encList_set_length_le (l : List ℕ) (idx val : ℕ) :
    (encList encNat (l.set idx val)).length ≤ (encList encNat l).length + (encNat val).length := by
  induction l generalizing idx with
  | nil => simp
  | cons a t ih =>
    cases idx with
    | zero => simp [encList]; omega
    | succ idx => simp only [List.set_cons_succ, encList, List.length_cons, List.length_append]; have := ih idx; omega

set_option maxHeartbeats 800000 in
lemma uApplyVarStep_enc_le_any (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) (r : ℕ) :
    let res := uApplyVarStep m W k ν ds st r
    let L := st.2.1.length
    let G := 2 * W + 2 * (L + L * (28 * L + 2)) + 14 * L + 10
    res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + G ∧
    res.2.1.length = L ∧ res.2.2.length = st.2.2.length ∧
    (∀ w ∈ res.2.1, w < uNumWires st.1 + G) ∧
    (encList encNat res.2.2).length ≤ (encList encNat st.2.2).length + 2 * natBitLen (uNumWires st.1 + G) + 1 ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  unfold uApplyVarStep; dsimp only
  set d := ds.getD r 0
  set selIdx := k * m + r
  set r1 := uConstNat st.1 W (d ^ (ν / 2))
  set r2 := cbUMulVec r1.1 st.2.1 r1.2
  set r3 := uConstNat r2.1 W d
  set r4 := cbUMulVec r3.1 r2.2 r3.2
  set r5 := uConst r4.1 (ν % 2 == 1)
  set r6 := uAnd r5.1 r5.2 (st.2.2.getD r 0)
  set r7 := uMuxVec r6.1 r6.2 r4.2 r2.2
  set r8 := uMuxVec r7.1 selIdx r7.2 st.2.1
  set r9 := uAnd r8.1 selIdx r5.2
  set r10 := cbUXor r9.1 (st.2.2.getD r 0) r9.2
  set L := st.2.1.length
  obtain ⟨h1a, h1b, _, _, h1e⟩ := uConstNat_enc_le st.1 W (d ^ (ν / 2))
  obtain ⟨h2a, h2b, h2l, _, h2e⟩ := cbUMulVec_enc_le' r1.1 st.2.1 r1.2
  obtain ⟨h3a, h3b, _, _, h3e⟩ := uConstNat_enc_le r2.1 W d
  obtain ⟨h4a, h4b, h4l, _, h4e⟩ := cbUMulVec_enc_le' r3.1 r2.2 r3.2
  obtain ⟨h5a, h5b, _, h5e⟩ := uConst_enc_le r4.1 (ν % 2 == 1)
  obtain ⟨h6a, h6b, _, h6e⟩ := uAnd_enc_le r5.1 r5.2 (st.2.2.getD r 0)
  obtain ⟨h7a, h7b, h7l, _, h7e⟩ := uMuxVec_enc_le r6.1 r6.2 r4.2 r2.2
  obtain ⟨h8a, h8b, h8l, h8m, h8e⟩ := uMuxVec_enc_le r7.1 selIdx r7.2 st.2.1
  obtain ⟨h9a, h9b, _, h9e⟩ := uAnd_enc_le r8.1 selIdx r5.2
  obtain ⟨h10a, h10b, h10w, h10e⟩ := cbUXor_enc_le r9.1 (st.2.2.getD r 0) r9.2
  change r1.1.1 = _ at h1a; change r1.1.2.1 = _ at h1b; change (encUCirc r1.1).length ≤ _ at h1e
  change r2.1.1 = _ at h2a; change r2.1.2.1 = _ at h2b; change r2.2.length = _ at h2l; change (encUCirc r2.1).length ≤ _ at h2e
  change r3.1.1 = _ at h3a; change r3.1.2.1 = _ at h3b; change (encUCirc r3.1).length ≤ _ at h3e
  change r4.1.1 = _ at h4a; change r4.1.2.1 = _ at h4b; change r4.2.length = _ at h4l; change (encUCirc r4.1).length ≤ _ at h4e
  change r5.1.1 = _ at h5a; change r5.1.2.1 = _ at h5b; change (encUCirc r5.1).length ≤ _ at h5e
  change r6.1.1 = _ at h6a; change r6.1.2.1 = _ at h6b; change (encUCirc r6.1).length ≤ _ at h6e
  change r7.1.1 = _ at h7a; change r7.1.2.1 = _ at h7b; change r7.2.length = _ at h7l; change (encUCirc r7.1).length ≤ _ at h7e
  change r8.1.1 = _ at h8a; change r8.1.2.1 = _ at h8b; change r8.2.length = _ at h8l; change ∀ w ∈ r8.2, _ at h8m; change (encUCirc r8.1).length ≤ _ at h8e
  change r9.1.1 = _ at h9a; change r9.1.2.1 = _ at h9b; change (encUCirc r9.1).length ≤ _ at h9e
  change r10.1.1 = _ at h10a; change r10.1.2.1 = _ at h10b; change r10.2 = _ at h10w; change (encUCirc r10.1).length ≤ _ at h10e
  clear_value r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  rw [h2l] at h4b h4l h4e
  rw [h4l] at h7b h7l h7e
  rw [h7l] at h8b h8l h8m h8e
  set Gm := L + L * (28 * L + 2)
  set G := 2 * W + 2 * Gm + 14 * L + 10
  have hGeq : W + Gm + W + Gm + 1 + 1 + 7 * L + 7 * L + 1 + 7 = G := by dsimp only [G]; ring
  have hnw1 : uNumWires r1.1 = uNumWires st.1 + W := by unfold uNumWires; omega
  have hnw2 : uNumWires r2.1 = uNumWires st.1 + W + Gm := by unfold uNumWires; omega
  have hnw3 : uNumWires r3.1 = uNumWires st.1 + W + Gm + W := by unfold uNumWires; omega
  have hnw4 : uNumWires r4.1 = uNumWires st.1 + W + Gm + W + Gm := by unfold uNumWires; omega
  have hnw5 : uNumWires r5.1 = uNumWires st.1 + W + Gm + W + Gm + 1 := by unfold uNumWires; omega
  have hnw6 : uNumWires r6.1 = uNumWires st.1 + W + Gm + W + Gm + 2 := by unfold uNumWires; omega
  have hnw7 : uNumWires r7.1 = uNumWires st.1 + W + Gm + W + Gm + 2 + 7 * L := by unfold uNumWires; omega
  have hnw8 : uNumWires r8.1 = uNumWires st.1 + W + Gm + W + Gm + 2 + 14 * L := by unfold uNumWires; omega
  have hnw9 : uNumWires r9.1 = uNumWires st.1 + W + Gm + W + Gm + 3 + 14 * L := by unfold uNumWires; omega
  refine ⟨by omega, by omega, h8l, List.length_set, fun w hw => by have := h8m w hw; omega, ?_, ?_⟩
  · have hset := encList_set_length_le st.2.2 r r10.2
    have hval := encNat_length_le r10.2
    have hbl : natBitLen r10.2 ≤ natBitLen (uNumWires st.1 + G) := natBitLen_mono' (by unfold uNumWires at hnw9 ⊢; omega)
    omega
  · set B := natBitLen (uNumWires st.1 + G)
    have hs1 : (encUCirc r1.1).length ≤ (encUCirc st.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have hs2 := uCirc_enc_step_add hs1 h2e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h3e' : (encUCirc r3.1).length ≤ (encUCirc r2.1).length + W * (4 * B + 14) := by
      have := Nat.mul_le_mul_left W (show 12 ≤ 4 * B + 14 by omega); omega
    have hs3 := uCirc_enc_step_add hs2 h3e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have hs4 := uCirc_enc_step_add hs3 h4e (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h5e' : (encUCirc r5.1).length ≤ (encUCirc r4.1).length + 1 * (4 * B + 14) := by omega
    have hs5 := uCirc_enc_step_add hs4 h5e' (B := B) (C := 14) le_rfl le_rfl le_rfl le_rfl
    have h6e' : (encUCirc r6.1).length ≤ (encUCirc r5.1).length + 1 * (4 * natBitLen (uNumWires r5.1) + 14) := by omega
    have hs6 := uCirc_enc_step_add hs5 h6e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h7e' : (encUCirc r7.1).length ≤ (encUCirc r6.1).length + (7 * L) * (4 * natBitLen (uNumWires r6.1 + 7 * L) + 14) := by
      have hring : L * (28 * natBitLen (uNumWires r6.1 + 7 * L) + 98) = (7 * L) * (4 * natBitLen (uNumWires r6.1 + 7 * L) + 14) := by ring
      linarith only [h7e, hring]
    have hs7 := uCirc_enc_step_add hs6 h7e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h8e' : (encUCirc r8.1).length ≤ (encUCirc r7.1).length + (7 * L) * (4 * natBitLen (uNumWires r7.1 + 7 * L) + 14) := by
      have hring : L * (28 * natBitLen (uNumWires r7.1 + 7 * L) + 98) = (7 * L) * (4 * natBitLen (uNumWires r7.1 + 7 * L) + 14) := by ring
      linarith only [h8e, hring]
    have hs8 := uCirc_enc_step_add hs7 h8e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h9e' : (encUCirc r9.1).length ≤ (encUCirc r8.1).length + 1 * (4 * natBitLen (uNumWires r8.1) + 14) := by omega
    have hs9 := uCirc_enc_step_add hs8 h9e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    have h10e' : (encUCirc r10.1).length ≤ (encUCirc r9.1).length + 7 * (4 * natBitLen (uNumWires r9.1 + 7) + 14) := by omega
    have hs10 := uCirc_enc_step_add hs9 h10e' (B := B) (C := 14) le_rfl (natBitLen_mono' (by omega)) le_rfl le_rfl
    rw [hGeq] at hs10; exact hs10

lemma uApplyVar_enc_le_any (m W k ν : ℕ) (ds : List ℕ) (st : UCirc × List ℕ × List ℕ) (t : ℕ) :
    let res := (List.range t).foldl (uApplyVarStep m W k ν ds) st
    let L := st.2.1.length
    let G := t * (2 * W + 2 * (L + L * (28 * L + 2)) + 14 * L + 10)
    res.1.1 = st.1.1 ∧ res.1.2.1 = st.1.2.1 + G ∧ res.2.1.length = L ∧
    (encList encNat res.2.1).length ≤ (encList encNat st.2.1).length + L * (2 * natBitLen (uNumWires st.1 + G) + 2) + 1 ∧
    (encList encNat res.2.2).length ≤ (encList encNat st.2.2).length + t * (2 * natBitLen (uNumWires st.1 + G) + 1) ∧
    (encUCirc res.1).length ≤ (encUCirc st.1).length + G * (4 * natBitLen (uNumWires st.1 + G) + 14) := by
  induction t with
  | zero => exact ⟨rfl, by simp, rfl, by simp; omega, by simp, by simp⟩
  | succ t ih =>
    rcases ih with ⟨ha, hb, hl, _, haw, he⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range t).foldl (uApplyVarStep m W k ν ds) st
    set L := st.2.1.length
    set Gs := 2 * W + 2 * (L + L * (28 * L + 2)) + 14 * L + 10
    change prev.1.1 = _ at ha; change prev.1.2.1 = _ at hb; change prev.2.1.length = _ at hl
    change (encList encNat prev.2.2).length ≤ _ at haw; change (encUCirc prev.1).length ≤ _ at he
    have hnw_p : uNumWires prev.1 = uNumWires st.1 + t * Gs := by unfold uNumWires; omega
    obtain ⟨h1a, h1b, h1l, _, h1m, h1aw, h1e⟩ := uApplyVarStep_enc_le_any m W k ν ds prev t
    have hprevL : prev.2.1.length = L := hl
    simp only [hprevL] at h1a h1b h1l h1m h1aw h1e
    change (uApplyVarStep m W k ν ds prev t).1.2.1 = prev.1.2.1 + Gs at h1b
    change ∀ w ∈ (uApplyVarStep m W k ν ds prev t).2.1, w < uNumWires prev.1 + Gs at h1m
    change (encList encNat (uApplyVarStep m W k ν ds prev t).2.2).length ≤ (encList encNat prev.2.2).length + 2 * natBitLen (uNumWires prev.1 + Gs) + 1 at h1aw
    change (encUCirc (uApplyVarStep m W k ν ds prev t).1).length ≤ (encUCirc prev.1).length + Gs * (4 * natBitLen (uNumWires prev.1 + Gs) + 14) at h1e
    have hGeq : t * Gs + Gs = (t + 1) * Gs := by ring
    refine ⟨by omega, by change (uApplyVarStep m W k ν ds prev t).1.2.1 = st.1.2.1 + (t + 1) * Gs; omega, h1l, ?_, ?_, ?_⟩
    · change (encList encNat (uApplyVarStep m W k ν ds prev t).2.1).length ≤
          (encList encNat st.2.1).length + L * (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 2) + 1
      have hlen := encList_length_le_of_forall encNat (uApplyVarStep m W k ν ds prev t).2.1
        (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1) (fun w hw => by
          have := encNat_length_le w
          have := natBitLen_mono' (le_of_lt (h1m w hw))
          have : natBitLen (uNumWires prev.1 + Gs) ≤ natBitLen (uNumWires st.1 + (t + 1) * Gs) := natBitLen_mono' (by omega)
          omega)
      have h2eq : 2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1 + 1 = 2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 2 := by omega
      rw [h1l, h2eq] at hlen; omega
    · have hbl1 : natBitLen (uNumWires st.1 + t * Gs) ≤ natBitLen (uNumWires st.1 + (t + 1) * Gs) := natBitLen_mono' (by omega)
      have hbl2 : natBitLen (uNumWires prev.1 + Gs) ≤ natBitLen (uNumWires st.1 + (t + 1) * Gs) := natBitLen_mono' (by omega)
      have hm1 : t * (2 * natBitLen (uNumWires st.1 + t * Gs) + 1) ≤ t * (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1) :=
        Nat.mul_le_mul_left t (by omega)
      have hring : (t + 1) * (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1) =
          t * (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1) + (2 * natBitLen (uNumWires st.1 + (t + 1) * Gs) + 1) := by ring
      linarith only [haw, h1aw, hbl2, hm1, hring]
    · have htot := uCirc_enc_step_add he h1e (B := natBitLen (uNumWires st.1 + (t + 1) * Gs)) (C := 14)
        (natBitLen_mono' (by omega)) (natBitLen_mono' (by omega)) le_rfl le_rfl
      rw [hGeq] at htot; exact htot

lemma uApplyVar_polyTM :
    PolyTM
      (encProd (encProd encUnary (encProd encUnary (encProd encNat (encProd encUnary (encList encNat)))))
        (encProd encUCirc (encProd (encList encNat) (encList encNat))))
      (encProd encUCirc (encProd (encList encNat) (encList encNat)))
      (fun p => uApplyVar p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  let eEnvU := encProd encUnary (encProd encUnary (encProd encNat (encProd encUnary (encList encNat))))
  let eEnv := encProd encNat (encProd encUnary (encProd encNat (encProd encUnary (encList encNat))))
  let eS := encProd encUCirc (encProd (encList encNat) (encList encNat))
  let eIn := encProd eEnvU eS
  have hEnv : PolyTM eIn eEnv (fun p => (p.1.1, p.1.2)) :=
    PolyTM.pair (PolyTM.toNat_of (PolyTM.fst_of PolyTM.fst)) (PolyTM.snd_of PolyTM.fst)
  have hM : PolyTM eIn encNat (fun p => p.1.1) := PolyTM.toNat_of (PolyTM.fst_of PolyTM.fst)
  let B : Polynomial ℕ := Polynomial.C 10000 * Polynomial.X ^ 4 + Polynomial.C 20000 * Polynomial.X ^ 3 +
    Polynomial.C 20000 * Polynomial.X ^ 2 + Polynomial.C 20000 * Polynomial.X + Polynomial.C 10000
  exact PolyTM.natLoop_on hEnv PolyTM.snd hM Polynomial.X (fun p => by
    have h1 : p.1.1 ≤ (encUnary p.1.1).length := by simp [encUnary]
    have h2 : (encUnary p.1.1).length ≤ (eIn p).length :=
      le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnvU eS p)
    simpa only [Polynomial.eval_X] using le_trans h1 h2) uApplyVarStep_polyTM B (fun p k hk => by
      set N := (eIn p).length
      have hm : p.1.1 ≤ N := le_trans (by simp [encUnary]) (le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnvU eS p))
      have hW : p.1.2.1 ≤ N := le_trans (by simp [encUnary])
        (le_trans (left_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnvU eS p)))
      have hc : (encUCirc p.2.1).length ≤ N :=
        le_trans (left_le_encProd_length encUCirc _ p.2) (right_le_encProd_length eEnvU eS p)
      have hcw_enc : (encList encNat p.2.2.1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) _ p.2.2)
          (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length eEnvU eS p))
      have haw_enc : (encList encNat p.2.2.2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) _ p.2.2)
          (le_trans (right_le_encProd_length encUCirc _ p.2) (right_le_encProd_length eEnvU eS p))
      have hL : p.2.2.1.length ≤ N := le_trans (le_of_lt (encList_length_ge encNat p.2.2.1)) hcw_enc
      have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
      set r := (List.range k).foldl (uApplyVarStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) p.2
      obtain ⟨_, _, _, hcw_r, haw_r, he_r⟩ := uApplyVar_enc_le_any p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 k
      set L := p.2.2.1.length
      set Gs := 2 * p.1.2.1 + 2 * (L + L * (28 * L + 2)) + 14 * L + 10
      have hGs_le : Gs ≤ 56 * N ^ 2 + 22 * N + 10 := by dsimp only [Gs]; nlinarith
      have hG_le : k * Gs ≤ 56 * N ^ 3 + 22 * N ^ 2 + 10 * N := by
        have := Nat.mul_le_mul (by omega : k ≤ N) hGs_le; nlinarith
      have hblG : natBitLen (uNumWires p.2.1 + k * Gs) ≤ 10 * N + 25 := by
        have h1 := natBitLen_add_le' (uNumWires p.2.1) (k * Gs)
        have h2 : k * Gs ≤ (N + 1) * (N + 1) * (56 * (N + 1)) := by
          have hring : (N + 1) * (N + 1) * (56 * (N + 1)) = 56 * N ^ 3 + 168 * N ^ 2 + 168 * N + 56 := by ring
          omega
        have h3 := natBitLen_mono' h2
        have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) (56 * (N + 1))
        have h5 := natBitLen_mul_le' (N + 1) (N + 1)
        have h6 := natBitLen_mul_le' 56 (N + 1)
        have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
        have h56 : natBitLen 56 = 6 := by unfold natBitLen; norm_num
        omega
      have he_r' : (encUCirc r.1).length ≤ N + (56 * N ^ 3 + 22 * N ^ 2 + 10 * N) * (4 * (10 * N + 25) + 14) := by
        have hm1 : k * Gs * (4 * natBitLen (uNumWires p.2.1 + k * Gs) + 14) ≤
            (56 * N ^ 3 + 22 * N ^ 2 + 10 * N) * (4 * (10 * N + 25) + 14) := Nat.mul_le_mul hG_le (by omega)
        change (encUCirc r.1).length ≤ _ at he_r
        omega
      have hcw_r' : (encList encNat r.2.1).length ≤ N + N * (2 * (10 * N + 25) + 2) + 1 := by
        have hm1 : L * (2 * natBitLen (uNumWires p.2.1 + k * Gs) + 2) ≤ N * (2 * (10 * N + 25) + 2) :=
          Nat.mul_le_mul hL (by omega)
        change (encList encNat r.2.1).length ≤ _ at hcw_r
        omega
      have haw_r' : (encList encNat r.2.2).length ≤ N + N * (2 * (10 * N + 25) + 1) := by
        have hm1 : k * (2 * natBitLen (uNumWires p.2.1 + k * Gs) + 1) ≤ N * (2 * (10 * N + 25) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        change (encList encNat r.2.2).length ≤ _ at haw_r
        omega
      have hp1 := encProd_length encUCirc (encProd (encList encNat) (encList encNat)) r
      have hp2 := encProd_length (encList encNat) (encList encNat) r.2
      have hB : B.eval N = 10000 * N ^ 4 + 20000 * N ^ 3 + 20000 * N ^ 2 + 20000 * N + 10000 := by simp [B]
      change (eS r).length ≤ B.eval N
      dsimp only [eS]; rw [hB]
      have hr1 : (56 * N ^ 3 + 22 * N ^ 2 + 10 * N) * (4 * (10 * N + 25) + 14) =
          2240 * N ^ 4 + 7264 * N ^ 3 + 2908 * N ^ 2 + 1140 * N := by ring
      have hr2 : N * (2 * (10 * N + 25) + 2) = 20 * N ^ 2 + 52 * N := by ring
      have hr3 : N * (2 * (10 * N + 25) + 1) = 20 * N ^ 2 + 51 * N := by ring
      omega)

lemma uBuildMonomial_polyTM :
    PolyTM
      (encProd (encProd encUnary (encProd encUnary (encProd encUnary (encList encNat))))
        (encProd encUCirc encUMon))
      (encProd encUCirc (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))
      (fun p => uBuildMonomial p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  let eEnv := encProd encUnary (encProd encUnary (encProd encUnary (encList encNat)))
  let eIn := encProd eEnv (encProd encUCirc encUMon)
  let eL := encList encNat
  let eS := encProd encUCirc (encProd eL eL)
  let eLVEnv := encProd eEnv (encList encUnary)
  let eLVStep := encProd eLVEnv (encProd eS encNat)
  have hLVStep : PolyTM eLVStep eS (fun t => uLoopVarsStep t.1.1.1 t.1.1.2.1 t.1.1.2.2.1 t.1.1.2.2.2 t.1.2 t.2.1 t.2.2) := by
    -- Linear pipeline: `t -> (D, r1) -> (D, (r1.2, r2)) -> (D, (r1.2, (r2.2, r3))) -> (D, (r1.2, r4)) -> (D, r5) -> uApplyVar`
    -- Carrier `D := ((m_u, W_u, k, ν_u, ds), (sgnIdx, cw, aw))`
    let eAVEnv := encProd encUnary (encProd encUnary (encProd encNat (encProd encUnary (encList encNat))))
    let eD := encProd eAVEnv (encProd encNat (encProd eL eL))
    have hS1 : PolyTM eLVStep (encProd eD (encProd encUCirc eL))
        (fun t =>
          let ν := t.1.2.getD t.2.2 0
          let sgnIdx := t.1.1.2.1 * t.1.1.1 + t.2.2
          (((t.1.1.1, (t.1.1.2.2.1, (t.2.2, (ν, t.1.1.2.2.2)))), (sgnIdx, t.2.1.2)),
            cbUNegTwosVec t.2.1.1 t.2.1.2.1)) := by
      have hNu : PolyTM eLVStep encUnary (fun t => t.1.2.getD t.2.2 0) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)) (PolyTM.listGetD splitEncUnary 0)
      have hSgn : PolyTM eLVStep encNat (fun t => t.1.1.2.1 * t.1.1.1 + t.2.2) :=
        PolyTM.comp₂
          (PolyTM.comp₂ (PolyTM.toNat_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
            (PolyTM.toNat_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))) PolyTM.natMul)
          (PolyTM.snd_of PolyTM.snd) PolyTM.natAdd
      have hAV : PolyTM eLVStep eAVEnv _ :=
        PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
          (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
            (PolyTM.pair (PolyTM.snd_of PolyTM.snd)
              (PolyTM.pair hNu (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))))))
      have hR1 : PolyTM eLVStep (encProd encUCirc eL) (fun t => cbUNegTwosVec t.2.1.1 t.2.1.2.1) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
          (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)))) cbUNegTwosVec_polyTM
      exact PolyTM.pair (PolyTM.pair hAV (PolyTM.pair hSgn (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)))) hR1
    have hS2 : PolyTM (encProd eD (encProd encUCirc eL)) (encProd (encProd eD eL) (encProd encUCirc encNat))
        (fun p => ((p.1, p.2.2), uConst p.2.1 (p.1.1.2.2.2.1 % 2 == 1))) := by
      have hOdd : PolyTM (encProd eD (encProd encUCirc eL)) encBool (fun p => p.1.1.2.2.2.1 % 2 == 1) :=
        PolyTM.comp₂
          (PolyTM.comp' (PolyTM.toNat_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))))) PolyTM.natMod2)
          (PolyTM.const _ encNat 1) PolyTM.natBeq
      exact PolyTM.pair (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) hOdd) uConst_polyTM)
    have hS3 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat))
        (encProd (encProd eD (encProd eL encNat)) (encProd encUCirc encNat))
        (fun p => ((p.1.1, (p.1.2, p.2.2)), uNot p.2.1 p.1.1.2.1)) :=
      PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))) uNot_polyTM)
    have hS4 : PolyTM (encProd (encProd eD (encProd eL encNat)) (encProd encUCirc encNat))
        (encProd (encProd eD eL) (encProd encUCirc encNat))
        (fun p => ((p.1.1, p.1.2.1), uAnd p.2.1 p.1.2.2 p.2.2)) :=
      PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)))
        (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) (PolyTM.snd_of PolyTM.snd))) uAnd_polyTM)
    have hS5 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat)) (encProd eAVEnv eS)
        (fun p =>
          let r5 := uMuxVec p.2.1 p.2.2 p.1.2 p.1.1.2.2.1
          (p.1.1.1, (r5.1, (r5.2, p.1.1.2.2.2)))) := by
      have hR5 : PolyTM (encProd (encProd eD eL) (encProd encUCirc encNat)) (encProd encUCirc eL)
          (fun p => uMuxVec p.2.1 p.2.2 p.1.2 p.1.1.2.2.1) :=
        PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
          (PolyTM.pair (PolyTM.snd_of PolyTM.snd)
            (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))))) uMuxVec_polyTM
      exact PolyTM.pair (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))
        (PolyTM.pair (PolyTM.fst_of hR5) (PolyTM.pair (PolyTM.snd_of hR5) (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))))
    have hAll := ((((hS1.comp' hS2).comp' hS3).comp' hS4).comp' hS5).comp' uApplyVar_polyTM
    exact PolyTM.of_eq (fun _ => rfl) hAll
  have hLVEnv : PolyTM eIn eLVEnv (fun p => (p.1, p.2.2.2)) :=
    PolyTM.pair PolyTM.fst (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.snd_cat splitEncInt))
  have hLVInit : PolyTM eIn eS (fun p =>
      let r0 := uConstNat p.2.1 p.1.2.2.1 (intToTwosNat p.1.2.2.1 p.2.2.1)
      let rf := uConst r0.1 false
      (rf.1, (r0.2, List.replicate p.1.1 rf.2))) := by
    have hTwos : PolyTM eIn encNat (fun p => intToTwosNat p.1.2.2.1 p.2.2.1) :=
      PolyTM.comp' (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
        (PolyTM.comp' (PolyTM.snd_of PolyTM.snd) (PolyTM.fst_cat splitEncInt))) uIntToTwosNat_polyTM
    have hR0 := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))) hTwos)) uConstNat_polyTM
    have hRf := PolyTM.comp' (PolyTM.pair (PolyTM.fst_of hR0) (PolyTM.const eIn encBool false)) uConst_polyTM
    have hM : PolyTM eIn encNat (fun p => p.1.1) := PolyTM.toNat_of (PolyTM.fst_of PolyTM.fst)
    have hRep := PolyTM.listReplicate_on hM (PolyTM.snd_of hRf) Polynomial.X (fun p => by
      have h1 : p.1.1 ≤ (encUnary p.1.1).length := by simp [encUnary]
      have h2 : (encUnary p.1.1).length ≤ (eIn p).length :=
        le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p)
      simpa only [Polynomial.eval_X] using le_trans h1 h2)
    exact PolyTM.pair (PolyTM.fst_of hRf) (PolyTM.pair (PolyTM.snd_of hR0) hRep)
  have hN : PolyTM eIn encNat (fun p => p.1.2.1) := PolyTM.toNat_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))
  let B : Polynomial ℕ := Polynomial.C 40000 * Polynomial.X ^ 5 + Polynomial.C 40000 * Polynomial.X ^ 4 +
    Polynomial.C 40000 * Polynomial.X ^ 3 + Polynomial.C 40000 * Polynomial.X ^ 2 + Polynomial.C 40000 * Polynomial.X + Polynomial.C 20000
  have hLV : PolyTM eIn eS (fun p => uLoopVars p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) :=
    PolyTM.natLoop_on hLVEnv hLVInit hN Polynomial.X (fun p => by
      have h1 : p.1.2.1 ≤ (encUnary p.1.2.1).length := by simp [encUnary]
      have h2 : (encUnary p.1.2.1).length ≤ (eIn p).length :=
        le_trans (left_le_encProd_length encUnary _ p.1.2)
          (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))
      simpa only [Polynomial.eval_X] using le_trans h1 h2) hLVStep B (fun p k hk => by
        set N := (eIn p).length
        have hm : p.1.1 ≤ N := le_trans (by simp [encUnary]) (le_trans (left_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))
        have hn : p.1.2.1 ≤ N := le_trans (by simp [encUnary])
          (le_trans (left_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p)))
        have hW : p.1.2.2.1 ≤ N := le_trans (by simp [encUnary])
          (le_trans (left_le_encProd_length encUnary _ p.1.2.2)
            (le_trans (right_le_encProd_length encUnary _ p.1.2) (le_trans (right_le_encProd_length encUnary _ p.1) (left_le_encProd_length eEnv _ p))))
        have hc : (encUCirc p.2.1).length ≤ N :=
          le_trans (left_le_encProd_length encUCirc encUMon p.2) (right_le_encProd_length eEnv _ p)
        have hnw : natBitLen (uNumWires p.2.1) ≤ N + 2 := le_trans (natBitLen_uNumWires_le p.2.1) (by omega)
        set r := (List.range k).foldl (uLoopVarsStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2.2)
          ((uConst (uConstNat p.2.1 p.1.2.2.1 (intToTwosNat p.1.2.2.1 p.2.2.1)).1 false).1,
           (uConstNat p.2.1 p.1.2.2.1 (intToTwosNat p.1.2.2.1 p.2.2.1)).2,
           List.replicate p.1.1 (uConst (uConstNat p.2.1 p.1.2.2.1 (intToTwosNat p.1.2.2.1 p.2.2.1)).1 false).2)
        obtain ⟨_, _, hl1, hl2, hm1, hm2, he_r⟩ := uLoopVars_enc_le p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 k
        set Gstep := (28 * p.1.2.2.1 ^ 2 + 11 * p.1.2.2.1 + 3) + p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10)
        set G := (p.1.2.2.1 + 1) + k * Gstep
        have hGs_le : Gstep ≤ 56 * N ^ 3 + 50 * N ^ 2 + 21 * N + 3 := by
          have h1 : 56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10 ≤ 56 * N ^ 2 + 22 * N + 10 := by nlinarith
          have h2 : p.1.1 * (56 * p.1.2.2.1 ^ 2 + 22 * p.1.2.2.1 + 10) ≤ N * (56 * N ^ 2 + 22 * N + 10) := Nat.mul_le_mul hm h1
          dsimp only [Gstep]; nlinarith
        have hG_le : G ≤ 56 * N ^ 4 + 50 * N ^ 3 + 21 * N ^ 2 + 4 * N + 1 := by
          have := Nat.mul_le_mul (by omega : k ≤ N) hGs_le
          dsimp only [G]; nlinarith
        have hblG : natBitLen (uNumWires p.2.1 + G) ≤ 10 * N + 30 := by
          have h1 := natBitLen_add_le' (uNumWires p.2.1) G
          have h2 : G ≤ (N + 1) * (N + 1) * ((N + 1) * (56 * (N + 1))) := by
            have hring : (N + 1) * (N + 1) * ((N + 1) * (56 * (N + 1))) = 56 * N ^ 4 + 224 * N ^ 3 + 336 * N ^ 2 + 224 * N + 56 := by ring
            omega
          have h3 := natBitLen_mono' h2
          have h4 := natBitLen_mul_le' ((N + 1) * (N + 1)) ((N + 1) * (56 * (N + 1)))
          have h5 := natBitLen_mul_le' (N + 1) (N + 1)
          have h6 := natBitLen_mul_le' (N + 1) (56 * (N + 1))
          have h7 := natBitLen_mul_le' 56 (N + 1)
          have ha : natBitLen (N + 1) ≤ N + 2 := by unfold natBitLen; have := Nat.log_le_self 2 (N + 1); omega
          have h56 : natBitLen 56 = 6 := by unfold natBitLen; norm_num
          omega
        have he_r' : (encUCirc r.1).length ≤ N + (56 * N ^ 4 + 50 * N ^ 3 + 21 * N ^ 2 + 4 * N + 1) * (4 * (10 * N + 30) + 14) := by
          have hmul := Nat.mul_le_mul hG_le (show 4 * natBitLen (uNumWires p.2.1 + G) + 14 ≤ 4 * (10 * N + 30) + 14 by omega)
          have he_r1 : (encUCirc r.1).length ≤ (encUCirc p.2.1).length + G * (4 * natBitLen (uNumWires p.2.1 + G) + 14) := he_r
          linarith only [he_r1, hmul, hc]
        have hcw_r' : (encList encNat r.2.1).length ≤ N * (2 * (10 * N + 30) + 2) + 1 := by
          have h1 := encList_length_le_of_forall encNat r.2.1 (2 * (10 * N + 30) + 1) (fun w hw => by
            have := encNat_length_le w; have := natBitLen_mono' (le_of_lt (hm1 w hw)); omega)
          have hrl1 : r.2.1.length = p.1.2.2.1 := hl1
          have hmul := Nat.mul_le_mul (show r.2.1.length ≤ N by omega) (le_refl (2 * (10 * N + 30) + 2))
          linarith only [h1, hmul]
        have haw_r' : (encList encNat r.2.2).length ≤ N * (2 * (10 * N + 30) + 2) + 1 := by
          have h1 := encList_length_le_of_forall encNat r.2.2 (2 * (10 * N + 30) + 1) (fun w hw => by
            have := encNat_length_le w; have := natBitLen_mono' (le_of_lt (hm2 w hw)); omega)
          have hrl2 : r.2.2.length = p.1.1 := hl2
          have hmul := Nat.mul_le_mul (show r.2.2.length ≤ N by omega) (le_refl (2 * (10 * N + 30) + 2))
          linarith only [h1, hmul]
        have hp1 := encProd_length encUCirc (encProd eL eL) r
        have hp2 := encProd_length eL eL r.2
        have hB : B.eval N = 40000 * N ^ 5 + 40000 * N ^ 4 + 40000 * N ^ 3 + 40000 * N ^ 2 + 40000 * N + 20000 := by simp [B]
        change (eS r).length ≤ B.eval N
        dsimp only [eS, eL] at hp1 hp2 ⊢; rw [hp1, hp2, hB]
        have hr1 : (56 * N ^ 4 + 50 * N ^ 3 + 21 * N ^ 2 + 4 * N + 1) * (4 * (10 * N + 30) + 14) =
            2240 * N ^ 5 + 9504 * N ^ 4 + 7540 * N ^ 3 + 2974 * N ^ 2 + 576 * N + 134 := by ring
        have hr2 : N * (2 * (10 * N + 30) + 2) = 20 * N ^ 2 + 62 * N := by ring
        omega)
  -- Final stage: `(p, lv) -> (rad.1, lv.2.1, lv.2.2, rad.2)`
  have hStage1 : PolyTM eIn (encProd (encProd encUnary (encList encNat)) eS)
      (fun p => ((p.1.2.2.1, p.1.2.2.2), uLoopVars p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)) :=
    PolyTM.pair (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)) hLV
  have hStage2 : PolyTM (encProd (encProd encUnary (encList encNat)) eS)
      (encProd (encProd eL eL) (encProd encUCirc eL))
      (fun q => (q.2.2, uBuildRadicand q.1.1 q.1.2 q.2.1 q.2.2.2)) :=
    PolyTM.pair (PolyTM.snd_of PolyTM.snd)
      (PolyTM.comp' (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
        (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))))
        uBuildRadicand_polyTM)
  have hStage3 : PolyTM (encProd (encProd eL eL) (encProd encUCirc eL))
      (encProd encUCirc (encProd eL (encProd eL eL)))
      (fun q => (q.2.1, (q.1.1, (q.1.2, q.2.2)))) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.snd_of PolyTM.snd)))
  exact PolyTM.of_eq (fun _ => rfl) ((hStage1.comp' hStage2).comp' hStage3)

end ToWeakRowSystemPolyTM

end ConnLean
